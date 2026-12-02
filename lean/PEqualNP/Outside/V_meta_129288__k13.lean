import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

-- Adapted from open-goat/pequalnp-proofs PR 142829 by davidmacro (Apache-2.0).
namespace PEqualNP.Outside.V_meta_129288__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def WT : Nat := 0xffffffffff00ff00fffffcfcffff00fcfffffcfcfcfcccccfffffcfcf0f0c0c0ffffcccc55554444ffff00ff30300030ffff0000ff000000ffff0000fcfc0000ffff000030300000fffcfcfcffccccccfffcfcfcff000000fff0fcf0ff00cc00fff0f0f0fff000f0fff0ccc0f0f0c0c0fff00000fff00000ffccffcccfcccfccffccffcc00000000ffccccccf0c0c0c0ffcccccc00000000ffcc0000ffcc0000ffc0ffc0f0f0f0f0ffaaffaaeeaaeeaaffaaeeaaffaaeeaaffaa0000ffaa0000ff55ff5500000000ff550000ff550000ff303030ff000000ff0fff0fff00ff00ff0fff0f00000000ff0f0000ff0f0000ff00ffff00000000ff00ff00cf00cf00ff00ff00aa00aa00ff00ff0003000300ff000000ffff0000fcfcfcfcfffffcfcfcfcfcfcffffccccfcfcfcfcfefefefefcfcfcfcccccfcfcfcfcfcfc0000fcfcfcfcf0f0fffff0f0fcfc00fc00fc00fcfcf0fff0cc00ff00fcccffccfcccffccfcccfcccccccccccfcccfccc00000000fc54fc5454545454faf0faf0faf0faf0fa00fa00fa00fa00f5f5f0f0f5f5f0f0f3f3f3f3f0c0c0c0f3f3f0f0f0f0f0f0f3f3f0f033f300f0f3f3c0c0f0f0f0f0f3c0f3c0f0f0f0f0f2f2f2f2f0f0f0f0f2f2f2f222222222f1f1f1f1f0f0f0f0f0fff0fff0f0f0f0f0fff0f0f0fff0f0f0faf0fa00aa00aaf0f3f0f300000000f0f0fff0fff0fff0f0f0fff000f0fff0f0f0f0f0f000f000f0f0c0c0c0c0c0c0f0ccf0ccf0ccf0ccf0c0ffccf0c0ffccf0c0ffcc0000ffccf0c0f0c0ffccffccf0c0f0c0c0c0c0c0f0a0f0a0ffaaffaaf0a0f0a000000000f050f050f050f050f00ff00f00000000f000f0f0f000f0f0f000f000f0f0f0f0eeeeeeeeececececeeeeeeee00000000ee00ee00ee00ee00ececececfcfcfcfcececececeeeeeeeee0e0e0e0f0f0f0f0e0e0e0e0e0e0e0e0dfdfccccdfdfccccdfdf0000dfdf0000df00df00df00df00dededededededededddddddd00000000dcdcdcdcfcfcfcfcd0d0d0d0f0f0f0f0cfdfccccdfdfcccccfcfcfcff0f0f0f0cfcfcfcfcececececfcfcfcf8a8a8a8acfcfcfcf30303030cfcfccccffcfcccccfcfccccdfdfcccccfcf0000cfcf0000cfccffcccfccffcccfcccfcccccccccccf00ff00cf00ff00ccfcccfcfcfcfcfcccccfcfcfcfcfcfcccccccccfffcfcfcccccccccffecececccccccccffccccccc0f000f0f0f000f0c0c0f0f0f0f0f0f0c0c0c0c0f0f0c0c0c0c0c0c0f0c0f0c0c0c0c0c0c0c0c0c0c000c000f000f000bbaabbaaaaaaaaaababababa00000000b0b0b0b0b0b0b0b0afafafafaaaaaaaaaf00af00af00af00ababababa8a8a8a8ababaaaaababaaaaaaaaffff00000000aaaaaaaaa8a8a8a8aaaaaaaa88888888aaa0aaa0aaa0aaa0aa00ff00aa00ff00aa00aa00ff00ff00a8a8aaaaa8a8aaaaa8a8aaa88888aa88a8a8a8a8fcfcfcfca5a5a5a500000000a0a0f0f0a0a0f0f0a0a0a0a0aaaaaaaa9a9a9a9a9a9a9a9a88aa88aaaaaaaaaa777700005555000075757575000000005f5f4c4c5f5f4c4c5a5a5a5a0000000057575757545454545656565666666666565656565656565655ff55ff0000000055555555545454545555555544444444545455544444554454545454fcfcfcfc50f050f050f050f03f3f3f3f0f0c0c0c333333331010101033333030303030303333000030300000333033303030303033000000330000003232323230303030313131313030303030ff30ff0000000030f000f000f000f03030f0f00000f0f0303033300000330030303030ffff303030303030ff30ff3030303030babababa3030303033333030303030303330333030303030202020203030303010101010303030300000303030300000303000003000ff000000ff002323232322222222222222223232323222222222000000001f001f001f001f0011111111000000000ff00ff0000000000f5f0f5f000000000f0f0f0f0f000f000f0f0c0cff0fcc0c0f0f0c0c0c0c0c0c0f0f000ff0f000f00f0f0000f0f000000f0cffcc0f0cffcc0f0c0f0c0c0c0c0c0f0c0c0cffcccccc0f0c0000ffcc00000f000f00000000000e0e0e0eeeeeeeee0c0c0f0fc0c0f0f00c0c0c0c0f0f0c0c0c0c0c0c0f0c0f0c0c000c000f000f000aaa0aaa0aaa0aaa0357000057570000030303030202020203030000ff0300000303000057570000030003005700570000ff00ff0000000000ff000000ff000000fc00fcfcfcfcfc00f3f3f300f0f0f000aa22aa00aa22aa00aa00aa22aa22aa000f0f0f00f0f0f00000ff00cf00ff000000ff000300ff000000c3c30000f0f0000033330000303000000f0c0000ffcc000003030000fcfc000003030000f0f0000003030000303000000000fff0fff000000000fff0f0f000000000ffaaffaa00000000ffa8a8a8ffffffff54545454fffffcfcffffccfcfffff0f0ffffc0c0ffffccfffcfcccfcffffccccf0f0c0c0ffffccccddddccccffff30f0ffff00f0ffff00fffcfc00fcffff0000cccc0000fff0fff000000000ffaaffaa00000000ffaaaaaa00000000ffa8ffa8a8a8a8a8ffa8a8a800000000ff54ff5454545454ff00ff00fc00fc00ff00ff0030003000ff00fc00ff00cc00fefefefe00000000feaafeaaeeaaeeaafdfdfdfd00000000fcfffcff00000000fcfcffff00000000fcfcfcfcffccffccfcfcccfcccfcccfcfcfc0000fcfc0000fcccffccccccffccfc00ff00fc00ff00fc00ff000000ff00fc00fc00cc00cc00fc00fc0000000000f8f8f8f8fafafafaf3f0f3f0f0f0f0f0f2f2f2f2f2f2f2f2f0faf0faf0faf0faf0f5f0f500000000f0f0ffff00000000f0f0f0f0ccccccccf0f0f0f00000f0f0f0f000f000f000f0f0a0a0a0f0a0a0a0f000f00000000000efaaefaaefaaefaaeeeeeeeecccccccceaeaeaeafafafafaddddddddccccccccddddccccddddccccd0d0d0d0d0d0d0d0cfcfcccccfcfcccccf0f0000ff0f0000cf00cf00ff00ff00ccfcfcfcccfcfcfccccccfcfccccfcfccccc0000ffff0000ccc0c0c0fff0f0f0cc00ff00ff00ff00cacacacafafafafac0f0c0f0f0f0f0f0bfaabfaaafaaafaaafafafaf00000000ababababaaaaaaaaabaaabaaabaaabaaa8aaa8aaa8aaa8aaa8a8a8a8aaaaaaaaa3a3a3a3a0a0a0a080aa80aaa0aaa0aa70707070505050505f5f5f5f000000005700570077007700535353535050505051515151505050504f4f00005f5f00003a3a3a3a0a0a0a0a3333333322222222333330303333003033330000000000003300ff003300ff003300ff000000ff0032323232222222223030ff300000ff00303030303232323230003000300030002a2a2a2a0a0a0a0a20aa20aa20aa20aa2020202020202020121212121212121210101010101010100fff0fff000000000f0fffff000000000f0f0f0fcccccccc0f0a0f0a000000000f0a0a0a0f0a0a0a0f003f000f003f000e0e0e0e0e0e0e0e0c0c0c0cfcfcfcfc0b0b0b0b0a0a0a0a03ff03ff0000000003330333000000000303ffff0000000003030000ffffa8a80303000033030000030300001313000003030000030300000300ff000300ff0003000300ff00ff00030003003300330002aa02aa22aa22aa00ffffff00f0f0f00000f3f30000f0f00000f0f0f0f0f0f000000f0f0000f0f000000000ffcccccc00000000ffaaaaaaffffffffff000000fffff0f0f0f0f0f0ffffccccccccccccfffcfcfcccccccccfff0fff0ff00ff00fff0f0f0ffc0c0c0fff0f0f0ccc0c0c0fff0f0f000000000ffccffccccccccccfefefefefefefefefcfcfcfcfffcfffcfcfcfcfcdcdcdcdcfcfcfcfc54545454fcfcccccfcfcccccfcccfcccffccffccfc00ff00cc00ff00fafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000f5f5f5f5f0f0f0f0f5f5f5f500000000f0fff0ff00000000f0f0fff0c0c0ffc0f0f0f0f0fffff0f0cfcccfccffccffcccecececeeeeeeeeeccccffccffccffccccccffcccfccffcccccccccceeeeeeeecc00ff00cc00ff00babababababababa8a8a8a8a8a8a8a8a5757000057570000545454544444444433330033303000303330303033303030330033000000000030303030003000300f0f00003f3f000003030303f0f0f0f0030057000300570002020202020202020000cccc0000ccccffffffffa8a8a8a8ffffffff30303030fffff0f0ffff00f0ffffccccfcfcccccffff000055550000fff0f0f0ff000000ff00ff00cc00cc00fefefefeeeeeeeeefcfcfffc0000ff00f0f0f0f0ff00ff00f0f0f0f0fafafafaf000ff00f000ff00cfcfcfcffcfcfcfccfcf0000ffff0000cf00cf00cf00cf00cececececececececcccccccffffcccccccc0000cccc0000b3b3b3b3a0a0a0a0b0b0b0b0a0a0a0a0abababab00000000a2a2a2a2a0a0a0a0a0a0a0a0f0f0f0f088888888aaaaaaaa7373737350505050575757570000000050505050f0f0f0f044444444444444443b3b3b3b0a0a0a0a0f0f0f0f0a0a0a0a0f0f0c0cffffcccc0f0f0000ff0f00000f0f00005f5f00000f0a0f0affaaffaa0c00ff000f00ff0002020202222222220000000030303030fffffffffcfcfcfcfffffcfcffff0000fff0fff0f0f0f0f0fcfcfcfca8a8a8a8fcf0fcf0fff0fff0f333f333f000f000f300f300f000f000f0c0f0c0f0c0f0c0f0c0c0c0f0c0c0c0dcdcdcdcdcdcdcdcaaaa0000aaaa0000a8a8a8a88888888888888888888888885f5f00005f5f000055550000555500003f003f000f000f0030333033000000000a0a0a0aaaaaaaaa03030303fcfcfcfc030003000300030000f000f0f0f0f0f0ffa0ffa0ffa0ffa0ff00cc00ff00cc00eecceecceecceeccc8c8c8c8fafafafac3c3c3c3f0f0f0f0bbbbbbbbaaaaaaaa3f333f330f000f000ff00ff00ff00ff00f0c0f0cffccffcc0f0c0c0c0f0c0c0c0f00ff000f00ff00030300003333000000f0f0f000f0f0f0ffff00fff0f000f0ffff0000f0f00000ffa8a8a8ffa8a8a8ff00ff000000ff00fcfcfffcccccffccfcfcfcfc00fc00fcfca8fca8a8a8a8a8fca8a8a8fca8a8a8f0f0f0f050505050f000ff000000ff00f000f000ff00ff00330033003300330030f030f000f000f00f0c0f0c0f0c0f0c0000ff00ff00ff000000ff000f00ff00ffffffffaaaaaaaaffffa8a8ffffa8a8ffaaffaaffaaffaaff00ff000f000f00fcccfcccfcccfcccf3f30000f0f00000f0a0f0a0f0a0f0a033223322332233220f0a0f0a0f0a0f0a03030000ffff000000000000ffff000000000000fcfcfcfc00000000aaaaaaaafff0f0f0fff0f0f0ff00ff00f000f000fc00fc00fc00fc00f0f0f0f0fff0fff0cfcfcfcf00000000cc00cc00ff00ff005555555500000000fc00fc00ff00ff00f0f0f0f0a0a0a0a0cfcfccccffffcccc5a5a5a5a5a5a5a5a57005700570057000f0f0f0f0c0c0c0c030303033030303000ffffff00000000ffaaffaaaaaaaaaaf3f300f3f0f000f0f0f0fff00000ff00eeeeeeeeeeeeeeeeaaaaaaaa0000000032323232323232320f000f00ff00ff0000aa00aaaaaaaaaa00aa00aa00aa00aafffffcfcffffccccffa8ffa8ffa8ffa8fcfcfcfcecececec00aaaaaa00aaaaaa222222222222222200f000f000f000f0fff0fff0fff0fff0f0f00000f0f000000f0f00000f0f0000f0f0f0f000f000f0fcfcfcfcccfcccfcfffff0f0ffff0000ffccffccffccffccccccccccfcfcfcfcffff00000000000033333333303030300f0f0f0ff0f0f0f0f0f0f0f0c0c0c0c0ccccccccffccffccccccffccccccffcccfcccfcccfcccfcca0aaa0aaa0aaa0aa5f005f005f005f00ececececececececffaaaaaaffaaaaaafafafafafafafafacfcfcfcfccccccccafaaafaaafaaafaaaa00aa00aa00aa000a0a0a0a0a0a0a0afffffffff0f0f0f05050505050505050ffccccccffccccccf000f000f000f00000000000ff00ff00550055005500550000000000f0f0f0f00f0f0000ffff0000ffffccccffffccccff00ff00000000000303030300000000a0a0a0a0a0a0a0a03333000033330000545454545454545430303030000000000f000f000f000f00f3f3f3f3f0f0f0f0fcfcfcfc00000000ffffffffccccccccc0c0c0c0f0f0f0f0a8a8a8a8a8a8a8a80f0f0f0f00000000ff000000ff0000000000ff000000ff00fcfcfcfccccccccc3030303030303030f0f0f0f000000000fcfcfcfcfcfcfcfc3333333300000000ffffffff00000000ffff0000ffff0000aaaaaaaaaaaaaaaaccccccccccccccccff00ff00ff00ff00f0f0f0f0f0f0f0f0
def sp : Nat → Nat → List Nat → List Nat
  | 0, _, r => r
  | n + 1, w, r => Nat.mod w 18446744073709551616 :: sp n (Nat.div w 18446744073709551616) r
def unW : List Nat → List Nat
  | [] => []
  | c :: cs => sp 64 c (unW cs)
def gW (i : Nat) : Nat := Nat.land (Nat.shiftRight WT (Nat.mul 64 i)) 18446744073709551615
def rdI : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, b :: r =>
    if Nat.blt b 8 then b :: rdI f r
    else if Nat.blt b 13 then
      match r with
      | x :: r => Nat.add (Nat.add 8 (Nat.mul 16 (Nat.sub b 8))) x :: rdI f r
      | [] => []
    else if Nat.blt b 15 then
      match r with
      | x :: y :: r => Nat.add (Nat.add 88 (Nat.mul 256 (Nat.sub b 13))) (Nat.add (Nat.mul 16 x) y) :: rdI f r
      | _ => []
    else
      match r with
      | x :: y :: z :: r => Nat.add (Nat.mul 256 x) (Nat.add (Nat.mul 16 y) z) :: rdI f r
      | _ => []
def frc {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (Nat.succ n)
def grS : Nat → Nat → List Nat → List Nat → List (List Nat)
  | 0, _, _, _ => []
  | _ + 1, _, [], _ => []
  | f + 1, 0, n :: r, _ => grS f n r []
  | f + 1, 1, i :: r, acc => frc (gW i) (fun w => (w :: acc) :: grS f 0 r [])
  | f + 1, c + 2, i :: r, acc => frc (gW i) (fun w => grS f (c + 1) r (w :: acc))
def dS (F : Nat) (c : List Nat) : List (List Nat) := grS F 0 (rdI F (unpack16 (unW c))) []
def rdH (pal : List (List Nat)) (prev nw : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 10 then
      let h := get16D pal b
      rdH pal h nw n bs (h :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 10 (Nat.add (Nat.mul 16 (Nat.sub b 10)) x))
        rdH pal h nw n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 13 then frc nw (fun v => rdH pal v (Nat.succ v) n bs (v :: acc))
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.blt r 14 then rdH pal prev nw n rest (pushRep prev (Nat.add r 2) acc)
        else
          match rest with
          | x :: y :: rest2 =>
            if Nat.beq r 14 then rdH pal prev nw n rest2 (pushRep prev (Nat.add 16 (Nat.add x (Nat.mul 16 y))) acc)
            else
              let h := get16D pal (Nat.add 58 (Nat.add x (Nat.mul 16 y)))
              rdH pal h nw n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
    else
      match bs with
      | x :: y :: z :: rest =>
        let h := Nat.add x (Nat.mul 16 (Nat.add y (Nat.mul 16 z)))
        if Nat.beq h 4095 then
          match rest with
          | a :: b :: c :: d :: e :: rest2 =>
            let h := Nat.add a (Nat.mul 16 (Nat.add b (Nat.mul 16 (Nat.add c (Nat.mul 16 (Nat.add d (Nat.mul 16 e)))))))
            rdH pal h nw n rest2 (h :: acc)
          | _ => acc.reverse
        else rdH pal h nw n rest (h :: acc)
      | _ => acc.reverse
def dH (P : List (List Nat)) (nw n : Nat) (c : List Nat) : List Nat := rdH P 0 nw n (unpack16 (unW c)) []

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_1 := dS 3 [0x322]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 2 := lowSearch s0_B s0_l_1 (by decide +kernel)

def s1_T : Nat := 3182967604875373612
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (12297829382473034410,2,[1,2],false) := mkSlice (w := 1) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(12297829382473034410,2,[1,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32]
def s1_QM : List Nat := [1,2,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 31 3 5 32 (ofL [1057]) (ofL [32767]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_2 := dS 8 [0xf82034b203]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 1 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x3203]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (dH s1_P 1 4 [0xdd0]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 2893606913523066920
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (12297829382473034410,2,[1,2],false) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(12297829382473034410,2,[1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,32]
def s2_QM : List Nat := [1,2,4,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 63 2 6 64 (ofL [65]) (ofL [4095]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 := dS 4 [0x3203]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 1 2 [0x1e0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 := dS 4 [0x3203]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 9404222468949967490
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,2,[1,2],true) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,2,[1,2],true)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,128]
def s4_QM : List Nat := [1,4,8,16,32,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 63 2 6 64 (ofL [65]) (ofL [4095]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 := dS 4 [0x3203]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 1 2 [0x1e0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 10995706271387654296
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (17361641481138401520,2,[0,1],true) := mkSlice (w := 4) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(17361641481138401520,2,[0,1],true)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16,128]
def s5_QM : List Nat := [1,2,4,32,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 31 3 5 32 (ofL [1057]) (ofL [32767]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_2 := dS 8 [0x1832399323]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 1 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := by decide +kernel
def s5_d_3 := dS 4 [0x3203]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (dH s5_P 1 4 [0xd0d0]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 11140386617063807642
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (3689348814741910323,2,[0,2],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (17361641481138401520,2,[0,1],true) := mkSlice (w := 4) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(3689348814741910323,2,[0,2],false),(17361641481138401520,2,[0,1],true)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,16,128]
def s6_QM : List Nat := [1,4,32,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 2 2 15 4 4 16 (ofL [4369]) (ofL [65535]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1]]
def s6_d_2 := dS 3 [0x1832]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 2 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 1 = s6_d_2.length := by decide +kernel
def s6_d_3 := dS 4 [0x3203]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 1) (nx := s6_x_2) (dH s6_P 2 4 [0xd10e0]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 4485090715960753726
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,2,[1,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,2,[1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16,32]
def s7_QM : List Nat := [1,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 7 5 3 8 (ofL [4681]) (ofL [32767]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_2 := dS 8 [0x20f932eb03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 1 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := by decide +kernel
def s7_d_3 := dS 4 [0x3203]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (dH s7_P 1 4 [0xd0d]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 9415481639819707050
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,4,[3,1,2],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,5,7,9,15],[0,2,4,6,8,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,32,128,512,32768]
def s8_QM : List Nat := [1,4,16,64,256,1024,2048,4096,8192,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 := dS 5 [0x32014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 1 2 [0x7e0]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 11004713608083445944
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (17294086455919964160,2,[0,1],true) := mkSlice (w := 12) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(17361641481138401520,4,[3,1,0],true),(17294086455919964160,2,[0,1],true),(71777214294589695,3,[0,2,1],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,32,128,2048,4096,32768]
def s9_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 3 3 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2]]
def s9_d_4 := dS 5 [0x32014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 3 5 [0x2e0112]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 12154274953883855020
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s10_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 := dS 5 [0x32014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 0 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 621506232009623712
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [32,128,2048]
def s11_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 8191 3 13 8192 (ofL [67117057]) (ofL [549755813887]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 := dS 5 [0x32014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 1 2 [0x7e0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 11000209939735550120
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,5,7,11,12,15],[0,1,2,4,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,32,128,2048,4096,32768]
def s12_QM : List Nat := [1,2,4,16,64,256,512,1024,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 3 3 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2]]
def s12_d_5 := dS 5 [0x32014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 3 10 [0x3e19e01e21e11e0]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 11000772898279037098
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (3472328296227680304,2,[0,3],false) := mkSlice (w := 4) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false),(3472328296227680304,2,[0,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,5,7,11,12,15],[0,2,4,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,32,128,2048,4096,32768]
def s13_QM : List Nat := [1,4,16,64,256,512,1024,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 2 2 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1]]
def s13_d_4 := dS 5 [0x32014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 2 3 [0x7e01]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 783638292533873376
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (2459565876494606882,2,[2,3],false) := mkSlice (w := 1) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(3689348814741910323,4,[0,2,3],false),(2459565876494606882,2,[2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(2,0,1)]),(0,[(0,0,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [32,64,128,512,2048]
def s14_QM : List Nat := [1,2,4,8,16,256,1024,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 5 5 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3,4,7]]
def s14_d_3 := dS 15 [0x3bb8324d5e201491e2014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 5 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 3 = s14_d_3.length := by decide +kernel
def s14_d_4 := dS 48 [0xb8320153b3201532012b532790159b32015c932015b932015f832015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 3) (nx := s14_x_3) (dH s14_P 5 28 [0x510d01022d10d221024102310210]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 8 = s14_d_4.length := by decide +kernel
def s14_d_5 := dS 5 [0x32014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 8) (nx := s14_x_4) (dH s14_P 5 22 [0xdddd112e01e122d2d2d2d12e0]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 791519712142691068
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(1085102592571150095,3,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,16,32,64,128,512,2048]
def s15_QM : List Nat := [1,2,256,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1]]
def s15_d_4 := dS 5 [0x32014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 2 4 [0x3e011]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 12451517064844979404
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,64,128,1024,2048,8192,32768]
def s16_QM : List Nat := [1,2,16,32,256,512,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 := dS 5 [0x32014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 1 1 [0x0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 48414434739880108
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,32,128]
def s17_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 4095 4 12 4096 (ofL [68736258049]) (ofL [281474976710655]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 := dS 5 [0x32014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 0 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 622069190553110690
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,5,7,11],[0,2,3,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,32,128,2048]
def s18_QM : List Nat := [1,4,8,16,64,256,512,1024,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 4095 4 12 4096 (ofL [68736258049]) (ofL [281474976710655]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 := dS 5 [0x32014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 1 2 [0x8e0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 789267877968743156
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (2459565876494606882,2,[2,3],false) := mkSlice (w := 1) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (14757395258967641292,4,[3,2,0],true) := mkSlice (w := 2) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (868082074056920076,2,[0,3],true) := mkSlice (w := 2) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(1085102592571150095,4,[0,3,1],false),(2459565876494606882,2,[2,3],false),(14757395258967641292,4,[3,2,0],true),(3689348814741910323,4,[0,2,3],false),(868082074056920076,2,[0,3],true)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(3,[(0,0,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,4,5,6,7,9,11],[0,1,3,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,16,32,64,128,512,2048]
def s19_QM : List Nat := [1,2,8,256,1024,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 6 6 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[1,2,0,3,4,5]]
def s19_d_4 := dS 12 [0x9b32015c932015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 6 5 [0x1501]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 2 = s19_d_4.length := by decide +kernel
def s19_d_5 := dS 5 [0x32014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 2) (nx := s19_x_4) (dH s19_P 6 23 [0x1e2330e102e200d0d1e20430e100]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 10993454437213706384
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (71777214294589695,4,[2,0,1],false) := mkSlice (w := 0) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (67555025218437360,2,[0,1],true) := mkSlice (w := 4) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false),(71777214294589695,4,[2,0,1],false),(67555025218437360,2,[0,1],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(3,0,2)]),(0,[(3,1,2)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[4,7,11,12,15],[0,1,2,3,5,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,128,2048,4096,32768]
def s20_QM : List Nat := [1,2,4,8,32,64,256,512,1024,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 5 5 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[1,2,0,3,4]]
def s20_d_3 := dS 15 [0x356e214321dd1433deb014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 5 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 3 = s20_d_3.length := by decide +kernel
def s20_d_4 := dS 48 [0x1832015396e20159932015f83201594d320154b3201532eb01533d32015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 3) (nx := s20_x_3) (dH s20_P 5 28 [0x4102103310210202d102d120005fd20]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 8 = s20_d_4.length := by decide +kernel
def s20_d_5 := dS 5 [0x32014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 8) (nx := s20_x_4) (dH s20_P 5 23 [0x4e20e01d11d220e01d11ddddd]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 12172289627275438316
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s21_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 := dS 5 [0x32014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 0 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 209983536720642794
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,32,64,128,512]
def s22_QM : List Nat := [1,4,16,256,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_4 := dS 5 [0x32014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 0 0 []) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 766186577685777058
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s23_B s2_B s2_L (by decide +kernel)
def s23_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,5,7,9,11],[0,2,3,4,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,32,128,512,2048]
def s23_QM : List Nat := [1,4,8,16,64,256,1024,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 := dS 5 [0x32014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 1 2 [0x7e0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 1148998387256922098
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,4,[2,3,1],true) := mkSlice (w := 1) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (1229782938247303441,2,[2,3],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,4,[2,3,1],true),(1229782938247303441,2,[2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,4,5,6,7,8,9,10,11],[0,2,3,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,16,32,64,128,256,512,1024,2048]
def s24_QM : List Nat := [1,4,8,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 2 2 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1]]
def s24_d_4 := dS 5 [0x32014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 2 4 [0x6e01e1]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 1074687859516641002
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s25_B s2_B s2_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,6,7,9,10,11],[0,2,4,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,32,64,128,512,1024,2048]
def s25_QM : List Nat := [1,4,16,256,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 := dS 5 [0x32014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 1 2 [0x0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 1071873066799206112
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s26_B s2_B s2_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[5,6,7,9,10,11],[0,1,2,3,4,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [32,64,128,512,1024,2048]
def s26_QM : List Nat := [1,2,4,8,16,256,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 := dS 5 [0x32014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s26_P 1 2 [0x2e0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 6949107484245110896
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,6,14),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (17361641481138401520,6,[1,0,3,4],true) := mkSlice (w := 4) s27_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (6148914691236517205,5,[2,1,4,3],false) := mkSlice (w := 0) s27_B s8_B s8_L (by decide +kernel)
def s27_Z : List SliceD := [(17361641481138401520,6,[1,0,3,4],true),(6148914691236517205,5,[2,1,4,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[4,5,6,12,13,20,21,22,29,30],[0,1,2,3,7,8,9,10,11,14,15,16,17,18,19,23,24,25,26,27,28,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [16,32,64,4096,8192,1048576,2097152,4194304,536870912,1073741824]
def s27_QM : List Nat := [1,2,4,8,128,256,512,1024,2048,16384,32768,65536,131072,262144,524288,8388608,16777216,33554432,67108864,134217728,268435456,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 2 2 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1]]
def s27_d_6 := dS 6 [0x320145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s27_P 2 4 [0x1cee06e1]) s27_cfg (LevelN_nil true s27_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 7383143831169282610
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,20,28),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,5,[4,1,2,3],false) := mkSlice (w := 0) s28_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (17361641481138401520,5,[1,0,3,4],true) := mkSlice (w := 4) s28_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (4222189076152335,4,[4,0,1],false) := mkSlice (w := 0) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (18446462603027742720,5,[2,3,0,1],false) := mkSlice (w := 16) s28_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (17294086455919964160,4,[1,0,4],true) := mkSlice (w := 12) s28_B s6_B s6_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,5,[4,1,2,3],false),(17361641481138401520,5,[1,0,3,4],true),(4222189076152335,4,[4,0,1],false),(18446462603027742720,5,[2,3,0,1],false),(17294086455919964160,4,[1,0,4],true)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,4,5,9,12,13,17,18,20,21,22,25,26,29,30],[0,2,3,6,7,8,10,11,14,15,16,19,23,24,27,28,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,16,32,512,4096,8192,131072,262144,1048576,2097152,4194304,33554432,67108864,536870912,1073741824]
def s28_QM : List Nat := [1,4,8,64,128,256,1024,2048,16384,32768,65536,524288,8388608,16777216,134217728,268435456,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 5 5 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[2,1,3,0,4]]
def s28_d_6 := dS 6 [0x320145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s28_P 5 16 [0x22e07e11e200e40e02e105ee3]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 14481377862776008816
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,6,14),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,5,[2,1,4,3],false) := mkSlice (w := 0) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (14757395258967641292,4,[4,2,0,3],false) := mkSlice (w := 2) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (12297829382473034410,5,[4,1,2,3],false) := mkSlice (w := 1) s29_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (17361641481138401520,6,[3,0,1,4],true) := mkSlice (w := 4) s29_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (18374966859414961920,6,[1,4,2,0],false) := mkSlice (w := 8) s29_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (18446462603027742720,4,[1,2,0,3],false) := mkSlice (w := 16) s29_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (57421771435671756,3,[4,2,0],false) := mkSlice (w := 2) s29_B s3_B s3_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,5,[2,1,4,3],false),(14757395258967641292,4,[4,2,0,3],false),(12297829382473034410,5,[4,1,2,3],false),(17361641481138401520,6,[3,0,1,4],true),(18374966859414961920,6,[1,4,2,0],false),(18446462603027742720,4,[1,2,0,3],false),(57421771435671756,3,[4,2,0],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_6
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(0,1,2)]),(4,[(0,0,3)]),(5,[]),(6,[]),(3,[]),(3,[(3,1,2)]),(3,[(0,2,3)]),(4,[(2,0,3)]),(4,[]),(4,[(0,0,1)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(3,[(3,2,3)]),(4,[(2,0,1)]),(4,[(1,0,1)]),(4,[(3,0,1)]),(3,[(0,2,3),(2,0,4)]),(3,[(1,2,3),(0,0,4)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[4,5,6,12,13,19,20,21,22,23,27,30,31],[0,1,2,3,7,8,9,10,11,14,15,16,17,18,24,25,26,28,29])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [16,32,64,4096,8192,524288,1048576,2097152,4194304,8388608,134217728,1073741824,2147483648]
def s29_QM : List Nat := [1,2,4,8,128,256,512,1024,2048,16384,32768,65536,131072,262144,16777216,33554432,67108864,268435456,536870912]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 21 21 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[1,0,2,5,4,9,3,6,10,12,15,7,8,11,14,16],[13,17,18,19,20,21,22,23,24]]
def s29_d_5 := dS 47 [0x32092d454bd320454bd335d204656d94d2014694d35d2014656d33d2014633d35d20146]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s29_P 21 12 [0xaa4e79a0e74780e74]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 7 = s29_d_5.length := by decide +kernel
def s29_d_6 := dS 40 [0xe832014656d32014632014296335d2014694d2014533d20145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 7) (nx := s29_x_5) (dH s29_P 21 139 [0xa0a30e00a0a00508a4400a660e01100e2015a5a1e4a3033eaca005a4434a663531220e340400d07a3e6a000e302021210100991e503305500d9d2e91e533daba21211e87e2a0d0d1e81e2a9e20e11e47e60d0d3e43e6de1211]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 6 = s29_d_6.length := by decide +kernel
def s29_d_7 := dS 6 [0x320145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 6) (nx := s29_x_6) (dH s29_P 21 30 [0x1e3a7e1adddd1e3a1e1a212121212121d212d1]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def s30_T : Nat := 14481598349217167608
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,20,28),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (18374966859414961920,4,[1,2,0,4],false) := mkSlice (w := 8) s30_B s21_B s21_L (by decide +kernel)
def s30_Z : List SliceD := [(18374966859414961920,4,[1,2,0,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,4,5,6,7,11,12,13,14,15,19,20,21,22,23,27,30,31],[0,1,2,8,9,10,16,17,18,24,25,26,28,29])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,16,32,64,128,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,134217728,1073741824,2147483648]
def s30_QM : List Nat := [1,2,4,256,512,1024,65536,131072,262144,16777216,33554432,67108864,268435456,536870912]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 := dS 6 [0x320145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s30_P 1 1 [0x0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 4550921543737679624
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,5,[4,3,1,2],false) := mkSlice (w := 1) s31_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (18446462603027742720,5,[3,0,1,2],false) := mkSlice (w := 16) s31_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (71777214294589695,5,[0,4,1,2],false) := mkSlice (w := 0) s31_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (281470681808895,5,[3,0,1,2],false) := mkSlice (w := 0) s31_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (3472328296227680304,3,[4,3,0],false) := mkSlice (w := 4) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (17361641481138401520,4,[4,3,0,1],false) := mkSlice (w := 4) s31_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (3689348814741910323,4,[4,3,0,2],false) := mkSlice (w := 0) s31_B s16_B s16_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,5,[4,3,1,2],false),(18446462603027742720,5,[3,0,1,2],false),(71777214294589695,5,[0,4,1,2],false),(281470681808895,5,[3,0,1,2],false),(3472328296227680304,3,[4,3,0],false),(17361641481138401520,4,[4,3,0,1],false),(3689348814741910323,4,[4,3,0,2],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,8,9,10,11,12,19,21,24,25,26,27,28,29],[0,1,2,4,5,6,7,13,14,15,16,17,18,20,22,23,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [8,256,512,1024,2048,4096,524288,2097152,16777216,33554432,67108864,134217728,268435456,536870912]
def s31_QM : List Nat := [1,2,4,16,32,64,128,8192,16384,32768,65536,131072,262144,1048576,4194304,8388608,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 7 7 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[1,3,2,4,0,5,6]]
def s31_d_6 := dS 6 [0x320145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s31_P 7 21 [0x3e00e101e210e0130e23355601ee4]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 4334731169387515656
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12249977906276641280,4,[2,1,4],true) := mkSlice (w := 9) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (1229782938247303441,4,[3,2,4],false) := mkSlice (w := 0) s32_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (6148820867675914240,4,[3,1,2],false) := mkSlice (w := 16) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (3689348814741910323,6,[2,4,3,0],false) := mkSlice (w := 0) s32_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (71777214294589695,5,[0,4,1,2],false) := mkSlice (w := 0) s32_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (1085102592571150095,4,[1,3,0,4],false) := mkSlice (w := 0) s32_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (18446462603027742720,5,[0,3,1,2],false) := mkSlice (w := 16) s32_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (12297829382473034410,6,[4,3,1,2],false) := mkSlice (w := 1) s32_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (6148914691236517205,5,[3,4,1,2],false) := mkSlice (w := 0) s32_B s18_B s18_L (by decide +kernel)
def s32_Z : List SliceD := [(12249977906276641280,4,[2,1,4],true),(1229782938247303441,4,[3,2,4],false),(6148820867675914240,4,[3,1,2],false),(3689348814741910323,6,[2,4,3,0],false),(71777214294589695,5,[0,4,1,2],false),(1085102592571150095,4,[1,3,0,4],false),(18446462603027742720,5,[0,3,1,2],false),(12297829382473034410,6,[4,3,1,2],false),(6148914691236517205,5,[3,4,1,2],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(3,[(0,0,1)]),(3,[(3,0,1)]),(6,[]),(7,[]),(4,[(0,1,3)]),(8,[]),(7,[(0,0,3)]),(7,[(2,0,3)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,8,9,10,11,19,21,26,27,28,29],[0,1,2,4,5,6,7,12,13,14,15,16,17,18,20,22,23,24,25,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8,256,512,1024,2048,524288,2097152,67108864,134217728,268435456,536870912]
def s32_QM : List Nat := [1,2,4,16,32,64,128,4096,8192,16384,32768,65536,131072,262144,1048576,4194304,8388608,16777216,33554432,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 14 14 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,1,4,2,5,7,3,6,8,9,10,11,12,13]]
def s32_d_6 := dS 20 [0xb320146321b01469b20145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s32_P 14 47 [0xe345333a442002330e5110010a0a41e342002332e7132a9e31e0be1ce0]) s32_cfg (LevelN_nil true s32_T 5) rfl rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 3 = s32_d_6.length := by decide +kernel
def s32_d_7 := dS 6 [0x320145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 3) (nx := s32_x_6) (dH s32_P 14 30 [0x202d88d2002ae6101010d990e0101e11a]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 8 := lowSearch s32_B s32_l_7 (by decide +kernel)

def s33_T : Nat := 4334784083384614696
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s33_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (6148914691236517205,5,[3,4,1,2],false) := mkSlice (w := 0) s33_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (18446462603027742720,5,[0,3,1,2],false) := mkSlice (w := 16) s33_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (3689348814741910323,4,[2,3,0,4],false) := mkSlice (w := 0) s33_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (12297829382473034410,5,[3,4,1,2],false) := mkSlice (w := 1) s33_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (1085102592571150095,4,[1,3,0,4],false) := mkSlice (w := 0) s33_B s21_B s21_L (by decide +kernel)
def s33_Z : List SliceD := [(1095216660735,4,[0,1,2],false),(6148914691236517205,5,[3,4,1,2],false),(18446462603027742720,5,[0,3,1,2],false),(3689348814741910323,4,[2,3,0,4],false),(12297829382473034410,5,[3,4,1,2],false),(1085102592571150095,4,[1,3,0,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[3,5,8,9,10,11,12,13,19,21,26,27,28,29],[0,1,2,4,6,7,14,15,16,17,18,20,22,23,24,25,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [8,32,256,512,1024,2048,4096,8192,524288,2097152,67108864,134217728,268435456,536870912]
def s33_QM : List Nat := [1,2,4,16,64,128,16384,32768,65536,131072,262144,1048576,4194304,8388608,16777216,33554432,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 6 6 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,3,1,2,4,5]]
def s33_d_5 := dS 7 [0x3207146]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s33_P 6 5 [0x3142]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 1 = s33_d_5.length := by decide +kernel
def s33_d_6 := dS 6 [0x320145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 1) (nx := s33_x_5) (dH s33_P 6 21 [0x4e00e34e00e32e0151d13e2447e2]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def stop_T : Nat := 4334784082627534600
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8),(4,12,28),(5,5,37)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148820866244280320,4,[3,1,2],false) := mkSlice (w := 48) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (730144440490,4,[5,1,2],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1095216660480,4,[0,1,2],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (65535,5,[3,0,1,2],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3674993371882992384,6,[4,0,2,5],true) := mkSlice (w := 8) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1229764173535182848,4,[3,2,5],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (2449995581255328256,4,[4,2,5],true) := mkSlice (w := 9) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6124988953138320640,6,[2,1,4,5],true) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3472328296227680304,4,[5,3,0,4],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (12297641735351828480,6,[5,3,1,2],false) := mkSlice (w := 17) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1224997790627664128,4,[4,2,5],true) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (6124988951712235520,4,[1,2,4],true) := mkSlice (w := 40) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (52982716575792,3,[5,3,0],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (1085102592318504960,4,[1,3,0,4],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (18446744069414584320,7,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3689292520605548544,6,[2,5,3,0],false) := mkSlice (w := 16) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (6124895494649937920,4,[2,1,5],true) := mkSlice (w := 24) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (71776119061217280,4,[0,1,2],false) := mkSlice (w := 48) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (2459565876494606882,5,[5,2,3,4],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (264913582878960,4,[5,3,0,1],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (12297829379609722880,5,[3,4,1,2],false) := mkSlice (w := 33) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (187647121162240,4,[3,1,2],false) := mkSlice (w := 33) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (281470681808895,7,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (3689348814741910323,8,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (1085086035472220160,4,[1,3,0,5],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (3689348813882916864,4,[2,3,0,4],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (12249977903424471040,4,[1,2,4],true) := mkSlice (w := 41) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (6148914691236517205,7,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (12297829382473034410,7,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (18446462603027742720,8,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (12249977906276641280,5,[2,1,4,5],true) := mkSlice (w := 9) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (12249790989299875840,4,[2,1,5],true) := mkSlice (w := 25) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (2459528347070365696,4,[2,5,3],false) := mkSlice (w := 17) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (281470681743360,5,[3,0,1,2],false) := mkSlice (w := 32) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (1085102592571150095,5,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (37529424241186,3,[5,3,2],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (730144440320,2,[1,2],false) := mkSlice (w := 33) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (47850746040811520,2,[1,2],false) := mkSlice (w := 49) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(6148820866244280320,4,[3,1,2],false),(730144440490,4,[5,1,2],false),(1095216660480,4,[0,1,2],false),(65535,5,[3,0,1,2],false),(3674993371882992384,6,[4,0,2,5],true),(1229764173535182848,4,[3,2,5],false),(2449995581255328256,4,[4,2,5],true),(6124988953138320640,6,[2,1,4,5],true),(3472328296227680304,4,[5,3,0,4],false),(12297641735351828480,6,[5,3,1,2],false),(1224997790627664128,4,[4,2,5],true),(6124988951712235520,4,[1,2,4],true),(52982716575792,3,[5,3,0],false),(1085102592318504960,4,[1,3,0,4],false),(18446744069414584320,7,[0,1,2,3,4],false),(3689292520605548544,6,[2,5,3,0],false),(6124895494649937920,4,[2,1,5],true),(71776119061217280,4,[0,1,2],false),(2459565876494606882,5,[5,2,3,4],false),(264913582878960,4,[5,3,0,1],false),(12297829379609722880,5,[3,4,1,2],false),(187647121162240,4,[3,1,2],false),(281470681808895,7,[0,1,2,3,5],false),(3689348814741910323,8,[0,2,3,4,5],false),(1085086035472220160,4,[1,3,0,5],false),(3689348813882916864,4,[2,3,0,4],false),(12249977903424471040,4,[1,2,4],true),(6148914691236517205,7,[1,2,3,4,5],false),(12297829382473034410,7,[1,2,3,4,5],false),(18446462603027742720,8,[0,1,2,3,5],false),(12249977906276641280,5,[2,1,4,5],true),(12249790989299875840,4,[2,1,5],true),(2459528347070365696,4,[2,5,3],false),(281470681743360,5,[3,0,1,2],false),(1085102592571150095,5,[0,1,3,4,5],false),(37529424241186,3,[5,3,2],false),(730144440320,2,[1,2],false),(47850746040811520,2,[1,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(4,[(0,2,3)]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[(0,1,4)]),(24,[]),(23,[]),(23,[(3,1,4)]),(4,[(3,2,3)]),(25,[]),(26,[]),(23,[(2,1,4)]),(4,[(2,2,3)]),(15,[(0,0,1)]),(27,[]),(28,[]),(14,[(1,1,2)]),(23,[(1,1,4)]),(29,[]),(23,[(0,1,4),(2,3,5)]),(29,[(0,2,4)]),(4,[(0,2,3),(2,0,4)]),(4,[(1,2,3)]),(16,[(3,1,2)]),(29,[(3,2,4)]),(9,[(0,0,3)]),(22,[(3,1,2)]),(23,[(3,0,1)]),(15,[(1,0,1)]),(23,[(0,0,1)]),(15,[(3,0,1)]),(4,[(0,0,2)]),(9,[(1,2,3)]),(23,[(1,0,1)]),(15,[(2,0,1)]),(23,[(0,0,1),(0,1,4)]),(23,[(3,0,1),(0,1,4)]),(4,[(0,0,3)]),(4,[(2,0,2)]),(4,[(1,2,3),(0,0,4)]),(9,[(2,0,2)]),(11,[(3,1,2)]),(16,[(1,1,2)]),(29,[(1,1,2)]),(29,[(3,1,2)]),(23,[(1,1,4),(0,3,5)]),(9,[(2,0,3)]),(4,[(0,2,3),(1,0,4)]),(1,[(0,0,2)]),(30,[]),(31,[]),(32,[]),(29,[(2,0,3)]),(9,[(3,2,3)]),(33,[]),(4,[(2,2,3),(3,2,3)]),(29,[(1,1,3)]),(9,[(1,0,2)]),(4,[(3,0,3)]),(29,[(3,1,3)]),(29,[(0,2,3)]),(29,[(3,2,3)]),(29,[(1,2,3)]),(29,[(2,2,3)]),(9,[(2,1,3)]),(29,[(0,3,4)]),(4,[(2,0,3)]),(34,[]),(15,[(0,0,2)]),(23,[(3,0,4)]),(23,[(1,0,4)]),(35,[]),(29,[(3,3,4)]),(23,[(0,0,1),(2,1,4)]),(23,[(3,0,1),(2,1,4)]),(15,[(0,0,1),(1,0,1)]),(36,[]),(37,[]),(4,[(1,0,3)]),(6,[(3,0,2)]),(15,[(3,0,2)]),(7,[(0,0,2)]),(7,[(3,0,2)]),(17,[(2,0,1)]),(15,[(2,0,1),(2,2,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,8,9,10,11,12,19,24,25,26,27,35,37,40,41,42,43,44,45,51,53,58,59,60,61],[0,1,2,4,5,6,7,13,14,15,16,17,18,20,21,22,23,28,29,30,31,32,33,34,36,38,39,46,47,48,49,50,52,54,55,56,57,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,256,512,1024,2048,4096,524288,16777216,33554432,67108864,134217728,34359738368,137438953472,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,2251799813685248,9007199254740992,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,2,4,16,32,64,128,8192,16384,32768,65536,131072,262144,1048576,2097152,4194304,8388608,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,68719476736,274877906944,549755813888,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,4503599627370496,18014398509481984,36028797018963968,72057594037927936,144115188075855872,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 105 105 549755813887 25 39 549755813888 (ofL [549755813889,144115188076118016,68719476736,18014398509514752,8589934592,2251799813689344,1073741824,281474976711168,134217728,35184372088896,16777216,4398046511112,2097152,549755813889,144115188076118016,68719476736]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,3,1,2,5,4,8,6,7,13,9,11,12,10,20,14],[21,23,15,17,18,25,16,22,29,19,28,24,33,36,32,38],[26,27,30,31,34,35,40,42,41,46,39,45,43,48,37,44],[52,50,51,59,54,47,49,57,55,56]]
def stop_d_4 := dS 48 [0x36a008d2853c3ccd015d7e071d155f6e071b1d52061d13fd576d20b1d55d9d207b55362d1a145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 105 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 8 = stop_d_4.length := by decide +kernel
def stop_d_5 := dS 858 [0xa02818b6e0d32028163202816de6320281d1d6383c3201650e3c320163202815de63c32018b6389a3028169a302818b6d4e201456383e9028163e902818b63936a028166937c0281636a0281da63c3201da69a30281da6654e3018964ad6308956306ae189663fcd0ea16630ea1afd638378209c66300c1dfd6630a81dfd6378200c1624d3782016c83200c1638362d2016a0e362d201669bd306b166308ed146c9d630ea16630ea1ffd654d630ea16630ea126d66302891d1663028fed1669d60281466028ded146643d0d5d1466cbd30284663a0281466d9028146e0d3782016493200c16320800c162010a98d56300c1886d1e8a320163ba85d0129664d36a0801618347d0156387e081d15681e2071d15641e2071d4562c2061d15676d2061d485676d2061d4563209819fd638d2d3201670ed2d32016d2d3201e3d6320981d1d63886d3201660e86d3201618071d1456209812fd46d820c5d15610e2071b1d620713fdb1d62061d1b1d563868209c56209814fd466820c5d15620981b1d5668204ed156687c098156d9d682015640d5c68205640d68207b5620987b446d609207bc0d5620987bc0d5618077bc0d56b9d6306b1666806b14644d6306b16377e0c3d156f8362d2146bad66c0146c82a32a84662a3028462a3208a846093781a146631a080d16c831aa81466375d1a01639631a016672d1a014672d1a01456,0x6bd30ea1562010ac8d5c835ae90164935ae9016383bae90163247d080168a325a01652e8a32016d0e8a320168a32ccd01629d3c32016383285d0169a35a08016d6d320801635ae90801636a7c0801684e2091d15695e2091d156383209c286f1d36a028166932008d28636]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 8) (nx := stop_x_4) (dH stop_P 105 41 [0x1a1a1106ff06ff070fd1d0e12c2c171eda33113d06bfdca06cfdd006af046fd0e07069f069f0d]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 123 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1422 [0x576820eed1457c4e201456d8b4d201457095c3204575c32098457185c307457d85c207457d82038d14576301bfd5d82048d14570bd630146d837d071457b9d3206b15768206b145744d3206b15744d6328c0176306b146638c06b14751e320c3d1576820c3d145765934a0466593e9014765930281475934a074576ad34d32014734d583201475860d3080147bb60d3080457b85860d30457b860d30804576c93e901476c93028147637882d0147096382d01476382d0a8147c86382d0147c8c4d3201476993028147c4d32080147b963028147684d992014784d99201457355d028145768bd320147638cd20147630f9281478bd3201457cb30281457cb63780147c8cb630147cb6308014738cd201457cb3098145709f8378214760cd3201476f832080d176bbd320147c8f832a81476f83275d017c8325d20147396f8320176f83028147f83208a8147bbd3201457325d20801470cd32014576f872d20147f872d20145766c2014666c2014576c2014886e86c201566c75e201457f4e6c201457bad6c2014576c218e014572a3202845762a37820470962a3204762a320a847c862a320475862a3204762a32080472a320a8457092a3204572a32098457d82a20745739320a2d5639321a015763781a014709631a0147631a0a8147c8631a0147652d1a014658631a0147631a080147652d1a0145761a0f914661a0f91457,0x37c0987157320981e3df3d72cd209814573cd20981457383e90715749380932017383207a0d57e0d320715732071d1d5732098fc14738320981a9786d320146389a307157320fb715732071f5d573241d0715737c071562ad3932015734a09814573a20981457d920981457ab18071457180711c457d82081d145720712fd4573809d820157d8e4e20145769d82098147d820981914738d82098157d820984815740dd82098157d820981e3d573818d807157d805d2098147d820981400e744ed8071457d820ced145739682015639682080157682081d145720714fd4572071b1d563809682015768209c14576826e2014576968209814768209819147386820981576820984815740d682015640d6820981576820981e3d5789d682014576820aed145768205ed1457e9d6820145799d682014576820bed14570ad6820145768202ed1457381868071571868098145718680ec1457b4d6820981476820981446d7f6d6820981570968201c0d576820981c0d571868071c0d57095c68204575c682098457185c68074570968207b4576820987b4571868077b4572077b4546d72077bc0d5640d683201576805d20145718d868014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 123) (nx := stop_x_5) (dH stop_P 105 462 [0x80f1d2020a3308df20011a220008efda0108dfdd166d1660baba1c0daca203df5e2aba122020a0d2241a08af02270427d2d2046f40e22a2a2042a1e03df0e2a0e02a00084f77dd43a2a00082f2aca2ad1e3a4e2a3a3a4085f7dad2a061f060f8b7d0d2acad1e2a07ef07dfd3e2a6c0d2a00e2a02a02a02a00702a007cf2a007bf061fd007af079f0060fd0007bf8bd007cf07af07079f0e70d441e3ad00d1e4ae3a4079f4d0e42eb20a6771e400228e00e3a39e09e13e3a960040078f2ababa2a0077f7076f02baba076f077d047f0e7d1eead047f2a0d2a07531e2067f1a252ca821a1e70707070330071dada3005000e2a402a440204bf06ff074f091039c33c606ef03005ff072f06dfd3eb03cf03cf2a06cf3eb2a06bf03cf03cf12b071faa7705ff070f0202406af069f7744073f40e07702e42200d020071f200790703072fd30071f9430d070f4402d022002eeb0ba22ba06bf02baba0706ffd9070d0706dfdd00700e744776740e0994d0702e71e471e4d74d]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1384 [0xcd782014573200c1563200ca815724d320a81574938320a8173832080a817327908a8147f4d32080d15763200c15732048198d62010a00d886320198d4632097d1886327a097d18873201a8d886327a01a8d887384c327a01732097d156327a01a8d57385832bdd017320fb188632080fb18873201f5d886384c3208017387ad32080173863780188738630a8188732fa04ae1578ae832016320eae15672e320156a6d36a01295736a058d129573201bce56583ba0129632080b5d129736a0801296320801dce57320801cfd68a32012966964d32080173249e015680e22d32015702e22d32015722d3932015722d3201da5701d39320815701d32081da5718357d014572c182010a57581835a0157e0d18320157183201d1d571835a015a97183201f5d571835acc0157183ba019147183ba048157c0e183201571832013de571835a01536d71bd320156c8320fc14732c7e0146c83a201457c8d9201457183201ebe57c83200fd1473297e01461830281914718302848157f1d183028157dadc8201457c826dd0145745e201456320fae145761e32081d15732081d17de5720aae714572071d14562071d714572071d1914572c20710a572061d481562061d1456383209c75720d380932017b0e3207157320719fd57320c5d1563207c5d15732071ece57320981fd14738320981f3d7d2d320146d2d320981473204ed7157,0x63a78201476d9782014738603d320638603d3782076378019ce476fbd782014766cd7820147e2e637801473bd378201473789cd20147378203ae1473782b3d146378202ae1473809378201737862d201473863209c6378209c14763200c1663200ca81701e632016630a8189624d63201624d6320a817630a8116d66f4d32080d1763b8e0a81473837820a8173782080d163782093d1471bd632016c8634a0147c863a20147c86d920147c8320a3d14738c8320a817c832093d147c83279a8147362d2014603e63201669bd315d20176315d06b1476329dd014754d632fa017632fa0126d7630ea14663fa0ea14719d630189612d630189576373d0189573863e9016496301896386320a0d6e0d632016630116d563201d1d659d632016630189a966320fb1663241d0163863028166302818b679d630281476303ed281476e6d302814714d6302814763028d5d147643d3028147b863028147634a080147f2d634a014763a20801476d92080147637902814732080a3d14737820a1d147f0d378201473782dc1463782014ce473a78201457d978201457378201c1d637820fc147fbd782014576]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 123) (nx := stop_x_5) (dH stop_P 144 685 [0x11e30b0bd6333c3c0d00b4f0b2f3c09df0d0b4f2a1303e2a35531174742a12a0e19c39c9cdada130b3f11e30e9c30b3f3c01e2a39c6311da6606160e106da0da660dd1e10e611331eb0e12b1332b2b639a1a6300a3f39a0a2f10b1fd1d11e6d10e6074f2a2a111e3ebeb2a0aff0d047f0355d0abf0340aafaaaadd1eeadd11e31e2a34773132c2a1331133133a3a73e11e32a2c2c2e313477312e31e04b4b1e00a1f10e309c9c7e9a639e09e11e0333c1e0baba2e303e2a1e311733431332b2b30e1002a2a33ebeb1133e12b2bd2bd112c2c44002b2e12b112bdd12b00a5f0d12bdaa1a1a0a3f0a2f39a1a50e39a330d6439ad70e1604bf2a1e699177d11e61100147220a0f09ff3c3c000a0f3c339c9c23c0d108dfd09df3303ef1e33e2a3309efdada33d32adada3a3a331eda0e30e2a39a3360e3661139a3e300e2b0e03ef4e30e043f5e31e2b4e300e2b0112e30e043f0e351d1e30066d0e3223e2b2a01e2eaaaaa20aaaa620e01e61e30031e6d3309af0551e0eaeaaa0b00202a2a0e01e61e302a66d21eeb30e20020260013db01099fbaba0b001dbabaeb12b2b222b2b1ba1911e62020a1ba2a991e60e2020a771e4200d2077d6cd2e708bf7208bf002095f13d2a72ad72a0e8086f4e2a0e76c2a72a2a6cd74e2a0e7312085f3091f011a2200092fda0eb1221e2bba089f083f046fca1091fdd2a66d1e2a08ff12081f,0x5e34b4b1e3561161104bf2a4e6ea10b7f0b1f10b7f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1119 [0x201473285d0146389a320801758325a080173208018d1473832e9080173206ed15639326a08017398a32016320806ed15769327c08017326a0801da78a3201da69a320801da73241d0b8d5632028a1d147320284be147345d028146f0d32028147320289ed14736a02814632091d1563202891d157320281fce57380932028173209c2814769f1d320281732008d28157693202818b7320281918b732028fed157093202818b769d202814572028ded1457320281c1d632028fc14738320281a973c3201463c320281473202818ba979a302814614df1d32015714de6d201457f1d43d32015743d20d5d1457cbd32028457320809ed147320b5d2814736a080281473208091d157320fb281573c320801478a320281479a30802814738583202817583202818b73231d0281473e9028146693932028173241d02815737c02815669320281da7320281daa97377d0281457e2d327c0157393267d0157367d02814572bd3028145734a02814573a20281457d92028145732dd9204563241d02b5632d32e8e0457a2e32d3204573acd20481612d63018966373d0189663e6e018965b60189562010a00d66010a8953acd2014663a4a01466d94a0146f2d63a20147f2d6d920147642d34a0147642d3a20147642dd92014763d6e20147c3e632014711d632fcd01711d63201afd711d630ea14763bc0ea14763780189663784a0147,0x3208ed14576bd32fa0157c9d320ea157320ea1ffd5754d320ea157320ea126d5732099e15632fa01cce573207e04816320481c8d64ad32089562010a88d5c6d2010a5612d2010a563201c8d4635ae9015638c832e90175835ae901574958325a017493832e901738588a32017325a0a0d563ba018956385832ba01732ba85d01473bae901463247d015632017ce569a35a0156d6d320156d6d9a3201579a30189563257d0801473832080dc173832080b5d1769320fb16320fb1916a3e320156320fb91d1576932080fb1712e320156e0d320801632080116d6320801d1d6325a0801a97388a320168a320481629d8a3201642e8a320163c8a3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 123) (nx := stop_x_5) (dH stop_P 184 733 [0xe1f0b22550e00c3fd0d5f50e0f0ddfd0d8f0dff068f04b0baba1e22a2a33002a30e4b331e20d8f0dff3309bf3bd2a3300def0e9c022099f9c2e01e2a32200d7f0db22550e00d6f3c0221e03c002a2a33132a1e2600eeb0030ebeb001eeb33ebeb2b2bbaba222bbaba1c012a2a11e20110cdf001e10d3311e00e633ba0e00d6f0ba0cbf0ddf0d6f0d7f0caf0d8f300dd000e2a33d0e2a0d9f9300d3e2a0030e2a00d2a903d2a92a66960c6f0cafdd00d5f00c3fd0e2ebeb3221eba0c1f0d4f2a2a30e2a032eb2b2b0c0fd00bff0110e0330bef90bdf10bef3122131eeb0e12b112b1e2a0019aaaa0d0f0cef00eaeaebeb222b2b1ebadd2b00a9fba043f0e10d1f00c3fd0cff0c0fdd32eb2b2b11d043f102ca110a8f100c2f0200a7f320a270a6fd11d1e610e610caf0c6fdd2a66d2a992a0c7f19dd0c5f1d2a2ad660c4f32eb0a0a5f7d0200a4f900c1f0bff1e2b1ba2a0bef3301692a0bdf00c3f100c2fd11d0c0fd32b2b1d110c2e2a1e1d1dd1990e200200a3f320a0a2f8e2a21e2a2ca2c2e2a01e2c2e2a1e2c2a2c2a2a3550e2a477412ad4e2ad32a6e2c73a2a472a72a2a1d300e2a0e3552e2a7474110e2a10e2c14372e2a37739e101ee3a1e32c2c330e2a1e12c1338e731e2a4e7311337ae12c166003e3a000e7332e70e30339a5e30351a3550aef02a0b9f340b8fdd0eea2a2c2c2a35531174742a14b0e12a12a16,0x200aef40e3f220adfbaba20acf0e3f0abf2baba200aafd1e21e2a3e32c2c1e2a1e31a1a103ef03ef2a2a110e2a110e2f03ef03ef330bbf32a3322ceca31e13eca2a30e1d114eca2e2acaca2a2a1eca1e2a112a3a3a1e23eca1e2a11ca2a20e2a0e103ef03ef11e61103ef03ef0e0f0d5f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 507 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1535 [0xb9378201450884d3201457b9e8320801508b9c832014508b93209814508b969920147b96992014508b9992014887b9e89920157b9263d0145718320b7d14508320b7d7145083255d08014508355d071457320f928145086372d20147637820f91408c86320f91408632080f91408372d20145737820f914508cb3208014508cb630146cb6301457cbe83015618320d7d14508c8320f914508320f99814508320d7d714508cb307145739f8320157f832028145086f8378201408096f832014086f8320a81408c86f832014086f852d201476325d20147586f832014086f8320801408f8320a8145086f852d2014508325d20145758e8f83201508e8f832080150805e32015609f832014508f83209814508d8f8207145086f820f91476f820f914508f820f914887e8f820f91576c201456dbd320714508623d3201623d32018861823d32015723d32071573248e0156582a3204572a3208045762a3204662a3204572a3204886e82a320562a3202956182a3204572a320745758320a2d45732080a2d4570b320a2d457321b0a2d45758321a014508321a08014508631a0146631a014571831a0145721a0f91457584b320801408394b320157394b3208015084b2080e7d14508320800ae145084b2080f91450832080fdd145085832eb0801408e1e3208014508e2d2eb080145083ad3208014508c2e320456b92eb08014508,0x593201408659320a81408c8659320140858659320140865932080140859378201450859320a814508b8185932045085932cc014508c8593201450818593265d04508095932014508593209814508c2d5932074508b859320745081859307145089b583208014089b3932080150832080c9e145089b28c0145732080edd145083219e0145758320801b0d40834d320145734d3208014508bb32080b0d450850d32ddd14576ad50d32145750d5832145750d3208145750d320801450850d320ddd1450892e3270d14573209e70d1457583270d14573270d081457b858320b0d4508b832080b0d4508b83270d456b83270d04575860d30145760d30801457b860d30456c932e901450858c9320801408c932028145086c9378201408096c932014086c9320a81408c86c93201408586c932014086c9320801408c93782014508c9320a814508c932cc014508c8c93201450809c932014508c9320981450818c9307145086382d0146993202814508699378201408096993201408699320a81408c86993201408699d4d201476c4d32014758699320140869932080140899320a814508699d4d2014508c4d320145709993201450899320981450899682071450835cd20714508583263d0145083263d0801450818363d01457b939320157b939320801508b93202814508b96378201408b9c863201408684d320147b96320801408,0xb865932047659378201408096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 507) (nx := stop_x_6) (dH stop_P 105 2243 [0x78fdbd014706bf010e3a0d8e40e02255221125e3a1e030b37cda02133aa20202432b5e01e3abe407ee023e025e017c077f0b02d2013b12b076faa107444a6c075f7701e7000e75e4087f7470e406af44d70e04086f069fd0e700770e02e41e0085f7070e4221e423e4084f2420e4223e41e06e821e920020e82dd0d04d0e0a020e81e64d00d20020e8200224dd4016a001010e3a304ee41e16e4be102e10300ae307e4de06e302ee490e3a44100128820e4902202001100128821e40e90e424a5e3a3e45e00e3a25e0202ee42204ee01e907af3301e3993e04077f941e02882003e90e34e0079f33094d41e08e300317ee3a433003dddd005e3a31e0d00d1e04432e05e3441e09077fd93e02882ae09e401ee00bee37e415ee209e25e02e43e01bee3a5e492e3a1e94e4902202882d00d7e40e90e42dbe3a1e1a1e92e0b0991e01a552000b0b953e01e1a91e1a0e9d092e01e1a004eaa51e0790e00eca02001e24023e00e2ca5522e453e0caca0220e0220e00e2ca5526e451e072003006df0419599d01330247106cf940702e3a2e409ee3a1e4006af9e41e3adddd0e402e4d42e03e3ad00d41e07e3a0069f1e4994e0d0e3a1e450e3a66449944005500662e81e471e422dd3e7440e64000c0c01e20224e00e2094a4a020e0220c0c0e20021005bf002001005bf00200fc4a00dada4dada01126246a5e303ee418ee206aec,0x10a5f4020208af011210eda1e76adce7200ea1eda25520110500502200208cf2013b4040e7240101042060105992410074046a6a774450e760e722442255260e7222a021e0220e2a221e00e23e2a0e00e200da0200a4f6a06a1b1b0a1f609ff2a2a00a4f0a0f3a3a440a3f1e4003355317717e43a3a661e00e2a0d646a64098f001e3a600e40e00a2f7e40e02255212215e024da2009df20106a0e73e4000e70e4087f744d0086f0d7704e4000e7440085f74e42201e20e4084f2422773e42666e744771e4101001100206a6a02a016a6a44d3a3a445004e6440020502009ef09cf1b1e73003355314411e6a2e7089f2e70dada77666a6a1e709bf9bd09af1bda4d09efda40099f1bd4dada1e7667e752002255210014e7088f7720244d24099fda4d50013e7644dace74da44da1e7d66d04ee701e71eda3e766a6d0e70e41e2660e7001e7aeda0dee2de77e210400120d205020097f1b16a6a44020776d222e7266552250e752208ff022000e22e02200074f202202a0073f0e00e2ba1e20a02002008ef2013b12b07ffaa7070071ac07ef4b9b072f7110096f1ea17c07df0b6071fd907d0d0713c07cfdbd6070f092f12b07bfaa1b06ffd1090fd008ef0707705e7672e42e70e406ef44741e010e3a443003355371171e40e00e3a0e40ead3e017c07af0b606df996a4d0d0712b079faa10701b06cf08df4108bf402d0213c,0x223a3a2550b4f428823a55d4001ba190201320203ba13302002200220021e07e70e22e010201e1a2e91a102e920024e1a8e0b52020ba1690b2f10b1f6910eda1e1a0b2f0e1a2eaa1a6a1a1a6a1e1a01d1e1c1eda8e1a0eaa50220dda1c1a01031a021929a110b0f1a25dada1e1a660eda1e1c2aeaa52e1a6a0e1a60e1a6a1a1a6e61a1a0e61a620a0a22551e658860e262e1a5e61a620a0a22551e65886220e600667eda1e1a660eda1e1c2aeaa52e1a6a06060e1a6a6620a6a6a1a011a320a63e1a616a6a1a1a2e92e0b9920a0a23e1a0b0b953eda1e1a5e92290e0a90e294e1a4eaa50e1a8291e1a2e92e0b9920a0a23e1a0b0b953eda1e1a992290e0a90e29554e91e1a8eaa50e1a892990aff98820929a0aef821a01e21e91e2de507ee259e21e91e29e53e21e50e22e1a0b1f0aff1e0bda1a0b1f24423e1a82281e0bdada1e1a0b1f0e1a0aef1a1ad0eda1e1c0e2d7e1a0e6a285eaa1e2d1a1ad01ee2de59e255e21e500adf7070e0200acf207070079b0abf707060aaf0adf07077003707060a9f1b0a8f300acf07708b8bd0770530d10708b8b55077070502707010722007700207722010703e52e41e500ee41e5ce41e5dddd0e402e400200a6f2013b40404701471ea947093f4da47095f10a7fda40a6f477440e71e477661e72e474477007714e7340ea013ea355301144e70dada77ead6a6a1e7904da4d4700414,0x2e3a0e30e50e31e5d5301e3440e35473a33a30b6f4733a3a3433a66334350b5f33a3a3d33a3a353435d133a3552502828250282823a3a82458282202528820e3a20228822028828]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1520 [0x145086820981457682098714508a9d6820145768207ed1457c2d682014576820ec14576820ec7145084968207145086820807145086827907145081868071457b4d68207145086820714546d08f6d68207157682071c0d575c68207457682077b457096832014508683209814508186830714508d868201457d86820714508682068d1457b4d320714508f6d32071575c320745718ac30714508ac682071450885e3207145086e4d320147e8e4d320157e4d3207145083288e014576320c7d147e8320c7d157e3e3201457633dd014632014de5673e320145710dd82071450832038d145732038d7145086320106d63201bfd5618320106d573207106d573251d01aa4763251d0147e83251d01573251d0129573251d071450832048d14573251d048d145086320a5d147e8320a5d157320a5d129570bd320145733e32014573203be1457337d07145774d3204815732b7e01457328c04815744d328c01573206b1457328c06b1450874d63201476328c014774de8320157e8328c0157187bd30145732a7e0145743e320145771e3201457320c3d1457320c3d714508328c071450868207145d0d0818db30714508d8db2071450874e3207145086a4d320147a4d32012957a4d32071450832f7e014576320f7d147320f7d12957f3e3201457635dd0146632dd01465932e9014508585932080140859320281450859324a0457,0xc2d32098145083207bed145082cd20714573cd207145709320ec14508320ec98145080ad3207145083202ed7145083858320715083231d07145083e907145749320719140849383207150849320748150849093201473207a0d1450832071c1d573207fc1450838320715a9083209814a979a30714576932080714083208071914083832080715083208074815083932071573932080715083208071da508bb3207145082ad3208014508320cdd7145083295d071450830dd0714578ad32071450802d320714508b83209814508320a7d71450834a0714573a2071457d920714570932790145083279098145089ad320714508327dd0714508183071914508381830715718307481571830987145081830ec714508d8204815658d8201457d82080145769d820714508d8207191450838d8207157d82074815709d820145720dd820714508d820981457d82098714508d820ec71450849d820714508d82080714508d8279071450818d8071457d805d20714508d820714500e0809d832014508d8320981450818d830714508305d2071450866d320981450866dd82014573207ced145083207eed145083209868d14508586820145768208014570b682014576821b0145769682071450868207191450838682071576820748157096820145720d68207]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 507) (nx := stop_x_6) (dH stop_P 184 2324 [0x26e00e3a2d044e00fee3a3e4941001200228820e493e3a1001200228823e40e90e424a2e403e3032e033005e400331e03a3a1e4be3a2e401e3eaea71717e325524e45330020201e30e421e03a3a337e025520e4004e3a4e4956a0e41e3a1001200225525e40e90e3a2d1e405946a0e3a400335531e40c1f65e40e07171ea63e32552004e452020e0330e4200e35e02552000e400ae3ad94e61001200225523e63e41e3a1e4993a3a1001200225520e493e3a1001200225524e64265e41e3a00883e490e4094e3ad0e42e03e71e21e35e29e7100120022559e6720207e34e21e046f26e756e205e31e2000bcf992a0bdf97e20022ba77100122d1e6c2255250500bbf3b2e70e91e72020d020d6c50baf97205e7ea60e30036e7501101441773313d1e03cf37e75dd3e71010eaea41411e00e731e202e36e750e209e38e75ae20e047f22006e76771e022442263e7100120020bee710012290e0924e793e72e67100120022552e60064e7100122d1e6c2ce70973b3b0e720200b8f04a49970b8f4a4a4720600d70e6a66406a407412e400335539e43a104e1001e3a001e47e025528e46a1e41e3a10012002ae3a4941e6a5e41400335538e40e01e1003a3a5e02552000e400ae3a3e61001200225523e63e40e12e41e3a0aee4005ee140e02e12e00e730fee0ce17e00b6f82820020250b5f288282550b7f30e5221e50b4f24e3a,0xecf1e3a1e40dff40dff2e4773a3a7e44a4a000ebf1e3a1e4a3e3a4a3a4a4e3ad4a3a0e7d4a3e60e4a0d9f0d6f0d3fec4a4a006d882e66ad6606aec4a4adddd66d4ad0e0d4ad880e0f66406eec00defec0dcf0dbf0daf0d8f0d5f0d2f700b8f00e4a400deffc4a444a4e64e4d00646d882e60a4644a44ad004a66d884a69e44a4a7e40e3a2e64e3ad004a4a0063a2e60e73a3ad00d4a004a0e6be3a40ddf7e3a063a770ddf26005df6aec0e4a405df6a772d4a6d4a4a6d0e4a0d7f0d4f0d1f60ccf2e40d0c9f06076000b8f0d0d0f6a4a00d1e3a1e44a44a2e424a0e3a7e43a3ad00d1e41e3a3e40d7f4d4e40cff3a46c6c4d00d7e40d4f4d2e420c5fae3ad00d1e4ae3a40d1f4d1e4d44d43a3a41e70e417c0c8f0b07706ad0707013b12b0c7faa20700ccf4a8a0c6f50e71e40ccf0e40c9f6a6a42440a0a440e245e71e42d0074002e76e474d4a6c0c5f1e700d1e41e7442e72e4d7401d001024100128821e44a44a0e424a5e3a5e4d00d7e40c6f4d0e42dbe3a22070770241e714e06e73e03e10e02214e06e703e203e207200e75e08e70970774e011e08e70053e010043e01e2004e70059e200773e66e02255252255e00e12e01e70bee005ee1be026e01dee3a3e61001200225524e40022004a6c0c4f66470c0f441e3a1001200225526e41e3b0e3a20c4f1e40995d47440e12e40e3a344000c3f0aee409e1001e4ae0,0x2f110fdbdbda0d461e16dd1d60e17e6d4a00e61a3e600601e604e65ea6a01e64b4b8b1a104b8b04d0e4ad4bda1a1001203df4a27e2a24a2020f6f4a0d4e4ad2a4a1310bfda0f5f4ba104aac1c01a221a44a1a5526dac100510024a3440204a9a2554422ca4a8a8a4a6624e65201e6444a8a66012001044a2caca22ca4455229a61121a1b1b10af109f108f0e4a4355121a556d2255268e50b4f5663a3a600d200228826e64e4772e4077633d20a0a228828e64e72440e7db8229a13b50533121a51054a44b21a47dd0e50fbf0dff3e50e8a54e4a2e54a8a0def150ddf7e23eda5e203ee79e28e8b4a6a4e66a624422773e640e6a0e4a0e8bda66a6a0e60eda1e1c227726a6a4efc44e6a101f0d666a6a100f28b627d0103fdada0fff5e70fbf70fbf770e4771e6c20e74a4ada4a0fef0e720e4a23e74a74a0e74a4a3a3a7d4a3e6fc624422772e60d0e60fc4a4adddd6622d0a0a4d227726646a6efc40faf0f9f420c4f20e4a6c6aec273a3a6605ef0fc0e4a6c05ef078d4a0e60ccf2e76ad6a6640cdf6c4a6460c4f6add704224024242413b00420ccf6a6a1410020cdf4a4a06aec771e40f7f6a6a1e422e70e40caf74102001d066004120cbf240097ffc1a1a03e63e061e01a883e643e01e1a6000e6d0d2e01e1a004eec4ae04a00e63e46e06ca8863e44e04a64e066ca884a9e46e00eef2d66000edf61a60e0f4d20f1f0,0x29a611a10af11af119f4a413505120e2f3a3a600d200228826e64e4772e4077633d20a0a20e726e64e724471a3a229a2513b50533120e1f51054a41a20e0f47018b001055118f31566221ad4a6614e65107e64b6a0aa117f0bada0116faaaa104bda0aad1660e31e62e166111f13bd1a221a524720d4a10060116200221a62be62620206044a0113f2562201005011]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1502 [0xc01574932cc0147381832cc0150804d1832019140804d1832048150804d32cc0147183209be14508183ba014571832010de57183200fd1450838183201536d0869c832014738c8320157c832014a97b8c832014508c818320191408c818320481508c83201436d7183275d01571832ecd0145081830281457183237e014508183028d145718d3e32014508dad182014571826dd01457c83265d014508183090d14571815e32014508c807d32014508aad07d20145718366e2014508c8317d2014508cad17d201457183238e0157183228e04573207a1d145083201be14573205be1457345d071457f0d32071450832081d145732081d71450832058d145732fa071450811e320714508b2d320714508ab2071457ab207191450820711c4572071911c45082c320748150832074815f8d085b207481572074810a572c3207145085b207145720710a45738093201573809320715083209c7145081cd20714574cd207145720d320719140820d383207150820d320748150820d0932014732077be14508320711de5732071fd1450838320715f3d08a4e2071457f5e2071457693209814738320981576932098714083209871914083832098715083209874815083209814f3d740d320715740d32098715083209871e3d50889d3207145083207aed145083205ed714508a5e207145716e2071457e9d32071450899d320714508,0x69e83208017e8320801a97e834a0156e83a20156e8d92015658327d20157327d208015732fa012957320dc1295736a012956b2d320129573201d3d2957ab2012956f0e2092d1562092d12ce565832092d157495832012973ba0129563201cfd5669320801297320801912973208092d15732080129a975832080129764d32015664d320801573a20129565821d32080140821dd92045637cd2014573200ed14573239e01457320801caaa40858320801ca408393201ca5739320801ca508320801cada50822d320145722d3208014508bb320ca457bb32080ca45083259e0145732e320145702d320ca45701d5832145701d3208145701d320801450801d320b9e145083283d01aa4508583283d14573283d081457b832080ca4508b83283d0457b83269e0457d920ca456b8d920ca45718320a1d1450823e320145793e3201457f0d18320145081836a01457a6d320145783e3201457ab18201457ab18201914508182011c45718201911c45081835a01562c18320481508183204815f8d085b18204815718204810a572c18320145085b18201457182010a45738581832015084918320191408491832048150818320a0d14508183201c1d5718320fc14508381832015a908183208019140818320804815083918320157bb183201450802d183201450818320a7d14508183a20145718d92014573832c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 507) (nx := stop_x_6) (dH stop_P 283 2863 [0x6eaa09920204a499105f0f4f0b4a1006016200225529e6262020604a4ea208b1a274921aaa3a3a1001200228823e4107f4107f2e42d2e400121a1a27201e7100120021e72d7d7e7106f7106f0e74312d21a1a2ca212bf21a313110012ca2044100128820e4a23e3a4a3a4a3a3a0e724a2e3a077d4a3a3a74a13311e72d74a288224a4acaca2e4a3e74a74a0e70220531313a3a1001200228823e44a44a2e424a2e406c4a3e7100124a4a0a0a4a4a21e72d74a28824a4a3e74a74a774117f10b0b112210e512db10b10010e20e13e7c0127f1103f0f1f128f0edb118f47d3166566220f0f3a3a10011e41e3a6e62e4772e407716a6120a0a20e726e64e72447666a01127fdada014adada01d4a660e38e611ff63b1a221a524720d4a10060116200221a62be62620206044a0121f6625622010120f0b110f74da0d4771e3b20020e726e60e7442e723a3a1e3b400338836e60e4772e40aa0e15502eaa03e10b660eaa0e125511112f504eaa020202b2b0e1010d12b0aaaa0101f0eef1e650100f0edf1120f00fff0ecf4d0e4ad00fef0ebf611616dd4ad6d4a11bf9e613312eb4a27e2a24a24a20eaf4a0cefd4e4a10cf2a0e4a30fdf0e9f4d1d4a00fcf0e8faa220e7f44aaa5504a132b2004120e6f4a9a2665544220e5f3a3a1001200228826e62e4772e4077133124420e726e64e71e43120e4f41004a29a8c220e3f44552,0x1550ba471a221a52d2a7e610060116200221a621e6022042a013ff662560b0bbabad4d5138f66012ad5137f1350511e2a991001292a0e94a9022baba3e2a01a242a95502a29a92445502a41350513a3a4e62e460013df200228821e60220776e61e7663313cf20a6228821e68228ba0e125525003e0b0202111e7c00b0bba10e34e61113ef9966ba10d66aa145f12a0aa144f1ba2a0e33e60e9139f996baba471a221a522a2a9dbad669b69b9b9960060030e900550e6ad2a7e610060116200221a621e6022042a013af6625621babad4d1eaa115591aa102e166aaaa99aa1babaaaaa11255baba1aa10220eba11aaaa1010dbaba061e16dba13e6d60e1616129a61dd4b664b4b138f00e2ad4b137f0611616dba2a3e6d3e96baba6e2a1331292a26e2a22942a9229502a2a9dbad69dba661b0e91660e12e92a529a922450e98a2a68a6640e911266204e2a41350513a3a6e600135f200228821e61e420201e76e6776633134f20a0a27e70e61dd29a1a5562e5266e51020012a06a5e7220e40e7133f47660041240771e4884e4770e4d70e3a1e490e4100128824e493e3a3e490e3a1e93e428824902204a5012021a62203b4a2b4a100122e4a225527e2a94a4a220207c4a1006016200225527e6262020608a0e4a8a4a00e4a24a4a8a21a1e4a1e8a44a8a9003e2a444a004a04a01021a2205d660aaaa100122d0e0d225525,0x4aba4ba16991210012a24a94a92a2a0c30e22a5e2d03df5e20c0c3114ff9151f03df03df1203dfba14010114ef92150fcaca19aca3eaa1a1a1001200d022d2552055052250220dd01013e1a299aa329a3e21a20e50e21929a11521eca26610011eca4e2500e03af32ca6e2031e2ca8c32ca2210011eca4e205504e203e9a1e29a998c329a3e2ca20e50e21a1a1e60e1a655668660065001e4a1e1a66dd5eaa1a1a8806061a1a0e4aca011a4aca61a1a610ba0220020e1a0062e0b991e1a0b988baba1e1a2e9553e91a506eaa89929a8b8b995e52288221e50e63e53e23e52201ee8b29a621cee782661e73e20e32e2822e7222a2a5012021a21a60e9ba4e2a99100122900922550e94a902207c2a5e61006016200225524e6002202a010255d96601e599556ea993a3a01e9001e500660e23eaa10012290e0922550e9aa902200b2a3e61006016200225524e600220e3a3e4107f41001200228820e4107f4420200121a1a2ae7106f7100120028e7106f43121a1a21e514bfba148fba1e59e8a4474742e7472e4146fba141fba3e54e8a0e477414cfca3313110012ca442e3a44a4100128822caca2444a4a77202077d2a3a3a70e2a5e74a713311e7288222a2acaca2a2a2774a4a02531313a3a3e44a4100120022882444a4a442020049f2a2e70e2a4e744a4100122a2a0a0a2a2a21e72882444a4a01dbd66145f10105144f,0x5500aaaa0030e100e16613aaaa1e311d31001e63110e32e1000ee35e501ee20fee31e2be40fee203e27e303ee70fee275e3111e0b110b0b112210e513310e0b50e3442243110e3112e314eaa5330e1212d132aaaa24242200221e0dbaba2e0255200aa001eaa51e0223e061e0255200e6220e6001e655e056e022e0159f2e02e58e00e52deadea05ee03e9a0e4b9a225e9a0550e20e4b50220506055660060d9a622505066169a9a1e26621e65202ae026e0277200ee405ee0ce35e204ee3a407ee27e33e26e38e20eca220bee70e04e2a110e32a2557e2a5022033110032e610e015bf60156f69e9a2e030d9e9a39bbe9a3ba0e9b0fee022e0157f4e9a63041f2e025e9a2e603ee033155f0550e00eaa1e01066d0e0daa1e9a101e160e1551155110112eaa11001e3002a000e2a4e3caca3d2006eaa5332020e0d1e9a3311d0ba2a0e06000e6ba2a11002e2a19a11e00e6100110019aba2a9a6e0c2e2a1e09a01c0ba2a2a02a01c010019a9a2aba20e2a000e17a2a2a02aba0d11002a119aebeb1002e0c1101c02a1330e0119e026e0277200ee407ee0ba18e31e2de711ee284e20e1225e4b50057e251a1a50e202e31e120067e3111e29e60e20e1a9966100120022552503e0b252520200104a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1441 [0x6b86320801408634a0145763a2014576d920145742d3201457586327901408632790801408320a3d14573bc208014711d3201457320b3d145711d6320145086320b3d1450830d37820147378201aa4769378201473782019147383782015737820481575837820147b837820145083782014a9703d3782014508ead378201450837824dd01450838637820150838320a8157320a84815749d320a815732080da815732093da81450849320a814732080a814732790a814508abd320a814508f4d320a814508386320a815086ebd3201450863201ed145081ad6320145086315d2014508e0e20148862013ce4886e1d32048188732048100d8875b20481886204810a886e1d32014887320100d48875b20148862010a4886384c32018874c320481887327a018fd47327a0e5d14738327a01887327a04818874c327a014796d320188696d327a01887327a01efd8873a2014886d92014886ab20148862011c4886384c3201574c32048157327a01aa47327a01914738327a0157327a04815796d327a0157327a01efd57385832018875832048188758327a01475832bdd014732080e5d14738320801887320804818874c320801477ad3208014739320188639320801887320801da8873863018866304818866378014887630a814887e832fa0157e8320dc157b2de8320157e83201d3d57abe820156e82011c564958e832017,0x11d632014711d63bc2014086320b3d14763bc20b3d1408637cd2014763200ed147635e20146676e2014638637820176378204817b86378201408637827901408603d320147603d3782014086386e20147ead6378201408637824dd01408378bcd201475bd37820147378bc20147b6d378201473809632017096327901408093782014763209c14761cd2014664cd20146386320a8176320a8481749d6320a817632080d16632080da817a1e6320147632093d147632093da81408632790a814086abd320a814086f4d320a8140837820a814738c8632017b8c863201408c86327901408c83bc20147c8320a814763275d016632ecd0147625e320166ebd32014763201ed14763268e01476320f9e1471ad63201476315d20147632e7e014763201ae1476320a1d147632add0147632087d147f0d632014739d6320147632014e8d763014d8d6632fa01476320dc147b2d632014763201d3d47630178d46ab62014662011c4663018956385863201763231d014763e90146493863201749632048176320a0d14763201c1d66320fc1473863201a976320481a97386320801739632016bb63201476302814]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 507) (nx := stop_x_6) (dH stop_P 354 3722 [0x5e391e30e94e33e0c90eda01e30e00c0c1e9a3390e030e90e30e9a30e05e2b41e009ee30de407ee00aee317ee709ee30de405ee03e30080aee31e72e305ee70e0166f3e0b0166f2e02552000e0b51e0300b0b4e00e4a332e2a4a0e34a9e3200511502203e30331e00e30e033e03e2a111e08e3639a30e1a31e1a003eaa11330033ba2e30ba2e02552004eaa51e00e32e0dba00aaaa1e3002a2e32a2a9e3caca3d2003eaa15153320203391e30e95e32001e0c14a1920201e30033ba1e9a3390e030e92e00e30e9a3006e2b40e00eba11016af1e3000e0b51e0100b0b2e00e2a10e2a0e313557e2a50770ba2a30e9001e6111e31e00e6d1991e6110e311e00e63311006639a30e1a31e1a005eaa330033166f00165f1e30e01eaa53e012e0dd00aaaa3311004a3312e30e1d0e10113eaa1e1070d4a30e9003e61e32e011d0e1001e60e3661e0119e3111e31e2a9ceda08e31001e0c5e393310e310111e0c10eda00e310e00c0c1e9a0190013110e9a10e03e2b49e01e59e04e5164f1163f11e013ee31e51e11e00e502e107070500ee10d19950051003355311707991e10e91d15005100ea1e13553eaea117070610e90e1002210011e2002eaa57e24d2202e30161e200e6224e657e2001122130e9a250053e20e4b50e204e31e13e3111e22e650e24465e266e11e2be4be2015ee21e109ee701ee270e310332e61e166161f13,0x1663e4b550e1d113311004b4b1baba11e4b55ba00ba522ba0e5ba21150052020eba10eba4b4b0eba04b0e1ba112a2a13e4b0e102a2a525523e15335112020ba192e6110e691192e613ef90e61aadd61d616dba2a5e62e1009ba4b92615dd4907709911164f50053511db50179f1edb25521179f1178f115edb202011dd5e3c0edb1504a1e125522ca4a4a121e4a19e2a4a11202440604466ca69a6618e60a6604a3c0e16613361e129c62d1061661ae6262176f3db9a2663c15d4a66336335e62e166d1660e133166177f1e1111f61616e608df59a2d0b70a262440d6625000e1163fba11d001001eaea2171100109507121ea66aea61000e1001910013003beaea010109ee30de409ee02e70aee31e72e307ee73e30e2a330e2a4e35504e2a507701e30d32a3e32a4e32a2a0e34e2a707033173fdada07ee3ce3a46e32e3a1e43e7ce376e31e74e3d0e303ee72e3990e31139a4e3009505502e2a507703e30d365063e35050664e33e6539a707009ee30de405ee02e305e706ee30e9a331e72e302ee740e016df3300e0b016df1e3000e0b51e0300b0b4e00e2a0e32e2a0e32a3557e2a507703e30331e00e30e033e03e2a111e08e3639a30e1a31e1a007eaa33003316df2e3016df1e30e03eaa51e00e32e0dd00aaaa1e3002a2e32a2a5e3d3d1e35eaa5337070d2a30e9003e61e31e00e69e3111e31e2a9ceda09e3001e0c,0x51e13e7c0e3663e3504e0b3307090e153311d5e169691e19692e61e10b6f0b0b0adf9669699607ee133117f179f0e304b4b0019df300e500100e4b2e0db6e3d34b1e31e4a3e32e130e4b4477313d5e30e1a3515339a31a32e1a51a1a3430737331a31a1a1e3d0e13300331a631300d0041f0331a1a2e60e01e1a06a660606a04e13180f2e102e100e343301331e6351339a31a1a3307331a31a1a517ff13ff3e311db0052e04bbaba00d1e040e30dbdb1e3d31e13301e2a33533d2a2a73340e312a10e355300e15195f1aa1107030e1178f1e150e101e1410d13e2b3eb2a30e0c2e2a3ebda3da2ada08ff0c0cda2a5e133e1d5e131e0c6e130eaa31eaa3aa11e3433111e35a5500eaa507702e1d4e1d11daaaad1e118dfaaaa188f1b3b1b1b1e10b5faaaa0acfdddd0a6f0a4f09ef08ef07ee139ad651a1b18cf18af189f3e33e5633dd2e367333a30e51e266ce3600d1e0be44e32182f6613df3e07e3633d1e3be74e32181f6613cf331e73e364eea0e305eaea20022552155120020221a1a9539a355053d177f51187f4e305eaea1e9a6e3d1515ea339a0202202030e11e33eaa1e3660e135a5a3a12eaa329a1e30e20e094e20eaa50e205e365e266228e650e203eaea10013053b1551100135151ea6ba4e2a1009111e011d4e2a11490e1ba1d8e2a090e100ba11001ba004b4b1eea9559111e00e1996d60eea561e4b0e19,0xd614b1acf1d39a353553188f3eaa1e166aaaa1155ea1aa10b13a1d1661166d166d6e6092f11d6161613eb2a3d5e139e0c133ebda3da2a2a091f0e130c0cda2a8e1333e10eaa33433111e3aa5534eaa33aa30701e150e30e3a304ee41e15e430c3f4ce1001e4030033e3a00300335539e43a3aeaea0071713a3a300335531e40c1f60e450e62e4062e47171ea60070e177300302ee702e10711771300335531101ee73e1715e76677ea66a6a30036e70061e7014413e713d1e03cf37e70bbf7d2e71010eaea990141413003355301ee43a4e100e14130033553ae40e03e1003310e355e39a31a31a6339a31a1a330701e13545186f11e02b1e2a112e2a335534e2a770705e1007c130033550e34e677074462e160e11e01330332e030185f12e053e30d6600edc1e04455001e13e0335502e2a2e00e1001e100500301330e06600515e04e1061be00e14e00e11e9a301ee003ee11e0aaaa3313d440d33553001eaa5ddaa77070eaea5151000b2a30033550e34e6770705650e61184f6ea66003e4b0e30033550e30e4b507700e1534061131a1a15052e32e67707062e156131e137e50e131e1a1e50e1373a73a2e73a73a07ee1440e1330033773be49e10003ee40ce730e1309ee70e137ae131e1d32c0e19e51119ef3198f0e1d2c2cd1e5113a370e173a73a2e73a73a0e57a110e32ae1ba0e10e35530051119ff0b150770e15,0xedb134061e13552e37e6707062e1560e133440e13300337730eee409e101e11e74e1311ee79e133772e14b4b1cef31cdf1e4b3110e4b770704b4b1c3f11b6f14b164f1b6fdb18eac4b0e1d10e4b35533e10e4b51174744b2e12a14b12a19bdaadd613535531ead31e4b31e4b34b3e3155355331a1a344030e730eaea0e35ea5dea39bd5ddea610e39a3e3aa355a5a33073eea07d9b0eaeaac4e2a11d4e2a100ea1133144eaea00ac4e2a0ea1e1331ac0011d1e2a1d14b4b3eea0e1eaea6d61eea55ea1133655eaea3a3a3e4b5511333a3a11ea1664b1d0e11c3f0e10b11c1f310e513db119ff0b14010e72e13e7c0db93a7d104bf2e6110e6096f111c0f1e611abfd0e1d5e31e637e0b330701e153d133445e11e3a0eee409e102e10775e111ee79e173e13553113edb70701b6f4b1b6f11aef1db163f11dd5e3c0edb135533d2a2a5e1d5e2a1174742a12a0e12a162c69a5e603cf660eaea0e60eea2a3c0e166d1e1339c630e130e041f31e119bf1041f12e639cda32eda66094f041f041fda64e131b5f2e133e139c63d14613e611d10e6da661b8f1b5f6160e161333e633133441e36635535a5a6344030e70eea1e343301331e6351339a351a33070eaea35ea51b4f1adf0e9a3663c151b4f9a30b1acf03cfda6700d6676dd2a66d166d5e62e166aa0e11aef1aa135534b1195faa10771e12e2b1410d12b0639a18dfaadd,0x3eaaeaea3313d440d33550e31eaa1a4faad5077015510eea39a5d6510b2a30033550e36e6770705650e611c5f6ea6633aa3351ea4b1333e4b30033550e30e4b77070113111]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1445 [0x201b8d5730d32028147320281aa4769320281473202819147383202815732028481570932028147f1d320281573202818b5779d32028145083203ed28145083202814a97e6d320281450814d320281450832028d5d1450843d320281450869320802814083832080281508320802818b508320802814a90858320281473932028157320281da57bb3202814508e2d39320157e2d32028145083267d080145082bd3208014508320e7d2814508320dae14573257e01457b832028145083247e01457324a08014508f2d324a014508583a2014573a208014573a24a01457d9204815658d9201457d920801457d924a014573b393201573bbb3204573b02d3204573bb8d920457b832d3204573231d02b4573932012b57393208012b5083208012bda5083295d02b45732790281450832d32045632d32790457320cae1457f9d32090d14508320bae90d145085832090d145083208090d14508b832090d457e1d63204817632048100d763018956304818965b62048166204810a6e1d63201476320100d47630189465b62014662010a4663295d014702d632014763028d146634a0146b8634a014763a20146b863a201476d920146b86d920147b8f2d63201408642d320147b8642d3201408b863279047f9d63279014086320a3d147632790a3d14083bd6320147b3e632014763200be147639cd2014763c6e2014763205ae147,0x5ad204810a5728dd04810a572010a00d562010a895609d32048163204815fd65ad32048157328dd04815732dcd01457320188d46c6d320145712d32014573273d0145758325a0157583201895732018d14575832018d145083832e9015732e9048157c832e90147385832e901508583278e01450858f2e3201450849325a0157493201895749385832017495832048174932e90147588a32014738320a0d5632ba01aa4732ba0191473832ba015732ba0481575832ba0147c832ba014508e0d320156320116d563201d1d56325a015a9759d3201563201895a97389a3201579a3204815790e9a32015724e9a32015732080a1d1473208087d1473245d080147f0d320801473208014e8d73208014d8d732080dc14732080b5d147326a080147320801d3d4732080178d476938320801738320801917320fb15632080fb157325a080157693208048173201f5d563208018957320801c1d632080fc14738320801a9732080481a978a3201468a320801479a32080147385832080173231d08014732e90801473241d0156327c01566939320801739320801a973241d080157327c08015769320801da7320801daa973277d014573277d08014508393]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 507) (nx := stop_x_6) (dH stop_P 471 4140 [0x3a2e41e12e717715e730e1d134e731e1d15e702ee10e32c1e2a0e32a2a113352e2a335502e2a507701e1506050e2c1505366111e32e652c2c707011d63e13303ee511e8a112e2a1e5133a1711374742e747408ee10e40e1330033773be49e10001ee400e10ce7310e03cf1308ee742e137ae12e310e9a366354e3504e03af339a30704e12e310e39a8c31e8cdada0e11e354e345500e8c507700e138a8a2e10e8a1338c8c310e8a1338c2a31e8a0e1334da32a4da4da2a2a407ee12e5339a630e5339a9a35e533a730b7f0e50e7673a73a7639a9a31e51d1f661b2f5a618bf0e33a773a1e50e35353a3a5e32e51dff3a331def73318bf31dbf32e3a33003377310ee40300337731d0f661b1f001e400e36337e3a5e3734433d630e731ddf31daf32e7339a6315ee739a9a30e731cff661b0f336e7335e75e31e733d7334731dcf31d9f339a3aa18bfdd330e4b1eea3003355315515eaea5a0e3507701e3663e3eaddd1333e53a3a77330e55e3ea3dbdb340ea013ea35531515eaea5a5077070330eea1aff0e9a311e310e39a2a2a39a1e11c8f1332c1354e3d663531a007700e152b4e2a1e13112e2a335532e2a007701e17c130033550e34e677074462e160e11e310e9a3dc31edc354e3d6630edc339adada30700e131c7f130e10e2c1ac4e2a300335532e2a77070113111e3c13061e135536638e613c70701163e161e133,0x202a01f1f02e1001016a06a02aaaa1f0fd014244d20a71eff500102020201daa209e9a0e22e9a26641e03af329a221eba2e2031e26e9a4e245548c329a6e20529a318dfaa611a21aaaaa1eef1edf1ecf0e30e12e34e21e650e1332266220e64e29a011a11a1a518cf35d3118bf329a1e301e6333e064e33e641e03e36000e60e31e01e320018af33013df4d47e03e35e248741dff36332266220e69e2ce35e205ee707ee20e37e61a364e33e671a2263e36330e60e31e9a4e3189f339a38b13cf7d70e6a1a28280e72e33e26e71def373322770e22e6be20eeb30e2ba1e32921eeb95e29a290aa329a223e1a20eaa0e22e98c329a2255332299220e8c0e295e7227720e7221ebf277e5220e32e22e5280e2d0e250e3135e625e6221e30134a91e2926e2a3e2cb4a3e2d22e2a313ba3ba9a01011e31e622662e2625e61e2529a313b5052188f90e321e92962de59e81e5d33d29a9a25e51e80e32e26e52e23e520e12e30e21e9a2e251a51a0e13329a221e90e2031331329a1a1a511a59911a1a29a25ea5513e526651e20e52e22c1330e2a112c2c2a2a1e10e35534e2a447740e15e2c11e34e2a512c2c2a2a7474111e2f2c2cd2a5e1331e5d2c2cd1e573a73a2e73a73ad2c2c11e51d2f11bcf13a7715e5151e2a1e511e2c11373a73a1e5131e3f13a11e1f1711373a73a09ee141337730e130e731e1d13e3a49e11e377312e,0x2a112ebeb0e32a1331cb12a0baba0e0cbaba0c0c12a1f6f10c13321f2f211e39a9a011011f5f01e10e9100d0111e9a00e1d013300d01011f4f7e9a5e29559aa329a8e29a01031a92eaa1f3f0e31e1330e132029935eeb20203ebcbeb2e32d331eeb2b111e2b3e2a1e90011d0e1d16611d2a0e12b1d110e2b11e2b7e2a10e2a12b00aaaa218f216f5500eaa1e9001e1aaaad0b66aaaadaa3baa0e1aa11215f5511eaa6602eaa11138faa1100aaaa121af1eaa125521fcf20ef5050195f1aaaa10ebaaa20202b2b11e2b0dd2b00eaa0e1aa0e11eaa125520e1caca1d0e2a5053112eaa11137faa112020d11213f1e610e611d1aaaa6611f9f60e1d0e11e0c12ebeb22a2a4a34a3110c0c0e1136f0c2209f2207f11d12b2b11f6f0c0e12b2bdd2bd1d1e2b1e19acaca9a1fbf20bf4040194f12b2b1e11eba0a00a0329aaa2193faa12b151f3f329a2aa1aa12b5192fdd61d616dd2ad6d0e2ad1100d3e610e6720a191f208f21aa12b00d0190fd021f0f720a018ff1eff2206f0d018ef0d1aa12bdaa2301f8f1f5f10ddd101fcf50e10d2bd1031fbf0c42e1d330d2a1f4fd1d11d1e610e611d0e1aaaa660e1d61d0e11e0c12ebeb22a2a4a04a3110c0c11e9202011d1e122b2b1e1d0c0e1d12b0e11e2b1e11e2b13caca31d4040112b2b110e2b11e90a00a01329a1a21aa12b12eaad011011e0da900da1103df11d111e02ebeb332,0x1eaa33003e323ff13aaaa3d00d1100133ebeb3310013ebeb2eba197f10169f01eeb3dba2b21dfdbaba2b10ffba1e0301c0ba01cbaba01c02b01c0d1baba0e100ba113ebeb31e011168fba201f12b200f1101c0aaaa22ff00237f0b22ff2552002b2b31e2b421df201f2b4aaaa33ba1eaa50020202e3caca11001eaa3300331e2a13aaaa5eca2e105e14eca3113167f0e15eca3147f043f10ef043f03eeca2a1aa1331332a11d2a10eca11255330e1aaaa133eaa524213d0e13300331a636e1300e130d0331a1a2e60e1210f110e01e1a096600e10606a01e31331e61139a31a31a0e39a31a13ff20ff3311236f0ba00230f0ba20efd2e30eba0d0e3113300e1235f30e1003e2a0e3d00d3300331a63161f30156f0331a1a2e60e01e1a09660606a03d00d331a1a31100620dfdd9606a90ba122af110226f11331a1a3011ba161fef1106a0e90e133111e01fff9d2a2a225f00661a1a1e620af1fdf600e6136331120df1fff0e60e0111fcf330e00e122df11ebadbaba33661e11e31e61139a11faf3dd0e1610e366011002e6111f9f16115e30e21eafae2196f2e31e2baeb10dfba0e2d05ee20e3113312ba2a21331222aba22e2a9e0c2a10cf2a2a1e23212e22a2ba2ba22a0c0c22a330111f8f0033033228f30e9133d1e311d31001e2a003111e300e2a311330eba111e3224f315e3002cb131131eb1f7f13d203df21d1133,0x1131e031e030e2a5e01e300660e30e1a1131e9a0e31e1a145f4b5e1a3324cf00e4b4e3211e4b3e3baba5e00e35e04b2e3002a30e4b8e3111e4b5e3d34b144f4b1e33e1ad2a0e6015bf0630e61e6a0e32e6231fd0e6d6610e9ba6303b3b7e023af01e219cf2e01e214af9c115f9c06ee26e0d01ee022e0239f4e9a6219bf0041f3e0221e9a2e60fee022e0238f6e319af2e0246f6e3149f3c114f3c03ee00e300200b0e0237f246f03c0040433247f04edb0e3148fdb3e09e3199f5e32e2a0feeca7e3ca2a2a33d2a2a0e3200110e32a244f2a2a33535198f32a3e323240230fdb0e01edb110f2e01edb0e3251db53e030e0ddb0dd4e01e2a5e3d1e2a33000e30132a0e322ca2a2a1e351150e02200e63e9a663e04069a9a630e643e04e300e63e366001e301360e321e60e0220332e00e316e39a31a663e10e39a31a1223f00ba11e33e12e03e62b0e2a14411000e2a0e3660e12a10e2a31a1a2a2a11221f12a5e013303300e301220f3e02e3066110d01100e30133001130110e05e62e00e301600110e0111e01e13e2a1e0242f2a2e32e92e03e6241f11e36611330e01115af9204f1203faaaa22bf227f553e36ea6eaaaaa204f0baa0159f0aa3390eaa21ef202faa1e06a6a66131a1a13e3112e33e6331a133660e10e51155133aaaa32eaa3a13300aaaa1e030e0240f23cf0aaaa300dd0aaaa2e31a30e1a0e313551100,0x2a3e21eca13312a2a0e21e71e21eca2be70eca33d102eeca22a2a3e21331227eca2a221e2f13173f31d9eca2e2a11331103ee73e21331d0eca2a2a4e721e1f11e7311201ee75e20eca22be702ee20ae301e70e3be23e15e203ee7330bee23e71e22a2a7210015e22e7502a1e2caca3e20eca10010e21e70e21eca28e752e22a222a2a3e2caca2aca0e2a100122e2a225525e2a1e922a20202a0100eeca5e1caca6310eca2e1d110eca2e604eeca2a2acaca2a2e60eca660eca610060116206022625523e602202acaca2a5e61eca1001260e0622550e65225022099ca2a991001290e092290e5ce2a9209029200251f022ff1e0b3314bf0b00aa22ff2552000e7c41e0b254f0b252f502200e32a1e12a2a11e311e2a12553e2a44221ce322ef0e61e0b329a221e90e2061a22ef1a15199250f22df1253f1e0b12552500519ff11e0b118f11202011e7c00b0bd7c7c0b2a2a0e13302a125520e125305114e2a1e12020d0e194e61e1610611f9f6110122df511d3004121991990101330251f00ac00e4b0e3baba1e024ef2055300aa00eac00e4b2e02a2a2e32a3319ef34b3e30e2acaca1e3213553324df4b344220e300117f250f300d1e010024cf236f24ff000e2a0e34e2a132a2a235f13d2a0e34e61e166231f996624af69d16690e11e6300331a1a3e610198e01e219df2e01e2ba4b116fba5e20cee0d9e30330e00e30e,0xeca3e20e2a0e2caca2a2a5e7133122a2e282a2a1e23e72eca2e2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 340 [0x3202be145763e3201457c1e32014573b6e201457329dd01457320a9e14573257d014573217e0145734e320145762e32014573279e0145754d32fa015732fa0126d57320ea145732fa0ea1450853e3201457a6d326a014508b1e3201457326a058d145083a6e2014573227e0145714e320145722e32014573229e014573832fa015738320dc15732fa048157320dc48157204811c5632dcd04815730e320481632048188d6c6d3204815719d3201895732016ce895712d320189573273d01895712d320481573273d0481575b201895609d204810a6204815fd0a62c2010a56]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 507) (nx := stop_x_6) (dH stop_P 601 1078 [0x203b3bdb2a0eea6e611600612260e0622552e6006650220aaaa69eaea3b15df9204b4b5eea12e912002290e51e950052020e1a10012002255224e4b991e8b5e1a3e61a1a661a6106011620060226255252255e1a5e6160e06120022550e652253e1a991e1a12290e092294e1a3eaa25250e1a02920e0221e01e2002eaa54e22e0dba00aaaa5e0242f1e20e0242f22002e0b54e22e00b0b7e34e2caca2d2004eaa52e205e32a5e200e2a226e2a58e209ee39e207ee7ca2aca0e2a100125522ae2acaca5e2a22a20282a0de30eca3e2a5e36e1a0be30d32e03e12eca3e13eca4e1d110eca310eca3e2a4eca31e1258f8eca2a2acaca2e2acaca2acaca3e2a257f0eca2a1302a0112a25521e2a25e2a022032a3302e2a1a2f32a1e31eca3311e31e2a31137a7a2a3442231332a111e31255e2a0e12a2a13321e2a0e13eca2422a2acaca2e2a1e6f1a1f2e2aca0e2a1eca1330e2a2553e2a52eca2aca2e2a1330e2ad22a0e51e2a1e5f1a0f2e2aca3e2a5caca23a2a472a22a2acacaae2a256f1eca10012550e2a552e2a52252eca2aca2e2a1001222a0e51e2a558e2a25251eca282a022a2013310e3242272213311e2a27721e3f11e3a31128e3a423212242242e242424424404ee20eca2201ee72de31e71e37e20e19e21e12e20eca2207ee7330e1ce31eca0e3212e31eca0e3214cf063f12bf063f1e31e1324e1331e133caca,0x3b2a2b2a100122e2a225527e2a1e922a20202a07c2a5e61006016200225523e602203c2a5e611600612260e0622550e65005022099ba8e2a12e91290e090e290e51e9590e095209029201e21e00e21e02e2001a7f02095d53e0223e061e04e26600e26e657e0220243f025e04e29669dc021e02214dfdcae02a4e0225524e2a1e0996e02a4e60e9a665e01061e0206255252256e02a7e60e063e061e0225520052252e02a992e02091e022556e2a25251e05e31e2001a6f992a25ff93e20022ba002200221e01e2caca2001a5f0d09425ef41e0aaaa100122d0e0d2255250501a4f3b2eaa1e9202020dd51a3f990b2a5e61006016200225523e60220aaea9915efaaaa]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5)))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 943 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1491 [0x145720e32014632016fd4632016fd45732011ce56583201b0d4508320801b0d450850d32145650d32014573270d14563270d01457b8320b0d45760d30145658c932014508c932080145086c93201476c932014508c932014887e8c9320157c93201295718c932014508c9320714508b4e320145764e32014573209ae14573282d014579932048157589932014508993208014508699320147699320145089932014887e899320157189932014508993207145089b9920145735cd201457336e2014573263d01457b95832014508b93208014508b90b32014508b9321b014508b96320147b9632014508b932014887b9e8320157b932012957b91832014508b9320714508b999201457320b7d14573255d01457320f948157320d7d14573208ae145758320f91450832080f9145086320f91476320f914508320f914887e8320f9157cb320145718320f914508320f971450858f832014508f832080145080bf832014508f8321b0145086f83201476f832014508f832014887e8f8320157f83201295718f832014508f8320714508f820f91457dbd320145723d3201562a320456320a2d456321a01457584b320145084b32080145080b4b320145084b321b0145084b20f914573208e01457321dd01457320fdd145732eb0481575832eb01450832eb0801450832a8e014573298e014573ad32014573258e01457b92eb01457,0xb320714508321b0714508b832071450832790714508183071457d8201456d82071457d832071450866d320714508320768d145086820145668207145768320714508ac320481576ac320147ac32014887e8ac32015718ac32014508ac320714508b5e3201457e4d3201457320c7d1457323dd0145710d3201aa4710d632014710de832015710d3201295710d183201450810d320714508320106d563251d01457320a5d14573237d014573208be14573204815d0d774d3201457328c014577bd3201457632014d0d7e832015d0d718320145d0d083207145d0d0830ddb320147db3201aa476db320147db32014887e8db320157db3201295718db32014508db320714508a4d3201457320f7d1457325dd01457613d32014713d320148871813d3201450813d320714508306e201457c5e320145765e32014573207ae1457322dd01457653d32014753d320148871853d3201450853d320714508585932014508593208014508b859320457659320147659320145085932014887e85932015721d59320457185932014508593207145089b58320145089b32080145089b20145d0d732010ce4573201fbe5632f8e01457320edd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 943) (nx := stop_x_7) (dH stop_P 105 7500 [0x1e1a075f1e0dd2d1e022882000e1b01a1e1b51a1a0070f0e080ad0a81b7e01e1a09006ff0110e08fad0e086a0e020a220a0a224420a2e20a40a0a3e040e21e0a2e2ba6640a3e04e22e450e0a0e81e2fa41e20a1e23e04e21e420a21e4220a40a0a823e0a3e045e294a4a40e2828fa25e41e0a6e86e0a3e8600d1e0a3e85efa2e0a8befa49e8bc1efa2e80a881e06e86e01e88e04e800110005eefa40a2e0512ee07e8900baba4491e81fa005a0efa2fa440a0efa6e80deefa44de80efa3e81efa880ebc1e82e07e8161e01fa261e424a5e8600d1e4a4e80bee035f640dee85e283eda5e20a0a30e0a1de20a0a3a3a0a0a3a3a0a03ee5ce80a0a1e85e0a3e8042fda6a6a006ef15a5a1100331a6a36a66a91e7b000b6a61e6a07b6a6a06ef20a0a22882004493e6a4410e7b580a0a81e044f1cda06ef1e6ad0eda1e1c228820015a5a1100331a6a36a06bf6a057f110a4d0e6a0a1144e1b500aa6a069f6a0a8d5e6a01b04e1211220a0a5e10e0a221a1a26e0a0e20e48426a6a446a6a0eee40dee0a01ee31e0a1e810e25a0e24e0a2e045f22045f045f0e205ee50eee801ee0a6e3a0a66a6ad3e0a1e3a2205ee405ee0a10e45a0e43e0a0e20e484220a7e49e0a6e3a0a96a6a057f3e0a1e3a2210e45a0e47a446e0ad21e48844220a19ee40a0a2e40a0a3e40e0a7e42e0a7e8600d1e0a3e8ae0a08ee400ee80a88cc0a8852e8,0xe29e400a000a1e03e0a2e02001e0a0e20007cf2007e0a4e40e02e3a2e40bee3a2e40093f4e4008df1e408a1e40086f3a4450550e40fa4451e40079f9e41e3adddd001e4d0e4014d442e03e3ad00d3a3a1e07e3a00092f4401044005a044001008a8a0e0085f3a00e500fa05500078f4e400a0a228829096fd92e00e0ad1e0101d0ea4e06e3a6e03e3a0de40ae3a3e0091f0e4ae008cf2e08a2e0084f3a1e0551e0fabe3a002d00d0bee3a2e40090f4e4014403440083f242505544200abe40022e3ace407a4228a0e4201e0a6e3a2e03e0a3e3a00ee49e00a0a2e02e0aae0d006e0a082f3a1e0551e00a00ee3a3e490e3a0e90e40e9408bf448a8a0e4081f3a40e544fa450e4077f1e42e920a0a228820e490e40e0a683efa0a0a52e3ad00d20a0a23e3a3e40e92e3a0ad4e4660e408ef3b3b408af448a8a0e4080f3a40e5441efa4e41e0a6e86e0a3e81e91e0a4e8dd0d04d2e0a1e81e0a41e64de8d0a80a0a2e8076f82e06e80e00e12e01e810e00e12e01e894d410ee04e80e05a0e00a05110e0508e8110011e8d10d041e8d4d4ce81e0288e7a2d024e02d00d2002dd0d04d20d02d4d416ee82e09e8d00dd00d09ee502ee82e07e8d00d1e41e814005a0e47a0e4000a2e45e80a0e450e4ddae41e8d2e403ee8d0e44e81e42e81e1a0e0075f0e7b01e1a667b7e01e1a096606a1e0075f20a0a22882000e7b54e0101fa092e,0x5a6a6a016a6a10016a1a6a30ae66a6a0e6066a6a620a0a22882885a0a0a10e084e648861e6a81e044f1cda1001100331a6a360e6a00660eda1e1c228822e00b2fdada1c0aff6a6a1b0aaf4d40e6a0900a80a8070f6a3e7fafa1e415e7fa644da1e7447efa40aef4efa503eefa44093f3efa44da44da1e7d2efa1fad66d6a6a1efa41eda3e70efa5a01efa11fafa001fa55366a6ad000e6a01efa0adf1efa56efa0092f0efa4420a0a22882dfaea3efa1fa1d660aaf0080a0a2e07e74e6a0efa1e030efa50efa36eda1e7006a6a18eefa00091f3efa401e20a0a30e0a15e22eda1e2443efa40e240acffafa2e0a53efa4ce0a090f1efa09ee28e0a6e70a66a6ad0e0a223a3a2dd3efa4d0afa1e0a0e24efa40a7f09eefa00efa1fa3e0a1e21e3a224480efa5be7fa9fadfa44fb1e7ae61efa4940e600d20a0a2288243e61efa0a88974a600d20a0a22882fa3bfad1e4a1e72e40efa0a88e6fad1efa50e62efa0a80a860efa0e60efa1a1a1e91a1a09ef0099f01a1a0e9061e011005c5c0e0088f30007ff1a006a07b007bf000e900a0a22882004096f9480a0a80e6a001e1a91e1a0e9d091e0228820009df0098f094d41a1a0e91e080a90a8ec01005a5a001100cbcb0e0087f30007ef1a006a0110e085a5a0e081b007af1e00a220a0a1e23e40e00a000e0a2e02001e0a0e20007df2000a1e43e04e23e45e0a1e20e0a220e04,0xa681005a5a3e01e1a3e60e0110e085a5a3e01e1a62e1a66d0d1e022882000c5f00c2f00c1f4d495e0069f4e01e1a01e6a01b00b8f1e00a220a0a1e23e40e0a1e00a0e04e23e40e01e0a2e02001e0a1e200a1e40e0ae0a1e20e0a220e04e29e40a5e00a1e04e201e0a1e40e02e3a2e43e3a04ee400bffde41e3ad66d007e41e3a4405440fa9e401440d442e03e3a600d3a3a1e00e42e00bef4e400a0a22882d660c1f0080a0a81044005a0442e03a3a550fa1e40e0110e08dea5e06e3a6e03e3a0de49e00bdf7e4ce01e3a0e050e0fabe3a002600d1e3a22be41e00a00a00bcfde42e3a2e41e00a0a014403440244054400a03ee401e0a6e3a2e03e0a3e3a00ee4ae0a5e00a0a7e02e0a1e3a0e050e00a00ee3a6e642e600d40a0a228821e680a0a61e40baf991e43a3a554fa4e4fafa0e3a600d1e43e3a6e60e40a62e4862e40b9f3b3b1e43a3a554550e484efa450e40b7f2e41e0a7e81e91e0a1e8dd0d04d2e0a0e81e645e0a2e82e0ad0a0abe81efa2e808ff0a883e08e89e02e81e16e01e80a0e00a1e10e00e12e01e812e040d4d411ee07e8600d1e41e8140e08e45e850e40a05ee4d4410ee85e22e0a30e0a10a4e8aeda5e2880bee73a7e85e0a5e80a0a884e1200220a0a0e17e0a0e20e181e10e6a110e0a227721e081e10e6a0e11e0a1e7211e6a1fafa0abffa0a8ffa0dee0a14ee32e29e80bee7fa0fee8042fda1,0xa3de20e0a84e74e8bda1e90d7fdada042f8b6a66a6a0661001100331a1a6a0066a0cef6a6a0e920a0a228820040d2f9480a0a1e0dada0e8bda3e90eda0e0a922882000d6fdada1c94d48b6a96a6a00a890e6a0a8fcfc16a6a5a5a6a6a1100331a1a34e00a5a5a8110a1b6a0cdf0e6a2e7dada44da07ee70efa40bff8efa41fa0e41e70efa50efa49efadada44da1e7dddd6a6afad4efa1fadfafa2eda3e7d6a6ad0e6a06e7fa0bef2efa111efa5a01efa1007755fa04efa4420a0a2288290d2fd90088d5efa1fa1dfaea0efa1e03e76eda0091e76acefa42e6a4e70efa00bdf8efa6a6afa0e00efa3fa0e01e70efa50efa04efabeda1e2aefa43e21e0a0bcf8efa0a10e0a35e20e0a44efa03ee20a8e20a42e72efa4977fa62efa0e9baba447755fa4450efa0ccf1efa2e920a0a228820efa98861efa4e48852e7d00d20a0a228823efa0e91e70efa0a80a8d862efa0cff3b3bfa4a447755fa1e44efa01ee8b1e0a06ee740a0e05e0a4e83e70a0ace82e22e80a884e1200220a0a0e10a6a6a1e10e0a2277210e6a0e11e0a1e729fadfa6e0a0e20e1812280e11e04116a6a1fafa0dee0a01ee31e0a880e205ee7fa10e200e27e0a5e83e70e20cee89e0a6e70ad6a6ad0e0a223a3a210efa00efa3e0a0e20efa8fa221e457efa1e0a220efa24d01ee72e0a0bbf2e0a00eefa0a1a1a00e61a1a2e601e60600a0a22883e640e00e,0xaadada1c0f1faaaa6a6a1b4eaa40e1a6a0e3036a6a1e1a0e6a0e1a6a1e0a06ee502ee80a0a88d6a6ad1e0a5e586e0a7e8d61e6add5e0a11ee5ae0a9e80a0a881d1e6a165e0a02ee588ae0a7e8d6a6ad1e0a0f4f08ee507ee0a7e8d91e6ad95e0a0f4f80f3f5e8191e6a195e0a80f3f1bee50fee81e29e8d33d1e22e8d8d8e5220f0f9e588be26e8be25e52282e20e81e0a7e8d6a6ad1e0ad04ee803ee51e8330e00eef0e8f3300e306e309660608b1e00eef0e0228820040e2fd44e07017096e30eef1e0d0e31e022882000e7f3300e3f4d40e31e086e30908b0110e00e8b0e08b8b08b0e02e52e41e502ee41e500ee42e7447744051e400dff9e41e5dddd003e41e7442e03e5d00d1e0ae70440770443e00e707054008b4e40e022882d0e2fd0e3f6e03e74e06e56e01e50de48e01e508ee02e700775e41e07e315ee74477442e744775e4ce202ee46e01e0a22e01e0a0e5200ee48e00a0a01ee04e0a2e700770e0ae53e40e0f3e7472e40e7474e4d00d40a0a228820e40e0f4e43e70e455d00d40a0a228823e40e0f4d6e72e477472e41e70e40e70e477474e41e08e86e006ee7410ee04e80077003e70e04ae07e81e9200208ee7407ee8170e00e7221e0226e85e7443e83e09e71e017221e02ae8b20025e80bee7421ee8b1e42e740e07e47e744770e4d8bae486e414ee85e283eda5e202ee73a9e80a0a0e84e0a2e810e,0xa73e54420021e5d10ffd111f004e73e3a09ee32e56a02ee708ee3a70e0773a3a70e0772e3a773a3a0e76e57e3218ee3a0a0a3a3a0a0a2e3a0a0a3a3a0e0a2e503ee20a05ee31e2ce540bee22e805ee29e580e4885e5d5e5410bf3e3a73a73a4470e3a73a73e5d00d200225d5e510bf4e73e3a0e755d00d200225d2e5d6e510bf5d6e74e3a73a73a4471e3a0e70e3a0e73a3a73a73e51a1a0e010af0e0b1e03e8b008b010af0e022882000e0b40e01e8b1e011005c5c0e06a09661e0b0e0110e08293e01e1a10af1e0d20d1e022882004eaa40e03e8b1e00e8b0e08b1005a5a001100cbcb0e06a090106f0110e082d4eaa0e0888e0ace82e0ad2e01e0a0cee741e09e808ee002ee80e00e102e21e02200eee542e07e807ee06e811001200206ee541e81e7aae82e07e81e91e23e8120e08e213ee520ee21e016e25e8600d1e213ee54ce24e81e24e81e54e82e0a01ee5de88e5a02e505e0a7e80e0a116a6a107ee53e812ee0a02ee81e11e6a5e11e6a0e111ee51e80e0a8e807ee0a6e8116a6a11e0a07ee55e0abe815a6a6a016a6a15c06a0110e1a006a6a0104f0fef6a66a6a0f8f6a90f6f2e0b0f2f0b0b6a6a7b0e0b1e1a1e6a036a6a1a1a6a6a104f20a0a2d6a93e6a16a12882000e0b40e1a4eda15a6a6a016a6a1cb06a0112e1a00104f0e6a0fdf6a0fcf6a6a0f7f6a90f5f1a6ad0eda1e1c2d6ad3e6a16a122d1e1a20,0x7452e4121f3e4de1003e71e47705ee32e01e70de40fee06e700770077ae4fb4fbfb4e44a3e474742e747473e410010efb1e422882444a4a4e73e40e744a77100124a4a1e4228824a4e44a44a1e42e74e474742e7440e70e40e7447473e47e020e00e15e02277203ee403ee300335e416ee04e80e7a082e022e01e803ee40fee06e83e700775e406ee00e7a2e07a7a1e01e2772203ee40dee085e00e20e080e00a4e404ee00e7a02ee080e026e01e277220a0a0cee413ee06e72e07a2e00e727e01e0a4e080e02007700770d043e07a441e00e26e40a0a0eee04e3a2e41e3a11ee40e3a44054403cf03cf4403cf03cf9e4be108e1442e06e3a6e01e3a0de40fee00e3a0e050004df04df0004df04dfde3a3e44a42e049f99443a3a5549664e4100140022882444a4a4e40a0a90a0a62e3a1001400228823e44a44a4e40a4a2e46c6c3b3b443a3a5540a4a0e480a60a80e4a664e41e3011ff31a117f33042f31a3030100110010e1a663631a6a6a3311ff2002288200510ffd580a0a80e33e1a6e311ff1e31a3d0e31e1c1e31e1a200116f331c31a111f5d530300a80a8100110010e1a31a3110e30e1a8111a1a31a6a6a6e31e211cf1e3520e054f25113f510cf50aee86e288ae282e2d8e25e82e533443d18ee3a70e4772e3a773a3a0e78e534431e5dddd333e71e3a772e33e5d33d350e30de3a7703a3a00e73a3a0070e3a73,0xe277225e5a7a0ad3e0a01e21e7220e0137f0e5a07135f0e0a01e729712ef7132f977dd776e0a107f04ee0a2e06e70a1e5a1e0a2e71e5a01e71e0a04e724134f00ee79e0a3e40e055774e0a8e7131f0e7132f76e0a0e4770401ce7d1e70d7100119ee75e41e11e7ea1ea1002e71e4ae2d1e0a0d0a100108ee741e0a040115ee2005e474fb3e71e9d1e754e7490e70e90e7d763e7d99100120024e7980a0a1e4744a3e7d763e7d7d100120022882677d7e70e92e70e3b2e70a80a8d84e20e03e2be401ee06e6a6e41e02e26e01e46e0de20e09e203ee40aee09e0a6eda6e42e02e3a2e41e3a12ee41e3a4405440129f440125f4e40122fbe426e1003e41401e740a45444e08e3a6e01e3a0de40dee01e3a0e05006a6a006a6a5e43e0725e12772be42e1ae401e2440544dada44dada03ee42e3a04ee44e08e3a6e01e3a00ee40eee01e3a0e050e0128f0e0124fde41e3a3e412cf4499771e43a3a5549664e41001400228820e412cf4e46a496a462e41e3a1001400228823e412cf4d1e43b3b40ad2e4871e43a3a5546ad0e486a60e48127f664e42eda08e80e1000e10011e8d3eda40d441e894d405ee8111e01e11e0115e81e40e6ad6a443e83e06e80e11e01e11e0115e811000e10014e8d3eda40d441e8d2e6a41e6407ee88e408e8110011e41e80a4400509e44e86a6a446a6a0e4d129ee42e12e41e711ee46e74477447,0x22d2e0d1e01e7297d713ee00e20e080e00a0040e0d07ee1a02ee080e027e00e277220a0a0d2e0d1e01e72d2e041e6711ee06e76e00e722e05ce080e02007700770d005ee740a0a10ee0be20e09e203ee4be00a0a8e01e0a8e014cf6e42e02e3a2e409ee3ade43e3aea1ea1003e40150f1e408a42e3a440544014bf440145fae401e72002110012772be417e3ade42e3a2e40e05e2440544014af440144fae407a1e408a1e44e08e3a6e01e3a00ee4ae00a0aae0d001e0a02e3a0e050e0149f0e0143fde41e3a3e40e92e3a1001400228820e490e487414ef448a8a40e3a5599664e4141f90e48d63e41e3a1001400228823e40e90e43b2e3a0ad2e487414df448a8a40e3a554dd0e48140f60e48148f66450e413ff2e41e07e81e5a20021e8d0e5a047a40d441e8d4d403ee85a5a00d09e83e5a30031e85e5a331e0338e8d0e5a04d40d441e894d4141f944dd440eee82e07e85e5a331e0335e83e5a30034e8d0e5a04d40d441e8d644140f641e6407ee88e409e81e5a1e41e855440e01e47a0e4000a2e45e8d0e4d1e41e5a06e41e82e4d4412ee83e08001ee85e0a4e5a6e21e7220cee704ee81e0abe808ee200813ef1e0a013cf0a10015e20bee71e0abe80a0a6e82e070020a0a00d0a3e5a0a000e27722138f0e5a07136f0e0a01e71e6704ee0a05e5a0a0a1e01e21e7222e7131f6d6773e0a3e070020a0a00d0a3e5a0a0,0xbf550e0f190f18bf66170f167f9662e9696965593e5669691e0a72721e0ad0ad6a6ad0e0a2277202eebc702ee0a6c6c4a6c4a7d7d7d6c7d4ad66ad6a6dd260a4a0a624a261e72d6d6d1e4a677dbebc2e7190fbc6d1ebc77d7d1e6c2e7cccc166f165f094f664e7d6a6ad24427e718bf7d1e7153f712bf6c6c74a1e7188f60e70a166f165f7767094f1e7d3b3b74a442e71e4554e73a3a600d1e41e3a6e60e4d61e48d3b3b1e43a3a7742e740b7f44cc440e73b7d1e4a1e766a6ad24421e73e43e70a7f2e6774bc1e70a4164f641e07e8d00dd00d1e802eecc402ee83e44a44a3ad3ad3ad44d4ad60d06ddd61e4d4ad61e3add6d6d1e4a63a3adaecc41e3a4170fcc6d1ecc44d4d4d44d44d3a4d3a4bcbc166f165f0d0f664e3ad00d1e41e3a3e4167f4d0e415ff412df1e41e3a4dd0e48d640d0f662e4d3b3b4d448a8a0e4d3a4557441e7554e45e283e15e203ee780e0a6e80a0a8e8ce20a0a1a1a0a0a1a1ade75e10cee71e40100e48e715df0e7159f5e7156f3e7be10e0811e73e408850e71e06e76e01e70ce740dee07e70077003e70e041e05e100ee741ae0a3e44e20e0a15cf0e0a158f5e703ee208e2047e74160f49770e4fb442e79664e7100120024e7160f4e70090062e7100120027e7160f7d7743b2e70a80a8d0e44a442e70d0e70a060e70a15bf664e76e03e86e007ee716ee02e70077003e707ee1a7e00e277,0x4a8a8a4a100120a0602262066f624be644a8a0a60a00a182f60d3b3b68a6d776550a2625e450e6d66447748a4a8a4a10012260a0a0622065f4a2644644d3b3b4a66d774a6e8a0e93e8a40a4a0a00a181f4a0747455633d4a4a621e582267be655710cf526787860e3ad3b3b4a4a4465601ee5d664d467d76455d33d2baba2288260e577d3b3bd4a444a666e50e93e542191f7878171f0e3a74748a994a595d5d8a5d4a696d1e4a655d1e9696965590e5160f9912cf4a8a8a4a10]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1495 [0x3201588732048158874c3201457327a01457583201488732080148876301488669e8320157e83201915758e832015749e8320157e832015a97e832080157b8e8320157e832790157327d201566932012957320191295732092d156583201295749320129573201295a973208012957b83201295732790129575821d3201450821d3208014508b821d320457b6d320145704e3201563201caaa450832018ce45732015ce56583201ca4508320801ca45080b3201ca4508321b01ca450801d32014573283d01457b8320ca45730d1832014508183201aa45086918320145081832019145083818320157183204815718320481450858183201450849183201450818320145a9081832080145080b183201450818321b014508b8183201450818327901450832cc014571832cc01450804d18320145081832014536d08c83201457c81832014508183267e01450813e18320145083265d01457183265d014508fad3201457fad18320145081807d32014508aad183201450818317d2014508cad183201450830d32071450832071aa45086932071450832071914508383207157320748157320748145080932014570932071450820d3207145083207145f3d0832098145732098714508a9d3207145083207ed714508c2d3201457c2d320714508320ec1457320ec71450858320714508493207145083207145a90832080714508,0xd9201456b8d92014573b3201aa45083b58320145083b32080145083b0b320145083b321b0145083bb83204573201cbe4573201bbe5632790145732012baa450840e32014632017fd4632017fd4573201ace565832012b45083208012b45080b32012b4508321b012b450838327901573279048157583279014508327908014508327902b4579ad3201457327dd01457b83201457b83279045732090d14573279090d1450838632016632048166320481470b63201476321b0147b8632014763279014763bcd201475bd632014763bc20147b6d63201476378201470963201476320a8147c863201476d4d320147b2e63201476352d20147d2e632014730d632014763201aa47696320147632019147386320157632048157586320147496320147632014a97632080147b8632014508632790145083bc20145763bc201450837820145763782014508320a814576320a8145086d4d320145086352d201450832018fd4887320e5d1488738320188632048188632048148874c32014887327a0148870b32014887321b014887b832014887327901488794e32014887e5e320148873201aa4887320e5d1457320191488738]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 943) (nx := stop_x_7) (dH stop_P 435 8880 [0x60061dbf3b6600361a637b3e61bcf9e6d6747d646a66a660604e1d2e1d4e17a2e10a2e120e183e11bdf3e11adfaaaa1a7f11010fee1b5e110efaaaa0e1f11810a0e10d1f0c0f0a9f095f1e1b4a4adddd1163bd3b612b2b11d0faaaa1cbf66d4ad8a8a4d4ad771c9f0e3b661b1b43b3e1b1a1f1e1b41a1f0e1b196f195f18cf189f185f17af179f168f74744a8a8a4a13318a464226203af62ae644a8a26242178f64d3b3b68a6d7763e41b0f66d467d7648a4a8a4a13312268a8a4628c4a2d3b3b4a66d774a0e468e8a4a1e8a4a4a8a8a424a242177f4a4747401ee31e206ee5701ee21e710e20ae22e52280e2770a2e255633d4a4a620e57227e655710df52673a7176f63ad3b3b4a4a446563e71abf66d467d76414ee32e219ee5707ee23e5d33d2058f058f0e261e5d3b3bd4a444a660e76ae51a0f1e541a0f5572194f73a7175f174f3a7474d4a15a060116100331a633bce619ef66a66184f601b4a4a446d776555a16106041e650e6d6644770e4a3bdddd160e061100331a1a33b63b3b3e9b0e99b9b9ea6a193f6a06a0173f00e4a444ad773b1b1b3b1b3b0e9b44770e3b8a6464d4a4a767dd4a16600406656510060d16100331a63660e3b0e6d1e656e64c4c6674746a66a660604a4adddd1165a5a061100331a1a363b3b61b1b66d4ad8a8a4d4ad771a5f9b9bd3b3b1e1b0e93e1b419df192f6a06a183f172f07474,0xa440e4ad774ad4a4a060d4a4a03e4a544a4ad8a4a44770e4a8a440e4a8a4a7d74a1004a0114a204a4a024a4a22604a4a00624a4a21a1a25e4a6e8a4a4a8a0e4a0e44a8a74740a4a0a00a04a0573b3b551e3b01e1f11dff20021e53b1bbf3e50e9550e3a219cf7878180f8774a444a53bdd3b060d60e3b0d663b0e54477473b1e5774a444a3b3b15a01ebf0111def20022880e261a1ad1a1a6221c9f1c5f1baf6d61a5f6e541a4f51a4f550e3a7dd4dd74219bf787817ff81e51f0f1eff01eaf01e4f1e0f1ddf5e51c8f1c4f1bef1b9f9e51e741a3f551a3f1e50e74740e740a19af774477817ef4474744e8a45ae8a41e53e41e5d4ad4a8a8a514a31e9f34a11dcf5e524aca4aca4a24a4a1c3f4a1b8f1e51e4a01ee571a2f551a2f1e50e73a73a2e7d3ad73a19ff199f773a3a77817df3a3a73a73a0e78a8a4a8a4a78a4547d3b3b4a7744100124a4a0a4a4a0a4a4a24a4a2880e26ca4a4aca4a627e4a8e54a4a54a55773a73a7d4a4d4a740a4a0a80a84a86e1d2e11c2f5e160b61a8fce7b2e65e110ff0b0b0e2f0d2f66096f0e7b68e120e180e14c117b11881e10a0a1e1d4a1e8f3b66110e4a6160b61ccfbe6198f618df6617cf6169f1b4a4a446d7760664c661c6f66d467d71e4a3bdddd3b61e3b300331a1a3663e9b0e90e9b6a197f6a06a017bf00e4a444ad773b1b1b3b1b3e9b44770e3b8a6464d4a4a767dd4a10e,0x5e169698e120e180e150e1010aee7b8e1112f0b0b0e4f9669118170e10e7b6d2a2e9446977de677474225f966116196169696602e6969baba9dbad663e9b99d9600e9300331a1a0e93b906a6a06baba449d7791b99d9b9477411e98a6464d6fb767dd2a01ee6747410e6006219f96600369631e606a604e1d2e1d4e1d3e1daaaa902ee1b95e1111faaaa0e3f90c1f0aaf91e1b0e17a2e10a2e120e180e19b111b1180e17180eba9dbad663e1b9910e9d91eba1210faaaa90e1b920df920af966dba98a8a499d7799b99d1b9477400e98a8afb0eba9960eba77de6fbfb8a747413618a4642262ba624401e64224998afb62e8a4a44a413312268a8a4628c8c2444a4a4222e966d7790e4d8a94771e401ee31e2551e210e20ae213ee504ee27780e20a2e23e566d996fb4465be61e54110f57d64d676636d2064f620e572267781e63a773a01ee32e207ee57de21e710e20ae22e57e25563e570e9331eba22564e593a772e9fb449660e7d594773e3a6e60e4d991e43a3a7745473e46600d1e41e3a1e620cf461e47e7490e760e71e924424e79d460a0a2e97fb442e70e40ccf1e7440e74e67797d744fb1e77e61e766a6d24421e71e60e41e7209f463a3a3e490e3a66441e91e41e3a0e491e4d41e94d448a8a0e4d3a455744774077f1e47748a0e4a8a4a1004a0114a24a4a004a4a221a4a20e4a4e8a990e4a0e40a4a0a00a04,0x774d99060d99090791e577fb44fb99238f232f69696e571a4f0e3a7dd4dd74130227f01121bf20025880e261a1a91a1a62290e51a4f87781e5239fba233fbace5441a3f50e74742e7472e422af228f0ba0220f21efba9e51a3f5441e7440e8a452e8a40e54dbe8a441e5dfbdfb8a8a52a237f2a231f1e50e2afb00ee5771a2f50e73a73a2e7d3ad73a73a73a1e712a3226f32a121af5e5fbfbca2aca2afbfb1e51a2f53a3a1e73a3a8afb8afb78a4547d99fb774fbfb8a8afb69698e544a773a73a7dfb4dfb7410010efb3e8a0efb5880e26cafb9cafb6229444a4a8778d2a98e615a060116100169631e60961e94469773e6447744c66baba9dbad1e93e9b99229f160e061100331a1a0e93b906a6a06baba449d770e95499223f9b94477419144059901e98a6464d6fb767dd2a2e9ae674747b661006021df16100169631e60960baba9dbad0e90e6dba98a8a499d770e93e1b0e9594216f91b774741165a5a061100331a1a0e91140994e1b906a6a998a8afb47e64fb8a100120a0602262ba621e600a0ababa9960eba773e644771e4998afb6442e966d7793e8a940e9594214f98a7747410012260a0a0622caca25e40a0a52994a900a0a05570e64e50e67113f53a3a63621cf2ca621e58252e68778d996fb446562e54d467d7642e56771e9baba449665e5791e5420ff950e3a74799331eba0e2603ee5987786e1d2e1d,0x6a6e31e2de59e28858ce53e258de20e845e2877d2e21e505ee31e11e207ee501ee22e59e25d0e2d0e252580e2770a2e20e51133100ee5773a712e73a73a1e50e1252e7a253e7a71e3440e210012001a3e28001a0086e2433264f8a229a9a24a1a1a254f21a4e8a1e24de2ae1206ee1a6e11e1a0e10fee50dee80e126e8113310e7a207ee503ee8100115c01a0114e1a3263f258f1a696253f1a9661e7b0e36364e1a263f2442d1a988188911a12880e30e7b42e1ad15a1a1a011a1a1cb01a0114e1a263f0e1a257f1a256f1a1a252f1a9251f1a1add2d8a8a4d2d1ad3e1a11a1d2d1e1a0e31e1b0e33e1b43e1a78783310011e8a3e21e8a226ba6ba661e8a0e247e20e30e2dca1e2885e22e8a487733210011e8a3e24220e8a4a94a92ca0e30e2dca1e2881e2d22880e23e8a0e23e8a48eca1a1a4a7e8d61a6dd1e4a0bee507ee81d1e1a1624a0604a2600ee5775e8ba99d7e8d0e9d1eba9250f4e8190909192ba090ba298250f17ee5770dee80e327e8636d2a2a621e8d02ee5707ee80e32e28d5e5771e8d8d8894998afb0e92e8a9490e4109901992290e09221a1a20e8a900a0a00e8a9d772e90e8a44774d99060d990904990e4998afb7d7fbbaba9969694e8a44a44a0e4fb8a7474100ba011ba2009022922600900622921a1a2444a4a00a0a0579955992e5790e3a1099021ff9920024e59877877fb44952e91e5d5944,0x366102e311d6e1d33aaaa30e120e1510e31102ee1b4e13aada3da0c2fda098f114120e11e1b3e127ef8e17a0e18a2e11b2e16e3551e200ee511ee258e32e27e5d520e5d2e2d203ee322e53e32e206ee522ee253e21e5d33d02ee540e3452e8a41e54224242e2426e41e0551e03e52e0271f2e02e53e07e510ee0500d0e0d0e0541e0d56e013ee9a00270f7e9a2d9ad9a9a23e5201ee503a003a2e02e72d9a000a9a720220200e504e320a0a5275f3326ff0e522caca205ee523a23a2e2d2d0e23a23a1e50e0110015c5c00d9a0274f0e026df11e5c60b69a1e7b0112e7b2e65e09a0b0b0042f6600e7b01b26df14e5c19a9a1e0b9a10e02e7b641001e042f008e9a2e0300d9e9a39b3e06e9bba03ee09e9a0e050e01b00541e0d9bce00a4e0dbe9a6e03007b3e026ef4e9a636e4c2e0331e9a2e60bee02ecb11d00d1cbcb00d9a26df10e0d01eba9aaaaa9a7bd1dcbd5ecb19a9a1eaa9a10e01e1b011de1b415e09aaaaa0ba01c071001c1c000e1b005ee9a551e9a4e529e56e9a0e50e23a623a3a1e501ee9a9e5d09a2720a70aee9a2e502ee9a7e52de54223a23a23a23a2e23a3a23a3a720272021e52e3269f661e7b360e30b1a1a100115c3301336696631a306a6a33269f7e30e7b482280e35515596e3269f1e3aa3d0e31e9a1e31eaa0e33e1b31e1b43aa2820e1a15a3301331cb33011e393aa3110e30eaa51121a306a,0xe05006a6a006a6a5e40e011ee32e02a1f0e02e31e04e3006ee8a413ee055000ee501ee300297f36e21e1a0e20dee5de282000a5e200e500fee3002a0f7e31e1a331107ee5080082e03e7d300d37700707005ee502a3f2e029ff029bf2e0296f01e505028ff0be541bee053e01e517ee310e02a2f1e3029ef329af1e30295f5e3115528ef104ee5208020807330703a6e37070700e506e3d00d30e5a0e0294f5a3000e3963303ee7b664e01e1a09660606a01294f3e5a016331e01e38689330e02e7b646002629005a5a00d0e5a00d33d00d3299f4e5a3000e31a1a331299f6e5a7a2d3000a0d01e31e1a330e00bee1b494e01e1a0906a029006a6a006a06a05e31d00d15a5a00d5a1003396313e7b0331a1a2e64e01e1a09660606a05ad5a311e01e35159310e02e7b6410071790e010010e5a00d31d00d1d2e5a100331a1a35ad5ad3d1008a0d01e31e1a310e0105ee1b414e01e1a0906a071006a6a006a06a05e35d00d11e5a100335534e0335506a06a00e510033551d1d106a6a06e300284f101ee50fee202e2051e25d220d2202e55e209ee31e13e2d2d0e205ee59e2d0e2d12ee258e1285f2e160b636e7b2e61e130bda3da66099f7b7bda61e127ff6e17b6e120e1510e3112e7b0e140e126e14e311d6e3be9bceda0ce310ce3200e12e9b3404020205ee31000e11e301283f2e36e4c5e32e606eeda08a0e320407abe,0x60d0d5f6609cf0e4c62e1eaea1d1e15aeaea5a060e138a0ea1e135530e1ea63e1628cf17e4c1eaea170703e1ea1ea19b0eea2e11eea1ea11e070010110011e00e40105e3a0d4f0e45044007001e1008a8a0033550d0d6e41e03a881ea1ea101e11e0202e12e7116a6a10e6a01e71e401e755770032e7d7d6e7111e709bf1e74420020e72ea1ea13e03e10dee32e02aff0e02e31e04e3006ee8a40fee010ee3002aef7e31e1a1e309ee533003a2e03e7d300d3770070705e52b1f002adf1e528ff6e541e02e7071e42e052e8a01e541e06e38a8a52b0f332acf0e533dd328efce577373a2e7d3ad7373a73a1e54e302e58a8a08ee31e8a6e3d3d1e308ee541e0703a073303e7d300d377007071e406e3d00d35a5a0e02abf5a3000e396335ade7b664e01e1a09660606a05a2abf5a331e01e35659330e02e7b646007679005a5a00d0e5a00d33d00d32abf2e5a33000e31a1a335ad5ad3d3008a0d01e31e1a331e5a07ee1b494e01e1a0906a079006a6a006a06a003ee38a8a7e33e8a2e31e64ceda661e4002ee35e8a34400e3707ee32e8a07ee300e304ee8a01eeda03300732e4007ee3553e301ee56e30e50e73a673a3a1e501ee39e5d03377d70cee32e502ee3550e304ee58e32e73a3a73a3a770370e31e51e06e76e01e70ce746e08e71e02e77e07e70077003e70e047e08e3a5e0337730de49e0331e06a6a6e48e00e30,0xb65e12d1f4e15abe1d0e150e15a1141e1d7b1e140e175e152e13d00d3300331a1a3be9b0e01e1a06a06a06a06a033001e31a1a339b1c2f12c5fea11e06a6a110404010d35055a5a00e12e9b5a40407070404c5a5a8a5a401040d5a1055a5a050d33d00d1e1300331a639e4c0331a1a2e670407041e01e1a06a660606a05a9b5a300331a1a32cffea6621df11e06a6a11d5e12e4faaaa2defd2e18a2e1d0e150e15a11be1b0e141d11b4e1116faaaa0e7f0d6f0c5f0b2f09df114170e11e1b3e12dcf6e12c4f5e152e15a3e11e33e5633d553e33e57373a353a3a550e321e52d0f6621cf3382281335a335a3315e33e5d534d037d730110e32dea5e33e5d33d30e51335a335a3315e352e34e577370e3a7070550e321e591a8f2c3f90e3131d3ea2e3822805ee3d31e20fee50be25d0e2d0e22e50dee24e32e51355113311e3ce545e3d3d30e5773717070550e321e525eaea1ea1331e3a2211d11d11d99d11dbabad11d992cff911eba1d4b4b908ee9b1090d91e1090ba112d1e4b290e13e9b4919911baba1115f4b4b0e6f90c4f0b0f91e9b290d2d092e1eaea1d1e1eaea0e19b9b28df19e9b5aeaea0e1300335531145a5a41eaea170703e1ea1ea0e1eaea0e1914c0eea1ea3e1eaea11d3cdbd0e102c5fea2e4c0e10a0d4a067a2d126dbdb862d11dea61d14a4a616db6d0e10bee4c661eaea113c3c1114fdbdb0e5f2d062,0x60a2f0e4c61e1ea1ea1312f9beadea1130df114c28cfeaea1ea11d5e1daaaadbe1b1e1118faaaa0e9f0daf0c7f0b3f0a1f1e1b3e1d6e1d111b3e1d2e18a2e1d0e150e19b112e5f1b1140e173e12e3a2e409ee3a400d9f7e40d1e408a42e3a4405440d440d03ee42e3a1ea1ea1004411e402e75e10cee72e49e171744e170e48e7d0e7d0e7156f3e744e71144103ee71e418e7d0e7d06ee70a0f2e7444e11e7ea1ea16a6a7442e7410e40e12e41e3a13ee43a6e1003e413e41e3a4405440d440d440122f2e407448a8a2e10e8a0331a1a3ae8a40e01e1a06a06a1e408e132d7f2e11e04e10d3505110d110d1102e8a10e407075e10e8a0e1353d051138a8a2e13d0d1133dc2a31e8a0e13040d08e8a410e8a007040704330da0da0da1e403e1031e4055e132d6f2e11e00e1002e53300301ee51e02e70700e5030033e52d5fea1ea21ff12e077011040401e15d5a5a0d5a5a03e540400e70402e58e1352e131e513d1d113ce5d15e511733e7d141d1774373a73a1e52e101ee52d4f2e133582e15e52f2f12eff02eaf02e8f11e504028ff08e57704070402e7070ce52d3f2cbf1f0f12caf2c0f21ef12e01e7002e8a040505ee8a002e57e1351e12eef32e9f0e11e50e130e528ef39e5d13e50e73a370e11e51e17373a73a8e586e1332d2f0e12c9f0e1335817721e1d5e160b62dff6e7b2e61e1117f0b0b0e8f0d7f6609ef0e7,0xe4be136e1d0e150e15e8a10e40e178e18a8a2e12e8a438c2a30e1d0e150e1de8a4115144d18a12e4334da4da4da41144713e404ee1332e142e5339a632e5342fde5773a7311cf0e50e73a673a3a1e539a9a31e532ef66310f3353a773a134343135342f7e5d5d0e5d4d3a77d7d7431d318f3dd132e5339a9a3342f3e5134343135d07ee50e73a732e73a3a73a3a773a3a77431e539a9a31e532df322f315f30ff32af31ddd10e353a773a8a8a2e10e8a433056f2a3ae8a40e1d0e150e1d0e1d0e12e8a12e4334da4da4da2e411447be1327f2e13111e40e1448a8a0e10e8a0e133dc2a3ae8a410e8a4334da4da4da2e48e1326f2e131145e1d0e150e1d0e1d0e12fbf8a1140e1712e42e5119a9a103ee51143431e15dd318f3dd32af33e50e73a712e73a73a3e73a3a77431e12e515325fea1ea30ef13352e3a773a1555e101ee51e12e73a73a1e52e13e5324f2e15153aae1515d0e1d0e12f6f515d41177d75e1dac4bd11acac1d4b4bdde9b111eac11dd1e4bdea0e15e9b1acac111bf4b4b0ecf0ddf0c8f0b4f0a4f1e9b7ea4d7d4ead0e1d1dea1ead1321f11312fea119b28df9b312f4ceaea1ea11d5e160b6d6e7b2e61e111af0b0b0ebf0dcf660a3f0e7b65e1d3e17bbe1d0e150e14c112f0f7b11d41e1d75e1d3cdbd0e18a4d2a46d1d1d6dbdb56dd2a2a616db6d0e105ee4c6613c3c1119fdbdb0eaf7d46764d0dbf6,0x220e4a15a1a1a011a1a1cb01a0112e1a9963360e393966d2dcaca9ad1e32550e3aeaa53e1a28283e3011620a063e26224e628e65e20e30e20a61e2551e2d220e54e61e24e30114a20a4a4a3e291e260e292e30e29a4a2255de2a7e26e322e5330e202e206ee521ee21e504ee322e59e3be20bee5ce2de81e5331e90e366e39932dff339a0b93635cf31a9306a0e90e3225520e1a9951a8f9582283e393e30e90e39a9a391e30e590e31335a5a5e39931150025a5a51122def339aaa995d531b35bf31a92828306a1e329e51e92964e32e2d5d0dee505ee81e501ee30e15e3210e30e10e9a2e3290b1a6f91e16e21a2921a21a6e10e20e1012250e100e1511330e1010e20e17e25e15e21227a2e20a5e21a0e10e31120e9a3e29aa1a5f92252d04ee280e20a6e201ee31e2551e206ee503ee81e510e20ae29e53e80a89e39e20e5342f1e3520e9a21e6522535af11ee21e5de327e51d1e31d221e9a225e5d33d29a9a235af0cee50e25520ff1e577373a1e23e73a3a773a3a73a73a1e53e36e24e50e32e2d228e50e952255ae28e53e74745e5330f323f31df311f528ff54774505ee8a2e51dd15e5dd3e53e7d3ad7173a73a4e52e132ff131cf1528ef53a77158a8a45e540e11e8a0e11e511d1d0e1de544d14e57743a471143e7d144d177447472e407ee151547748a8a0e10e8a1e13303af636e8a1e6410e8a4334da4da662,0xe3282820a0a28d2d33d0e0a22882347f2e1f72a6f37280f1e0a2268f2824ef8222bf71a9f7ce0a0e81e701ee31e28369f2e2346f1e3720e9a1e2824df81e6707ee22e3be21e70e2d0e2884e36e2baba9229a9a0e20edc329a29a9a5e2810010e20e01a1e2005003e1a21edc4e1a1e9363e0b9929a922550e30b0b9582281000e195c5c0916631e0b1e1a00e3baba1e1a1e932e9d29caca9a92d290e590e34eaa528281995a5a990e19cbcb00e1a9331120055a5a4eaa1e1a0330e291e20e03af32ba220e31e2559a9a252ba1e2810010e20a0ababa26621e03af40e200e9a33e292991e30e2d220e50e924e8c1e2810010e20a0a092292e20050a24e8c40e200e321e92962de59e81e50e32e24e50e8d886e5223e53e855361fd55ae1206ee1a6e11a1a100e10fee509ee81e50e126e5113310e7a207ee5de81e501ee32e23e510e20ae20fee509ee81e59e3011a1a2001a3e25001a005225e1a23e4a60e21a1a27e2a1a1a421abe22e53300301ee58e800e508e5a02e52e01e16e511caca111a1a107ee5de81e502ee102ee51e11e1a4e121e1a0e111ee50bee81e50e126e5113310e7a207ee5de81e515a06011615c060110e1a9934e637e65e1a1e4a25a66551550221d260e54e658]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 847 [0x1457f0d320145739d320145732014e8d5732014d8d573206be15632c8e01457320e9e145732019145732fa01457320dc1457326a0145732012de5682e32014573289e01457b2d32014573201d3d457320178d457ab201456ab201914572011c456201911c4573201abe45732d8e01457320d9e14576938320157383201915732048156325a0156693204815732048191572c320481573204815f8d7e1d3204815732048100d573201895632048189575b2048156204810a563204810a572c3201457e1d3201457320100d4573201894575b2014562010a456385832015758320481573231d01457583231d014508583201dbe450832e9014575832e90145085855e3201450858346e2014508493201aa474932019147493832015749320481574958320147320a0d145732080145732ba014573201c1d56320fc14573832015a973204815a979a320145730d32080147320801aa4769320801473208019147383208015732080481573208014a975832014575832080147393201563932080157320801da57bb3201457bb3208014508320801b8d4508320281457320802814508e2d320801450832080e7d14508320cdd14573295d01457320dd014578ad320145702d320145732028d145738b8320157b832048157b85832014508b83208014508320a7d1457f1e3201457324a01457b8324a0145083a201456b83a201457,0x320a1d145732add0145732087d14573245d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 943) (nx := stop_x_7) (dH stop_P 881 5629 [0x2565ba229e8a347abe8a41b0f641e24247a0e8a4e24242244223e401ee30e15e3213e30e5c2e3297c1aff91e06e2020202003ee31131e05110e353001e205e35e20e7a4e320e9a0e236af1e234df1e3120e9a2e2259f2222ef8c1aef8c05ee210e202e258e20a0e250e250e2d8e28a1e7a1e328a8a0e7a0e11e3117a7a3e8a41e21e8c2213317a0e8a4228c2a25e8a34cf11e8a3147a8e8a1e2214f1e8a424247e24422442422e47e3551e200ee5de81e530e202e29e53e80a01ee21e50cee3558e205ee5be25e81e52e3be28e53e8370f84e30e638e630f6f1a1a364e30e54e6582281335a5a5e33e63373f03336ff6a30115002567e361e3933660e31e9a4e32e4f339a3251faaaa21cf5d530f5f1a1a282815a33015e31e1a31b3375f3372f03336ef6ade30e11e27a2e10a0e10e20e101e19e32110151e10e30e10e9a2e3211e30e122dfaa1acfaa1e17e20120e121a21a21a21ade31e15e210e31120e9a2e22e603ee21ae21a2250e2d0e282e20a24e327e5633d29a621e51d1e316221e9a22de534bf2e3f4e5282f2de51abf551e2323a1e211df0e50e2623a223a3a22065e53e34e26e534af30e522552252e66e280e34e23e50e20e5371f0e236df0e21e07e8d00d20021e8349f2e2f02a7f04281f4026af441e822cf41aaf406ee8001ee31e2881e28348f2e320e9a0e21e82e609ee830e20ae21e840e2d0e20a833,0x3e10e0d2e19a9364f90e17a0e19a0e1ca0e101e10290f0e10ecb119a2b260f9a92b1b5f91141380f0e15e09a01c0901c011000a1001c01c003ee32e236bf1e22e6f2e320e9a2e225df2222ffaa1b4faa05ee230e202e20a2e27a3e25a0e250e250e2d5e24e310e3110e393110e39a9a3e12e311339a325cf1aa37ff13101f21a2135a33110e3cb33111e35a31a05131b3d306a6a00e15a1a1a1e13cb01a1130e1a10e1a1e10e1a31a1a0e911d11caca112e33e133aeaa53e1a18711d11d11d3baad11d2baad11d13e1b117a2d12b2b0a0d2b112d1eaa2d382f13bd3b112b2b1377faaaa362f1b1b3b3b1e1b2e5f100ee1b0e1216f2e1b13b3b112b2b111efaaaa0edf2d0d2d0d0def0c9f0b6f0a5f1e1b11d1d1e11e1b1e1cbcb0d331a1a30e1d1b01b5ad11d0e1d0e1daaaa11b1b13b0e12e1b1e9111b1b0e16a06a0137df37af10e010110e011d112e01a88101101014d41e1a90113e006cf4e01e1a05a06a02101b0d01e10e8b2e1300331a1a310e6a06a6a5a112110a0a11227721e0116a11cd6a6a1b17d70e8b6a1e91120110072f6ade35e7abe351e10e300ecb4e3201e31e13e30ecb2e3212e35baba2b1b2fba5eda5e2002200202020201e36e20e7a6e9a4e2363f0e30e202e258e250e20a0e234ef2e320e9a3e2ba03af1b1fba2252d10ee27a7a8a8a2e328a8a0e7a113318a8a0e7a22ba62111e3117a7a3e8a41e,0x331a1a339ff1039bf0331e1a10e0284f10271f0331a1a39aa1bbf921ff1aa394f386f10e01e1a0906a01006a006a06a010e00e11e5a0d5a0d1e5a0d5a2e013b2f7e15a2e1331a1a32e1d9e154e150e1332e1270f1331a1a30e1d11232faa1bafaa0e1393f2e11e1a31e10e8b1a8b1a181e18b1a8b1a1d00d13a4f10e03a9f331a1a35c3a4f1331e1a210e02e8f10296f0131a1a3baaa1b9faa21ef1aaaa392f385f516e8b08b021008b8b008b08b01ecb0117ecb00dd3ecb0dcb2e01d7e1cb4e13a8f331a1a34e120e150e17a2e1d0e10e32e1295f1131a1a30e1d11231faa1b8faa1151391f0e14e1a31e10eda1ada1a118120e1da1ada1a5a0100d5a10e5a00d31d00d2e10033963d5ad5a39ef1039af0331a1a10e0d0e5a66283f1026ef0331a1a2e621df1638bf383f14e01e1a09660106a0606a05e15c5c1e15a5a3e100339637e7b0331a1a2e64e01e1a09660606a08e120e150e10e02e7b0e100e121e1d5e169697e15a2e126df11269f6263f2e60e1382f3e111ff10af104f0eef96691e16075f06ef63e1d2e15a1153e1d3e10e311331236cf366f22e7f13292f3120c262f2230f0c1b7f0c23212e20cbf20a6f2074f20c0e12d8e7a2d7a1e211d6e1d339365f30e120e1397f10e32e1291f1130c261f390c1b6f9110c1381f4e13109fda390cafda91137ef120e1da073fda0c2e13d5e130a2e13dae1d1e1cbcb,0xe5a03caf5a2e03a7fd5a5a2e20e00e2d0dee31e21a1a1e251a1a250e22edf2e320e9a0e20e1a0e21e1a0e2236f4b1c1f4bde282000a9e202e10e5a1e1cbcb2e12e5a1100331a1a30e17a0e1000a2e120e150e10e008ee1b0e14e01e1a0906a0110021006a06a05a5a00d0e5a00d33d00d3d2e5a300331a1a30e9b5e5a331e01e31e1a331d4e9b1e5a01e9b300273f09b00e31a1a33223f2e9b7e01e1a06a06a06a6a006a6a006a6a06a6a02e10022d0e7a25a5a003abf1200221a1a22ecf0e5a017a20d0221a1a2235f041f1c0f041f1e06e202020202e20e05e2520e02e20a220e07a5e3003aaf32e20e1a0e21e1a0e22ebf2e320e9a4e21e1a0e2234fdb1bffdb0aee21e052e023e05c3e03a9f2e33c2f2e0502eaf6e3233fdb1befdb07ee0d4e00a5e36e0d00ee31001d3e307a33e10e0111e3013a8f5e313c1f1e30532e9f9e3d3e2a2080208ae36e1a06e3d00d35a5a003a5f5a300331a634c1e5a04e4c0330e1a1e4c61bcf664e01e1a06a6606006a001e5a02e4c5a330a0d0e07a2d0e31a1a563356164c6562e06a6a2600cbcb2e10ecb0331a1a311000a5e100e10ecb0331a1a394a4a90e1396f110e01e1a0906a01011006a06a0110d4e10d4e10d5e10ecb2e1d1e1cbcb3e10e0d033ba4a37e1000a5e100e10ecb1e10d0332a264f3ba4a4aba0e1395f0e10ecb2e0330da0da4a4a0101100da0da013b3f003aef11,0xc8f0b6e8b08b08b08b0cb3a4f1331e1a210e00b0b1f0f13dbf3d8f51001e8b2e0115e5c0d9e5c06e15c0e13d2f2e131a1a34e129af1131a1a30e1d0e2a4a4a0b4e1a31e10eda4a4a1ada1ada1a0e120e156e10e31150e13daf0e180e120e103ee33a3f14e2367f2210e20be250e25a0e22f1f1e3120e9a3e290b1c7f92252d0eee23e311667e11a6631319a36d3306a03a3f6e12e3150e91911a223e15c01a0e16e1a1161a3363e0b1a1a60e1a02e12e33e13151958773e19911d7c0bd113d1f963a2f1196169691d12e7b91e106091129565926565a606562f0f102ee7b61c6f661e199117c7c1120f0b0b0eff9669260929060e7b6d1162e15a5a061100331a1a2e6117e69903a2f3e191966150e62e19919101000e10101e1a0e602e1005c5c02e1a9966060d01e11e01a881004191e11e01e8b1990e191042f2e100331a1a396006d960e8b6a1e61e1200227720071911e03e1be30e02e30e04e30e00e30e03e3ba4a4aba14ee012e03cef0e00cee30e1a0e30e9a4e30e1a31238f4b1c5f4b04ee1a0ae311e303cdf3087e3003d3f6e32eff6e3ba4b1c4fbade04e36e0d6e03cff21e0551e0cb0050e03ccf5e005ee310e013d2f9e312eef9e3d31237f4b1c3f4b9e36e1a000ee32e153303cbf350802020801d00d1100331a63285f10274f0331a1a2e60e01e1a09660606a031001e31a1a3100661c2f1d6101904e3011,0x7a23eafaecadcad7e53def3d4f3c3f3acfdcacad1e5357f2f3f4e57a8e5773a73a73a73a2e73a73a1e5111e31beca7a7acaca7a7a22e8a51331d2ecadca1e57a1eca7a7a2356f14e525e57a28e52321223a3a223a3a2e723f0f7a3a23e9f7a723a223a23a1e50e81e1287a213310e820e7a2355f132b7f310e827a23ad7a223ef3a1f5f3a1e81e27a7e82d32d18282e2d1e7a28820a0a21331d22d28820e7ad7a2354f132b6f32e728827a27d7a223df71f4f722d31e2d1ae2dada8e21331d2e2d3e20eca220bee72882288ae2884e288228822882288209ee9a4e3210e30e10e9a2e3223cf04ef1f3f04ef2e10e9a4e202020200e2502ee311330e1511339eca1e7a4eca0e7a113317a7a0eca9a1e294a22353f132b5f317a5eca294a4a903eeca111e31154eca9a1e25954a2e25caca9d4a5904a1e2097a7acaca1e15a0ca0e3d13eca9a065ceca22562213310eca1e7a0e21eca622352f132b4f317a0eca9a2d1eca651eca2e60beeca268a7a7a8a8a7a7a0e11e31111ee513317a1e8a7a7a2d1eca2ad2a1e5351f14e57a25e5229e52424723a2723a0e24422442e24241e51e06e81100120020e82350f102b3f047a0e048f020e8223bf41f2f45e84e202020200a1e7a9e0a282820a0a0e7a2e213317a6e0a288234ff132b2f317a1e0a2e7288223af71f1f7100103d3f0e03a4f131a1a32f2f1029bf0131a1a3239f0b1,0x822f5f102a5f01287f20278f020e82245f41fbf45e84e2020202010ee31e16e21e1a1e10e31120e9a4e21e1a0e2244f3a1faf3ace200a7e206e0a11e282820a0a223fbf2e213315e0a28822f4f132a4f31286f1e0a2e72882243f71f9f73e2ae19e287e2824e31e1ae21e1a1e10e31120e9a8e21e1a0e2242f71f8f716ee36e11e30e10fee52e803e20022002e20200e500e126e5113311e7a223e5111e3113e7a2216ee509ee81e50e126e50e11e3111e7a06225e513310e7a62214ee509ee83e56e03b3f001ee509ee053e01e53e01e500d0e0d0e02e55e009ee3003b2f120e50e21e1a0e205ee5ae82000a10ee202e52e00e51e120a0a513311e50e7a203ee51e81e51e7a3e85e53dff3d5f3c5f3aff1e50e8a455e8a49e5241f2e50a5574742e7472e41e501ee3003aef15e203ee502ee202e59e20d220d2202e55e212ee31e12e21e1a4e20bee5ae80e2dce21e5be33e13eca2e15e3210eca12240f04ef1f7f04ef1e11e20e123edfcaca0e21a21a21a21ace311330e1511330e1810e25e12051e129e12200e11e3115e3210eca0e11e31e15e3210eca1223ff062f1f6f062f12eeca1e7acaca7a213311eca227a7acaca7a22359f132b9f310eca27a0eca3e2a05eeca110e3aeca7a0e250ecad8eca11d3ca0e3d15eca2254a227a7a5eca7a21331227eca0e7a2358f132b8f31d1eca4a51eca27a0eca3e2a9eca1e20e,0xaf0221e01e7a0e9a622fcf2e0d2e0507a5e9a2e612ee0501ee056e052e020e00e7a2e03b9f0d2e0d0e00e7a1e9a22fbf08a3e01e7ace8a40fee04e322e5113311e50e7a203ee5de81e51fee316ee509ee81e51eee3114ee509ee81e510ee31e16e21e1a0e20bee500ee82000a5e200e502e300223fff003fdf23e5a2000e21a1a225e5a7a2d2000a0d01e21e1a220e02faf2e5a28bf2027df0221a1a29aa1fef9247f9aaaadd591e06e20202200220020202e300223fef003fcf22e5a0e013b8f5a221e01e21a1a56220e5a0e03b8f5a2000e21a6220e02f9f0e5a0628af2027cf0221a1a2d6561fff652e61e07e200220020202022e09e55a5a003b6f5a2002ce5221e0225e5247fddea1fffddea51e5a02e50027bf06e5248f2e51e03a003a06e202022002200550252e06e511001200207ee51e06e20200e52e07e53e5a30030bee5de8000e505a5a1e016331e03302ee53e83e09e53e5a30033e55e5a331e03318ee507ee8000e5be1a0e1331129a9a21e1a222f8f0e1a31289f29a27af9a20e1a294b1fcf903ee1a111e31120e1a06e1a2e250e1ad02ee1a0e351a1a1220a01a1a067a206ee1a3313b5f129a60e21e1a6222f7f0e1a31288f26279f9a2d1e1a651e1a2e609ee1a260e128e52200e1a206ee1a333b4f129a9a2d2e1ad1a1e52f6f19e5229e523a323a13e23a3a223a3a2e23a23a1e51e06e81100120020e,0x33e20e02e20e7a0e2520e02e25ae3003bef320e9a0e20e1a0e21e1a0e2301f2e320e9a4e21e1a0e224cf056f206f056f0cee202e5a33002cbcb0e7a111e017a7a0ecb00e21a1a2111e0110e7a2ecb01e21e1a220e0300f0e5a017a0ecb0221a1a294a4a924bf954ad4a591e06e20202200220020202e30025c5c0e7a22e5a0e013bdf1221e01e21a1a56220e5a0e03bdf122000e21a620e02fff0e5a017a0e5c0221a1a2d656204f652e61e07e2002200202020205a42e5a330028a8a0e7a25a5a003bcf17a0e8a0221a1a20e8a100440117a7a3e8a01e21e1a2224bf2adea204f2adea8a3e5a017a2e8a00e20e1a1e8a4203f8a41e0400406e202022002200200200ee00e7a222e03bbf0e05e22fef2e020e03e2249fdc202fdc13ee056e200d0e0d0e050e0d5e00fee9a22fdf2e07a5e9a294a4a911ee00e20e0500e20050e0d01ee00ade05a4e052e020e00e7a4e03b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 466 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 370 [0x30d32014573201aa45731e32014576932014573201458de732019145721e32014573832015632048156320481457583201457493201457320145a973208014570b3201457321b01457b832014573b320145732012b45732790145763201466320145732014886320145887e8320156e832014573201295621d32014573201ca45718320145732071457ac320145710d3201457320145d0d7db320145713d320145753d32014575932014579b32014573201b0d457c93201457993201457b93201457320f91457f832014574b320145732eb01457]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 466) (nx := stop_x_8) (dH stop_P 105 3305 [0xad2e8d5d507ee8bbbb88bbbb88bbbb88bbbb2e8bbbb88bbbb88bbbb884e0a20a27e8d00d20a0a207ee50e8d0e80e048f6e80a7f2e81e588d0e85a0e8d7a1e85b0a4e8d0e8d5e53e81e0a88d5a1e8dd1e85b0a1e8d0a9e80eabd6a6ad1e0ad8d2e8d8d8d9e52e0ad552e86bae588bbbb1e8bbbb7e80ebb4e82e0a20a27e8d00d20a0a21e8dd0d05d20ad0a21e8d5d5ae87eabd0eab5a0eab7aab0e0a0eabbbababd0eabd0eab6b0eabd3eab1e0a82820e0a8d0ad6a6ad0e0a22882dd6ad6abcd1e0a22882dbcdbc6ebbd0ebbab098f7ebbbcabd0ebb5a5e0a0ebbdbb0e80ebb0eab6b0ebbd3ebb1e07e8d00dd0a0ad3e8dd0d04d40ad441e8d4d49eabd6eab069fababd0eab5a0eab7aab0e0a5e80eabbbabab6b0eabd3eab1e0a82820e0a8d0abbbb5a0ebbd5e0a0ebb80ebbdbbd6a6ad0e0a228820eabdd6ad6a035fd1e0a22882d2ebb6bbbd035fd035f00eebbabab07ef0ebb074f0ebbab1e07e8d00dd0a0ad3e8dd0d0ccd40ad0acc1e8dccdcc9e83eabdababcc2eabd0eab5a0eabd7a1eab5b5b1eabd81eabd81eab0ebb6b0eabd2eab2e07e8d00dd0a0ad1e89e6b86e6b5eabbb0e52eabdabab6b0ebb0e6bd0eab5a0eab7a0eab5b1e8ab0e50eabd0eabd0eabbbbb1e6b0e0a252520a0a22d2d6a6ad0e0a22552bbbb5a0ebbd0ebb5b0ebb7a0ebb50ebbd0ebbd0ebbdbb03ee6bbb6b7ebb52ebbdbbbb2ab2e6bab1e6b,0x9f52e80a0e58804cf1a04cfd885a0e8d0e85b0a1e8d7ace8d1a1add04cf04cfdd2e8d8d2e89e6b86b887e6b0dee8040fd040fd5d5d5d040f5ddddddd040f040fdd55d00ee6b55118f6b5510bf101f0f4f0ecf0e5f040f040f0dcf0d2f550b6f0a9f09af08bf080f0e6b5dd5ad5addd7ad1e040f7addd1e5dd1e6b118f6b8d0ad0ad8d03ffd03ffd5d5d5d03ff5dddd5ad5addd7ad1e03ff7addd1e5ddddddd03ff03ffdd55dbe6b2e5118f6b6bd1e6b5510af100f0f3f0ebf0e4f03ff03ff0dbf0d1f550b5fdd0ad8d0addd8d0a8f099f08af07ff0e6b51e0a82820e0a8d115a5a10e0a22882d15ad5a1d1e0a22882d059fd059f5a04ee0a887e0ad0a0e80e0ad0e0ad0e0a50e0ad0e0a2e5a00ad09e81e5a04af0a0a04af1e8d2e5ad40ad441e8d4d45a07ee80a88d7a1e85b0a9e8d0e8d0e850e8d5e8ae0a80e0a88d0a82820e0a8d0ad2e0ad2e5a0e0a22882d2e0a50ad2e5ad1e0a22882d05afd05af0a0a3e5a2e0a880cefae0ad00ad08e81100110a0a11e8d10d04d40ad441e8d4d4880e5a01ee80a887a80e0a8e8d0e8d0e850e8d3e80a1e7a0a82820a0a0e7a110017a1e0a22882d10d047a1e0a22882d4d405ee0a8d0e0a5a0e0a0e8d0a0e80e0ad0e0ad0e0a50e0ad7e0a6e8110011e0a1e8d10d047a2e0a1e8d4d407ee0a880a0a0e8bb6e80a0a880a0a880a0a880a0a885e0a7e8d6a6ad1e0ad2e8dd5d6a5d2e0,0x5a3d27a20a20a27a2dd20e81abf193f5180f3516cf25162f050f2e5144f5119f5139f255dd5228286e2882880a2880a28858255d8a5ddd8a8add55dae6b50e7f8a8a0def0d7f550bbf0adf09ff090f085f0e6b5d8a8add55ddddd6b174f6bdddd8a1d5a8a5ad155d5a55d15d8a5d1d1d5ad5ad118a8a1d55d6b55174f5a00ee6b510ef1104f5a0f6f5a0f0f118a8a10d6f550baf0acf09ef08ff084f0e6b1e57a11e8a7a1dd1e515ef1dd12cf1dd13ff15a5a6b8d0a10ad818a5a5ad55a5d5d8a5ddd5a5add8a8add55d174fce6b5d5a5ad0e6f8a8a0ddf0d5f550b9f0abf09df08ef083f0e6b1e50a2e5a7a5a8a2e5ad5a80e5a55d5a50e5a55d5a5d05d3d2e5ad5ad2e5ad5a300335535a6b6bd5a03ee6b50a2e5a85a10df2e5a0eff2e06a5506a06a00e6b55d5dddddd55dae6b510cf103f0f5f0eef0d4f550b8f0aaf09cf08df082f0e6b8a8a7a8a7ad8a5515df7a8a7a8a7a5b5b8a8a7a8a7a5b7a7a5b5b7a7a2525255b5b0a57a7a1104af04af17a1e5b7a7a225522e6b51e5b0a8e6b50a40a47a1e5b7a7a2e20a40a42e8a7a5a25a7a7a2e8a25587a7a8a8a7a7a8a8a7a7a20e0a821e0a821e5b5d5d5b5b0a0ad5bdddd1e5bd55d2e6b55b6e6b50a102f0a0edf2e0a50a0b7f0a09bf0a081f6b6b0a504ff204ff27e5d33d204ff04ff2d0bee528280e280d3f0e50e2828583e55a0e5d0e55b0a1e5d7a4e5124f0e513,0x5a1ecf3e5a1edf5a300331a1a3d2e5a55a196f2e5a16ff30165f0331a1a3149f4c11ef4c0a2e5a85e03306a06a06a06a06a01d5a5ad11d5a5ad11dcbcbd11ebf10e5ad5a1cbcb11d7f1ccf1bff1b9fdd1d7ad10a15b0ad17a1dd818d1b6f10e5a195f15a175f5a116ef11b164fcb1160f1b158f1b148f1b11df1b13ff11b1bdd5115a5a11cbcb10d9f0cff0c4f0bcf0aef0a2f091f088f0a18d0ad811b077f06ef1b7a7a5b5b2e325b5b0e7a113315b5b1e7a221cbf1bef21aef18a183f38a7a0e5b0a228a157f2147f8a11cf8a0a30a17a0e5b3e20a0a1f0a087f0a076f0a8ad7a5a25a2e7a2d28287a7a20e0a57a7a2d7a52821e0a825b1e7a1e325b5b0e7a113317a2e5b0a21caf1bdf2d7a5a25a2e7a2d28287a7a20e0a1adf18a182f38a7a0e5b0a228a156f2146f8a11bf8a7a257ad7a520a30a15e20a0a0f0a086f0a0a820a0a820a075f0a8a0e3282828d28d2d33d2051f051f281c9f0e81b4f21acf194f5181f3516df25163f051f515ff58153f55145f511af528280e280d8f880bff0e2882885828d35a25a3d27a20a20a27a21c6f1b4f22e5124f2dd55d8d80a2d0ad288053f1a1ad7e8d1a1add053f053fd8d08ee503ee8d0e85a0e8d7a1e85b0a4e8d4e58e8052f1a1ad88d5a1e8dd1e85b0a1e8d7ace8d1a1add052f052fd81b5f3e81b8f0eee50dee80e3282828d28d2d33d2050f050f21b4f20e8d8d35a2,0xe5a0e821df28219f20e87a20a20a27a20e5a11fff5a5a1f0f12055f055f228821d5f2d1ad1a1b6f219bf1517bf5a5172f25169f055f2e515ef255d1a5514ff5130f5285a5a880e22e80a2dd88dd0a282282858280a20a21e80a2e81133120a0a207ee503ee8d0e85a0e821cf7a2e8d0e8d5e59e8d8d209f1fef1f6f1eff1daf881bcf1b1f19af5188f17af2e514ef512ff50a80a2e80a80a80a80a80e5b0ad5e5b0ad5b1e0a88d8dd7ad7a0e5b208f1fdf1f5f1eef1d9f881bbf7add7a1b0f199f5187f179f2e515df7a5dd514df512ef510ff80faf2e87ad8dd80b0f8095f858070f85b7a7a5b5b7a7a2828281e5b0a0a88d7a5a25a7a7a20e80e0a13317a1e5b7a7a228827a2d7ad7a7a21aff15186f357a1e5b0a3e57a255d7a5514cf512df50a80a87a1e5b0a3e80a0ad7a88d7a0a0a880a80a80a80a82e15a5a11d5c5cd15a1fcf0e5a1ebf115c5c11d8f1cdf1c0f1baf198f15a176f5a1171f17b167f5c1161f7b159f7b14bf7b120f7b15a5a115c5c10daf0d0f0c5f0bdf0aff0a3f092f089f7b078f06ff7b1faf1ebf17a10a10a17a1dd818d1d5f10e5a7b7b12cf1dd518d0a10ad811e5ad2e5ad33d00d35ad2e5a300331a1a3197f2e5a170f30166f0331a1a314af9b11ff9b4e03306a06a06a06a06a00e5a7a0e5a0a0e5ad0e5a80e5ad5a5a50e5ad0e5a80e5a0a3e5a5b5a0a2e5ad5a7a2e5a82e5ad3e3d00d3,0x5a0a6e5a5b5b0e7a21e5a1f3f5a7a0e5b0a221a1a219ef2e5a7a0e5b0a221a1a2152f8a133f8a0e5a0a0f2f5a5e20a00a00a00a00a0e7a5a5ad0e5a80e5ad0e5ad0e5a50e5ad0e5a85a0e0a0e5a0a0a0e5a2e0a5a5a115a5a25b5b0e7a282d287a7a11200f5a5a1f2f15b5b2e7a2d7ad7a7a221cef1c5f219df15a17df5a17a0e5b0e7a257ad7a5228a15cf2151f8a132f8a0a105f5a0a0f1f17a0e5b1e0a820a0a82e20a00a00a00a01e15a8e8115a5a1105cf05cf107ee503ee822ff88d7a1e85b0a4e8d0e8d5e58e82e5a82e5a821ef2821af21e5a1f1f5a2002288219cf1e5a5173f2516af02e5150f5131f51e5a886e28285821e87a0e5a0a0e5ad5a5ad0e5ad0e5a50e5ad5a5580e5a0a2e5a85b80a2e8d87a2e5a883e5a5e8d2e8d2e5a30030fee50bee815a5a288]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 47 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x3201456]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 47) (nx := stop_x_9) (dH stop_P 105 66 [0x5bd5bddddddd5b5bddddddd5b5bddddddd6bdd6bdd6bd5b6bd6bd6bd6bd6bddddd5b5bddddddddd6bdd6b]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 14111959991082017015
def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [15]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 8) (p2 := 13) (p3 := 45) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129288__k13

theorem PEqualNP.Outside.V_meta_129288__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14111959991082017015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14111959991082017015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129288__k13.upper, PEqualNP.Outside.V_meta_129288__k13.lower⟩
