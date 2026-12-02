import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

-- Adapted from open-goat/pequalnp-proofs PR 142829 by davidmacro (Apache-2.0).
namespace PEqualNP.Outside.V_meta_129101__k13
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
def WT : Nat := 0xffffffffffffff00fffffffffffff0f0fffffffffff0fff0fffffffffff00000ffffffffff0f0000fffffffff5f50000fffffffff0f0f000fffffffff0f0c0c0fffffffff0f05050fffffffff000f0f0ffffffffc0c0f0f0ffffffffaaaa8888ffffffffa0a00000ffffffff8888aaaaffffffff5f5f0000ffffffff5050f0f0ffffffff30303030ffffffff22222222ffffffff0f0ff0f0ffffffff0f0f0c0cffffffff0a0a0a0affffffff0a0a0000ffffffff00ff00ccffffffff00f00000ffffffff00220022ffffffff000f0000ffffffff0000fff0ffffffff0000fcfcffffffff0000a0a0ffffffff00000a0affffffff000000f0fffffff0fffffff0fffffff000000000ffffff0f00000000ffffff00f0f0f000fffff5f500000000fffff0f0ff00f000fffff0f055555050fffff0f00f0f0000fffff000f0f0f0f0ffffd0d0ffffd0d0ffffccccffccccccffffccccff00cc00ffffccccf0f0c0c0ffffccccddddccccffffcccccfcfccccffffcccc55554444ffffcccc0f0f0c0cffffaaaaffffaaaaffffa0a0ffffa0a0ffffa0a000000000ffff5f5f00000000ffff5555f0f05050ffff3030ffff3030ffff303000000000ffff2222ffff2222ffff222200000000ffff0f0ffffff0f0ffff0f0ff0f00000ffff0a0affff0a0affff0a0a00000000ffff030300000000ffff00f0ffff00f0ffff00f000000000ffff00aaffff0000ffff0022ffff0022ffff000f00000000fff0ffff00000000fff00000fff00000ffddffdd00000000ffdd0000ffdd0000ffccccccffccccccff550000ffff0000ff33ff33ff00ff00ff33ff00ff33ff00ff33ff0000000000ff0fffff00000000ff0fff0fffff0000ff0f0f0fffff0000ff0f0000ff0f0000ff0aff0aff0aff00ff0aff0aff00ff0aff0aff00ff0aff00ff00fffff000f0f0ff00ffffcc00ccccff00ff0aff00ff0aff00ff00ff0fff00ff00ff00ff0aff0aff00f000fffff0f0fcfcfcfc00000000fcfc0000fcfc0000fafafafaf0f0fafafafaf0f0fafaf0f0f5f5ffff00000000f5f5f5f5ffff0000f5f50000f5f50000f3f3f0f033330000f3f3f0f000000000f3f33333f0f00000f300f300f300f300f0fff0f0f0f0f0f0f0f0fffff000ff00f0f0ffffc0c0ccccf0f0f3f300000000f0f0f0fff0f0f0f0f0f0f0f0fffffff0f0f0f0f0fffff000f0f0f0f0ffffc0c0f0f0f0f0ffff5050f0f0f000ffffff00f0f0f000f0f0f0f0f0f0c0c0ffffccccf0f0a0a0ffff0000f0f000f0ffff0000f0f000000f0f0000f0f0000000000000f000fffff0f0f0f0f000f0f0f0f0f0f0f000f000fffff0f0f000f000f000f000eeeeeeeeeeeeeeeedddddddd00000000dddd0000dddd0000d0d0d0d0ffffd0d0d0d00000ffff0000cfcfcfcf00000000cfcf0000cfcf0000cf00cf00cf00cf00ccccffffcc00ff00ccccffffc0c0f0f0ccccffccccccffccccccccccc0c00000cccccccc88880000cccccccc00cc0000cc00cc00cc00cc00bbbbaaaa33330000bbbb3333aaaa0000afafaaaa0f0f0000afaf0f0faaaa0000afaf0f0f00000000aaaaaaaaffff0000aaaaaaaaaaaaa0a0aaaaaaaaaaa0aaa0aaaaaaaaa0a0aaaaaaaaaaaa0a0a0000aaaaaaaa00a000a0aaaaaaaa00000a0aaaaaaa00aaaaaa00aaaaa0a0a0a0a0a0aaaa0a0a0a0a0a0aaaaa000000000000aa00aa00aa00aaaaa0aaa0aaa0aaa0a0a0a0ffff00000000a0a0aaaaa0a0a0a0a0a0a0a0ffffa0a0a0a0a0a0ffff0000a0a0a0a0aaaaa0a0a0a0a0a0a0a0aaaaa0a0a0a0a0a00000a0a0a0a00000a0a0a0a00000a0a000008888aaaa8888aaaa88888888aaaaaaaa77775555000000005f5fffff000000005f5f5f5fffff00005f5f0f0fffff00005f5f00005f5f00005555ffff5050f0f05555ffff4444cccc555577770000000055555050fffff0f055554444ffffcccc555500005555000055005500550055005050f0f05050f0f03f3f33330f0f00003f3f0f0f333300003f3f0f0f0000000033ff333300ff000033ff00ff33330000333333330022000033330000f3f3f0f033330000bbbbaaaa2f2f00002f2f00000fff0fff0f0f00000fff0f0f00ff00000fff00ff0f0f00000f0fffff0c0ccccc0f0fffff0000f0f00f0fafaf0000aaaa0f0f0fff000000000f0f0f0fafaf00000f0f0f0f0fff00000f0f0f0f00000a0a0f0f0f000f0f0f000f0f0c0cffffcccc0f0f0000fffff0f00f0f0000f0f000000f0f0000afafaaaa0f0f0000000000000f000f000f000f000a0affff000000000a0aaaaa0a0a0a0a0a0a0a0affff0a0a0a0a0a0affff00000a0a0a0aaaaa0a0a0a0a0a0a0a0aaaaa0a0a0a0a0a0a00000a0a0a0a00000a0a0a0a00000a0a000000ffff0000ffff0000ff00ff00ff00f000ff00ff00a000a000ff00000000000000fa00fa00fa00fa00f0ffff0000000000f000f0ffff00f000f000f0ffff000000f000f000f0000000f000f0000000f000f0000000f0000000cc00cc00cc00cc00aa000000aa00aa000fffff00000000000f0000000f00000000fff00000fff00000fcfc0000fcfc0000f0f0000000000000aaaa000000000000a0a00000a0a0000033333333000000000f0f0000f0f000000f0f0000000000000a0a00000a0a000000ff00000000000000f0000000f0000000aa00aa00aa00000000fffffff000000000ffffa0a000000000ffff303000000000ffff222200000000ffff0a0a00000000ffff00f000000000ffff002200000000fff0fff000000000ffaaff0000000000ff33ff0000000000ff22ff2200000000ff00ffaa00000000fcfcfcfc00000000f3f3f0f000000000f0f0000000000000aaaa000000000000a0a0a0a0000000000f0ff0f0000000000f0f0000000000000a0a0a0a0000000000ff00000000000000f000f0000000000000f0f0000000000000aaaaffffffffd0d0d0d0ffffffffa0a0a0a0ffffffff00f000f0ffffffff000000aaffffff5500000000ffffff0000000000ffff0000ffff00aaffff0000ff550000fff0fff0fffffff0fff0fff0ffff0000fff0fff0fff0ff00fff0fff0fff00000fff0fff0ff00fff0fff0fff00000fff0fff0ff00fff0fff0ffaaffaaff00ffaaffaaff00ffaaff00ffaaff0000000000ffaaaaaaffaaaaaaff55ffff00000000ff22ff2200000000ff0fff0fff0f0000ff00ffffff00ff00ff00fff0fff0fff0ff00ffaa00000000ff00ff3300000000ff00ff00fffffff0ff00cc00ffffccccfafafafafafafafaf5f5f5f5f5f50000f3f3f0f0f3f3f0f0f0faf0faf0f0f0faf0f2f0f2f0f2f0f2f0f0f000f0f0f000f0f0c0c0c0c0c0c0f0f00f0f00000000f0d0f0d0f0d0f0d0f050f050f0f0f050f000f000f000f0f0cfffcccccfcfccccc0c0f0f0c0c0f0f0aaaaaaaa88888888aaaa8888aaaa8888a8a8a8a8a8a8a8a88a8a8a8a8a8a8a8a5f5f5f5f5f5f0000555555005555550050505050f0f050505050505050505050333333003333330033003300330033000fff0f0f000000000f0ff0f0000000000f0fafaf000000000f0f3f3f000000000f0f0f0f0a0a00000f0f0f0f000f00000f0f0c0c0c0c0c0c00ff00ff000f000000f000ff00f000f000f000f000ff00f000aa00aa00aa000000aa00aa000000aa0022002200220022000f000fffff0000ffffffff00aa0000ffffff00ff00ff00fffff0f00000f0f0ffffcccc0000ccccffff0000ff000000ffff0000f0f0f0f0ffccffccffccffccff55ff55ff50ff50ff0fff0f00000000ff0aff0aff00ff00ff00ffff00000000f5f5f5f500000000f3f3f3f3f0f0f0f0f2f2f2f2f2f2f2f2f0f0fffff0f00000f0f0fafaf0f0fafaf0f0f0f0fafafafaf0f05050f0f05050d0d0d0d0d0d0d0d0c0c0ccccc0c0ccccc0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c0aaaaaaaaaa00aa00aaaaa0a0aaaaa0a0aaaa0a0aaaaa0a0aaaaa0000aaaaaaaaaa00aaaaaa00aaaaaa00aa00aaaaaaaaa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0000000005f5f5f5f000000005555ffff0000000055555555ffff0000505550555050505033333333003300000f0fffff0f0f00000f0f0f0f0f000f000a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0000000000f000f0000000000000fffff0f0f0f00000ffff0000ff000000f0f0fffff0f0fffff000fffff0f0ffff555500000000ff30ff30ff30ff30ff22ff22ff22ff22ff0fff0fff0fff00ff00ff00ffff0000f0fff0fff0fff0f0f0fff0f0f0fff0f0f0f0f0faf0f0f0faf0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f050505050f0f0f050f0f0f050f0f0c0c0f0f0c0c0f000f0f0f000f0f0333333333030000033333333222200002f2f2f2f000000000f0f0f0f0c0c0c0c0f0f0c0c0f0f0c0c00ff00ffffff000000ff00ff00cc00cc00ff00f000f000f000ff00cc00ff00cc00fc00fc00fc00fc00aa000000aa0000000f000f000f00000000aaaaaaaaaaaa000000aa000000aa00000000ffffff00ffffffff0000aaaaffff0000ffffaaaaffff000055550000ff000000ff000000fafafafaf0f0f0f0f500f500f500f500f0f0fffff0f0f0f0f0f00000f0f0f0f0aaaaaaaa0a0a0a0aaaa0aaa0aaa0aaa0aa0aaa0aaa0aaa0a22222222222222220fff00000f0f0000ffffffff00ff0000ffffffff0000f0f0ffffaaaaffff0000ffff0f0f00000000fff0fff0ff00ff00fff0fff000000000fff0ff00fff0ff00ffaaffaaff00ff00ff0fff0fff00ff00ff00fff0ff00fff0ff00ffaaff00ffaaff00ff00ffaaffaaf0faf0faf0f0f0f0f050f050f0f0f0f0ccccccccffffcccc50505050f0f0f0f000ff00f000ff00f000aa00aa00000000000f000f000000000000f0f0f0f0f0f00000000000aa00aaffaaffaaffa0ffa0ff00ff00f000f00055550000ffff00000000cccccccc0000ffffffffaaaa0000fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000ff0fff00ff0fff00f055f055f050f050ccccccccc0c0c0c055555555505050500f0fffff000000000055005500500050ffff0000fffff0f0ffaaffaaf0a0f0a030303030303030300f0f0000ffff00000c0c0c0c0c0c0c0cffff00ffffff0000ff00ff00fff0fff0f0f0ffff00000000aaaaaaaaaaaa0000000a000a000a000a0000ff000000ff00ffffffff33330000ffff00000f0f0000ffa0ffa0ffa0ffa0ff000000ffff0000f0f0f0f0ffff0000aaaaaaaa0000aaaa0f0ff0f00f0ff0f00f0f0f0fffff000000000000ffffccccfffffffff0f00000ffff0f0fffff0000f0f0f0f0f0f00000fcfcfcfcfcfcfcfcf0f00000ffff0000ccccffff00000000a0aaa0aaa0a0a0a00000cccccccccccccfcfcccccfcfcccc00a000a000a000a00000aaaa0000aaaa00000000fffff0f0ffffffff0f0f0000ffff0000f0f00000ffff0000cccc0000f0f0f0f00000f0f0cccc0000ffff00000f0f0f0f0f0f00000000ffff0000f0f0ffffff00ffffff00ffff3333ffff000000ff00ff00ff0000aaaa0000aaaa000000aa00aa00a000a0ff00ff00ffffff00ffffcccc0000000000ff000000ff00000000f0f00000f0f0aaaaaaaaa0a0a0a00f0f0f0ff0f0f0f0ffffffffff00ff00f0f0f0f0fffff0f00000ffff0000cccc3333333330303030f0f00000f0f00000cccccccccccc000000000000aaaaaaaafffff0f0fffff0f0ffffffffcccccccc33333333000000000f0f00000f0f000000000000f0f0f0f03333000033330000aaaaaaaa00000000f000f000f0f0f0f00a0a0a0a0a0a0a0aa0a0a0a0a0a0a0a0ff0aff0aff0aff0affffccccffffcccc00ff00ff00f000f0f0f0f0f0000000000000ffffffff0000ffffccccccccccccfff0fff0fff0fff000f000f000f000f033333333333300000f0f0f0f00000000fffffffff0f0f0f0f0fff0fff0f0f0f000ff00ff00000000ffaaffaaffaaffaa0000ffff00000000ffff000000000000ffffffffffff000000000000ffff000000aa00aa00aa00aaaaaaaaaaaaaaaaaaff00ff00ff00ff00ffff0000ffff0000ffffffff00000000ccccccccccccccccf0f0f0f0f0f0f0f0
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
def s0_d_1 := dS 3 [0x512]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 2 := lowSearch s0_B s0_l_1 (by decide +kernel)

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (3689348814741910323,2,[0,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(3689348814741910323,2,[0,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16]
def s1_QM : List Nat := [1,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 31 3 5 32 (ofL [1057]) (ofL [32767]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_2 := dS 8 [0x10d5035e4e03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 1 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x5103]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (dH s1_P 1 4 [0xd00d]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 7957419012188434030
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (17361641481138401520,2,[0,1],false) := mkSlice (w := 4) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(17361641481138401520,2,[0,1],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32,64]
def s2_QM : List Nat := [1,16,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 7 5 3 8 (ofL [4681]) (ofL [32767]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_2 := dS 8 [0x596d1319513]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 1 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := by decide +kernel
def s2_d_3 := dS 4 [0x5103]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (dH s2_P 1 4 [0xd0d]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 := dS 4 [0x5103]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 13744632839234567870
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (6148914691236517205,2,[1,2],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(6148914691236517205,2,[1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32,128]
def s4_QM : List Nat := [1,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 3 6 2 4 (ofL [1365]) (ofL [4095]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 := dS 4 [0x5103]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 1 2 [0x1e0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 434041037028460038
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (1085102592571150095,2,[0,1],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(1085102592571150095,2,[0,1],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4]
def s5_QM : List Nat := [1,8,16,32,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 63 2 6 64 (ofL [65]) (ofL [4095]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 := dS 4 [0x5103]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 1 2 [0x1e0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 9404222468949967490
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,2,[1,2],true) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,2,[1,2],true)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,128]
def s6_QM : List Nat := [1,4,8,16,32,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 63 2 6 64 (ofL [65]) (ofL [4095]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_3 := dS 4 [0x5103]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 1 2 [0x1e0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 12442509728149187756
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,128]
def s7_QM : List Nat := [1,2,16,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 := dS 4 [0x5103]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 0 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 13762647512626151166
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6124988953138320640,2,[1,2],false) := mkSlice (w := 8) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceD := [(6124988953138320640,2,[1,2],false),(18374966859414961920,4,[0,1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,15],[0,8,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,32768]
def s8_QM : List Nat := [1,256,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 7 13 3 8 (ofL [78536544841]) (ofL [549755813887]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1]]
def s8_d_4 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 2 4 [0x1e13e0]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 10374200039378030584
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5,6,7,8,9,10,11,15],[0,1,2,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,32,64,128,256,512,1024,2048,32768]
def s9_QM : List Nat := [1,2,4,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 1 2 [0x2e0]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 12609708415564820222
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def s10_QM : List Nat := [1,256,4096,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 12 4 16 (ofL [18764998447377]) (ofL [281474976710655]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 0 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 1943895850660535034
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3674993371882992384,2,[0,2],false) := mkSlice (w := 8) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(3674993371882992384,2,[0,2],false),(14757395258967641292,3,[0,2,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,32,64,128,512,2048,4096]
def s11_QM : List Nat := [1,4,256,1024,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 3 3 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2]]
def s11_d_4 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 3 8 [0x22001001]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 2301374525774766064
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (2459565876494606882,2,[2,3],false) := mkSlice (w := 1) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[2,3,1],false),(2459565876494606882,2,[2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[4,5,6,7,8,9,10,11,12],[0,1,2,3,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096]
def s12_QM : List Nat := [1,2,4,8,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1]]
def s12_d_4 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 2 4 [0x8e011]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 264027556895392682
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,32,128,256,512]
def s13_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 1 1 [0x0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 36592305326653570
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,4,[3,1,2],true)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,7],[0,2,3,4,5,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,128]
def s14_QM : List Nat := [1,4,8,16,32,64,256,512,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 16383 2 14 16384 (ofL [16385]) (ofL [268435455]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 1 2 [0xae0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 169450521589580378
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (14355442858917939,2,[0,2],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(14757395258967641292,4,[0,2,3],false),(14355442858917939,2,[0,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(0,[(3,1,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,64,512]
def s15_QM : List Nat := [1,4,32,128,256,1024,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 9 9 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,11]]
def s15_d_3 := dS 15 [0x29f8d144eed51045106c4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 9 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 3 = s15_d_3.length := by decide +kernel
def s15_d_4 := dS 48 [0x98510455104a856510455104385f8d5104529510455103ad451951045]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 3) (nx := s15_x_3) (dH s15_P 9 28 [0x87011065011334901d10d2122d01]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 8 = s15_d_4.length := by decide +kernel
def s15_d_5 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 8) (nx := s15_x_4) (dH s15_P 9 23 [0x2dd214e011022dd2dddd111e0]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 4395017349002837246
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (6124988953138320640,2,[1,2],false) := mkSlice (w := 8) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[3,1,2],true),(6124988953138320640,2,[1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(2,0,1)]),(1,[(0,0,1)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(0,[(0,1,2)]),(1,[(2,0,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,4,5,6,7,10,11,12,13],[0,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,16,32,64,128,1024,2048,4096,8192]
def s16_QM : List Nat := [1,256,512,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 9 9 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9]]
def s16_d_3 := dS 15 [0x5174e0451036e4596dcb44]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 9 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 3 = s16_d_3.length := by decide +kernel
def s16_d_4 := dS 48 [0xcfd5104551f4e045d8d51045504e104510d51045fc51045510cb45596d1045]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 3) (nx := s16_x_3) (dH s16_P 9 28 [0x80176033015401d201d201901d01]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 8 = s16_d_4.length := by decide +kernel
def s16_d_5 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 8) (nx := s16_x_4) (dH s16_P 9 24 [0xd22dd22ddddd00111e0111e01e1]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 12389028666517924846
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (361700864190383365,2,[1,3],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s17_B s4_B s4_L (by decide +kernel)
def s17_Z : List SliceD := [(361700864190383365,2,[1,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6,7,8,9,11,13,15],[0,4,10,12,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64,128,256,512,2048,8192,32768]
def s17_QM : List Nat := [1,16,1024,4096,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 2 2 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1]]
def s17_d_4 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 2 4 [0x1e13e0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 787579002338282222
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32,64,128,512,2048]
def s18_QM : List Nat := [1,16,256,1024,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 0 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 786453085251308266
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,32,64,128,512,2048]
def s19_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 0 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 623758066183571624
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,32,128,2048]
def s20_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 4095 4 12 4096 (ofL [68736258049]) (ofL [281474976710655]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 0 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 776882790012029640
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s21_B s3_B s3_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,64,128,512,2048]
def s21_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1]]
def s21_d_3 := dS 10 [0x7ed5044291044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 2 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 2 = s21_d_3.length := by decide +kernel
def s21_d_4 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 2) (nx := s21_x_3) (dH s21_P 2 4 [0xd1d0]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 12460524401540771052
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s22_QM : List Nat := [1,2,16,256,512,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 0 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 12465028069888666876
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s23_B s3_B s3_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s23_QM : List Nat := [1,2,256,512,4096,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 1 1 [0x0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 3093457196460944110
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s24_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 0 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 13895284632562563008
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (187647121205930,3,[2,3,1],false) := mkSlice (w := 1) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (12249977906276641280,3,[4,1,2],true) := mkSlice (w := 9) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (17361641481138401520,5,[1,3,0,4],false) := mkSlice (w := 4) s25_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (1085102592571150095,6,[3,1,4,0],false) := mkSlice (w := 0) s25_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (217020518514230019,4,[3,0,4],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
def s25_Z : List SliceD := [(4919131752989213764,4,[2,3,4],false),(187647121205930,3,[2,3,1],false),(12249977906276641280,3,[4,1,2],true),(17361641481138401520,5,[1,3,0,4],false),(1085102592571150095,6,[3,1,4,0],false),(217020518514230019,4,[3,0,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(4,[(2,0,2)]),(4,[(0,0,2)]),(4,[(1,0,2)]),(4,[(3,0,2)]),(4,[(0,0,2),(1,3,4)]),(4,[(1,0,2),(3,3,4)]),(4,[(2,0,2),(3,0,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[6,7,8,9,10,12,13,14,15,16,18,20,22,23,30,31],[0,1,2,3,4,5,11,17,19,21,24,25,26,27,28,29])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [64,128,256,512,1024,4096,8192,16384,32768,65536,262144,1048576,4194304,8388608,1073741824,2147483648]
def s25_QM : List Nat := [1,2,4,8,16,32,2048,131072,524288,2097152,16777216,33554432,67108864,134217728,268435456,536870912]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 13 13 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,2,5,4,3,6,13,14,15,7,8,9,10,11,12],[16,19]]
def s25_d_4 := dS 24 [0x9c2fd51059c5afc515fc19d1435fc14dad35]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 13 1 [0x1]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 4 = s25_d_4.length := by decide +kernel
def s25_d_5 := dS 46 [0x9c5a510519d10435104dad355afc514369cfc51436fc5143ca6fc5103d436]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 4) (nx := s25_x_4) (dH s25_P 13 21 [0x95a0e1d2184a1173a9d30d00d]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 7 = s25_d_5.length := by decide +kernel
def s25_d_6 := dS 62 [0x5a5104369c51043651043ca651003d436fc5143581e5104365104369e671e51043651043836]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 7) (nx := s25_x_5) (dH s25_P 13 181 [0x7a12116a2a122145533001e10d12219622112211455330030110261e2125454020381ad21010202e1211611451030170a0e1010d110dddd03ee05e5442e0211e02e10010e01e2145510e00e1002e2151145e00e11e00e11e01004e10045510e06e10051145e02e11e0100]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 9 = s25_d_6.length := by decide +kernel
def s25_d_7 := dS 6 [0x510435]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 9) (nx := s25_x_6) (dH s25_P 13 33 [0xdddd4e43030303030d0e43d0d0d0d03552e0]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 14267403365133582276
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (18446462603027742720,4,[3,0,2,1],true) := mkSlice (w := 16) s26_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (1085102592571150095,6,[1,3,4,0],false) := mkSlice (w := 0) s26_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (18374966859414961920,4,[4,0,2,1],true) := mkSlice (w := 8) s26_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s26_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (6148914691236517205,5,[1,3,4,2],false) := mkSlice (w := 0) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (14757395258967641292,5,[0,3,4,2],true) := mkSlice (w := 2) s26_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s26_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (18374686483949813760,3,[0,2,1],true) := mkSlice (w := 24) s26_B s3_B s3_L (by decide +kernel)
def s26_Z : List SliceD := [(18446462603027742720,4,[3,0,2,1],true),(1085102592571150095,6,[1,3,4,0],false),(18374966859414961920,4,[4,0,2,1],true),(12297829382473034410,5,[1,2,3,4],false),(6148914691236517205,5,[1,3,4,2],false),(14757395258967641292,5,[0,3,4,2],true),(3689348814741910323,5,[0,2,3,4],false),(5787213827046133840,4,[1,3,4],false),(18374686483949813760,3,[0,2,1],true)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_8
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(1,[(0,1,2)]),(7,[]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)]),(1,[(0,1,2),(1,1,2)]),(8,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,30,31],[0,1,3,4,5,25,27,28,29])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,67108864,1073741824,2147483648]
def s26_QM : List Nat := [1,2,8,16,32,33554432,134217728,268435456,536870912]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 14 14 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,4,2,3,6,5,1,7,8,9,10,11,12,13,14]]
def s26_d_5 := dS 6 [0x51003dca5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s26_P 14 4 [0x3a3a2a2a]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 1 = s26_d_5.length := by decide +kernel
def s26_d_6 := dS 28 [0x5a5104369c51043651043ca651003d436]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 1) (nx := s26_x_5) (dH s26_P 14 103 [0xe21a1a72006620e8264420e5241120e32102000a0a00706600e8064400e5001100e31e022004a029006545431319920d00e2000e765454313177]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 4 = s26_d_6.length := by decide +kernel
def s26_d_7 := dS 6 [0x510435]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 4) (nx := s26_x_6) (dH s26_P 14 32 [0xdddd5e6545454541e6313131311e6313131]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 14251069020387538884
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (217020518514230019,3,[3,4,0],false) := mkSlice (w := 0) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (71776119077928960,3,[0,2,1],true) := mkSlice (w := 16) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (12249977906276641280,3,[4,1,2],true) := mkSlice (w := 9) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (187647121205930,3,[2,3,1],false) := mkSlice (w := 1) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (18374966859414961920,5,[0,4,2,1],true) := mkSlice (w := 8) s27_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (6148914691236517205,4,[1,3,4,2],false) := mkSlice (w := 0) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (281470681808895,4,[2,3,1,0],false) := mkSlice (w := 0) s27_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (16557098929935,3,[3,1,0],false) := mkSlice (w := 0) s27_B s3_B s3_L (by decide +kernel)
def s27_Z : List SliceD := [(217020518514230019,3,[3,4,0],false),(71776119077928960,3,[0,2,1],true),(12249977906276641280,3,[4,1,2],true),(187647121205930,3,[2,3,1],false),(18374966859414961920,5,[0,4,2,1],true),(6148914691236517205,4,[1,3,4,2],false),(281470681808895,4,[2,3,1,0],false),(16557098929935,3,[3,1,0],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_7
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,6,7,8,9,10,12,13,14,15,16,18,22,23,24,26,30,31],[0,1,3,4,5,11,17,19,20,21,25,27,28,29])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,64,128,256,512,1024,4096,8192,16384,32768,65536,262144,4194304,8388608,16777216,67108864,1073741824,2147483648]
def s27_QM : List Nat := [1,2,8,16,32,2048,131072,524288,1048576,2097152,33554432,134217728,268435456,536870912]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 8 8 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,2,1,3,5,4,6,7]]
def s27_d_4 := dS 6 [0x5144e035]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s27_P 8 1 [0x2]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 1 = s27_d_4.length := by decide +kernel
def s27_d_5 := dS 36 [0x9c5103559510455104f85d8d510352910435103ad435]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 1) (nx := s27_x_4) (dH s27_P 8 38 [0x323211730e2d0e00e34e22e0223e022117734e00e3114e0]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 6 = s27_d_5.length := by decide +kernel
def s27_d_6 := dS 6 [0x510435]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 6) (nx := s27_x_5) (dH s27_P 8 42 [0x1d551662205110d60d20d0e512e014141e10d4d100410]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 6158530998460448592
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (3472328296227680304,4,[0,3,4],true) := mkSlice (w := 4) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (281470681808895,4,[3,2,1,0],false) := mkSlice (w := 0) s28_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (1085102592571150095,5,[3,1,4,0],false) := mkSlice (w := 0) s28_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (12297829382473034410,6,[3,2,4,1],false) := mkSlice (w := 1) s28_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (71777214294589695,4,[4,2,1,0],false) := mkSlice (w := 0) s28_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (225176545447116,3,[3,2,0],false) := mkSlice (w := 2) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (3689348814741910323,6,[2,3,4,0],false) := mkSlice (w := 0) s28_B s16_B s16_L (by decide +kernel)
def s28_Z : List SliceD := [(3472328296227680304,4,[0,3,4],true),(281470681808895,4,[3,2,1,0],false),(1085102592571150095,5,[3,1,4,0],false),(12297829382473034410,6,[3,2,4,1],false),(71777214294589695,4,[4,2,1,0],false),(225176545447116,3,[3,2,0],false),(3689348814741910323,6,[2,3,4,0],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_6
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(1,1,2)]),(3,[(2,1,2)]),(4,[]),(3,[(1,0,2)]),(5,[]),(6,[(1,1,2)]),(6,[]),(6,[(2,0,2)]),(3,[(0,0,2)]),(6,[(2,1,2)]),(3,[(2,0,2)]),(3,[(3,0,2)]),(6,[(3,1,2)]),(3,[(0,0,2),(1,3,4)]),(6,[(0,1,2)]),(3,[(1,0,2),(3,3,4)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,6,8,9,10,11,12,13,14,16,17,18,20,21,22,24,26,28,30],[0,1,2,3,5,7,15,19,23,25,27,29,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,64,256,512,1024,2048,4096,8192,16384,65536,131072,262144,1048576,2097152,4194304,16777216,67108864,268435456,1073741824]
def s28_QM : List Nat := [1,2,4,8,32,128,32768,524288,8388608,33554432,134217728,536870912,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 20 20 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,2,6,8,3,7,13,14,15,16,4,5,9,10,11],[12,17,18,19,20,21,22,23]]
def s28_d_5 := dS 47 [0xe8d50435e8d5043ca6504f7e354a9c514364a5143ca69c5143a965143a9ca6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s28_P 20 14 [0x1e49a401e17a7a400e40]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 7 = s28_d_5.length := by decide +kernel
def s28_d_6 := dS 40 [0x5a5104369c51043651043ca651003d4364a514355143a95]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 7) (nx := s28_x_5) (dH s28_P 20 120 [0x131e10e90a11612210e0120e0a095511331daba770e87631120020e708550e30e13130202caaadd5e3a7e60e131330e1021201011010d18a03e6a1dd14e5a0ae2a00de22e01dd104ee0ae1a1e0]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 6 = s28_d_6.length := by decide +kernel
def s28_d_7 := dS 6 [0x510435]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 6) (nx := s28_x_6) (dH s28_P 20 21 [0xdddd0d2d0202024e4a2e000ee50]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 17543755103917830224
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,0,4),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (71777214294589695,4,[4,2,1,0],false) := mkSlice (w := 0) s29_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (18446462603027742720,4,[1,0,3,2],true) := mkSlice (w := 16) s29_B s20_B s20_L (by decide +kernel)
def s29_Z : List SliceD := [(71777214294589695,4,[4,2,1,0],false),(18446462603027742720,4,[1,0,3,2],true)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[4,6,12,13,14,15,16,17,18,20,21,22,24,25,28,29,30,31],[0,1,2,3,5,7,8,9,10,11,19,23,26,27])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [16,64,4096,8192,16384,32768,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,268435456,536870912,1073741824,2147483648]
def s29_QM : List Nat := [1,2,4,8,32,128,256,512,1024,2048,524288,8388608,67108864,134217728]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 2 2 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1]]
def s29_d_5 := dS 6 [0x510435]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s29_P 2 4 [0x1100]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 1128728435127618696
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (3689348814741910323,4,[4,0,3,2],false) := mkSlice (w := 0) s30_B s20_B s20_L (by decide +kernel)
def s30_Z : List SliceD := [(3689348814741910323,4,[4,0,3,2],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,7,10,11,17,19,21,23,24,25,26,27],[0,1,2,4,5,6,8,9,12,13,14,15,16,18,20,22,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,128,1024,2048,131072,524288,2097152,8388608,16777216,33554432,67108864,134217728]
def s30_QM : List Nat := [1,2,4,16,32,64,256,512,4096,8192,16384,32768,65536,262144,1048576,4194304,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 := dS 6 [0x510435]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s30_P 1 1 [0x0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def stop_T : Nat := 17318015638836342864
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,21,23),(2,0,4),(3,5,13),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (2314885530818453536,4,[3,4,5],false) := mkSlice (w := 5) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (361700864190383365,5,[4,1,5,3],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (2449995581255328256,4,[2,4,5],false) := mkSlice (w := 9) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (2814792717434890,4,[4,1,5],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (14757170082422194176,5,[0,5,3,2],true) := mkSlice (w := 18) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (13369548,3,[4,2,0],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (225176545394688,3,[0,3,2],true) := mkSlice (w := 34) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (72340172838076673,4,[4,5,3],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (45036683478958240,4,[4,5,1],false) := mkSlice (w := 5) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (281470681808895,6,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (360293467831665920,4,[4,1,5],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (13511005043687472,4,[0,4,5],true) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (6124988953138320640,5,[2,4,1,5],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (2290649224,3,[3,4,2],false) := mkSlice (w := 3) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (14757395258967641292,7,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14355442858917939,6,[2,4,5,0],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3689292519746568192,3,[0,3,2],true) := mkSlice (w := 48) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3377751260921868,3,[4,5,0],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (12297829382473034410,8,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (12297641735351828480,4,[5,1,2,3],true) := mkSlice (w := 17) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1095216660735,4,[5,2,1,0],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (71777214294589695,8,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (844437815230467,4,[4,5,0],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (47851476196393130,6,[4,2,5,1],false) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (4919131752989213764,4,[2,4,5,3],false) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (3689348814741910323,8,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (289360691352306692,3,[4,5,3],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (2863311530,4,[3,4,2,1],false) := mkSlice (w := 1) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (1224997790627664128,4,[2,4,5],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (562958543486978,2,[4,5],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (868082074056920076,4,[4,0,3,5],false) := mkSlice (w := 2) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (18446744069414584320,5,[0,1,2,3,4],true) := mkSlice (w := 32) stop_B s30_B s30_L (by decide +kernel)
def stop_Z : List SliceD := [(2314885530818453536,4,[3,4,5],false),(361700864190383365,5,[4,1,5,3],false),(2449995581255328256,4,[2,4,5],false),(2814792717434890,4,[4,1,5],false),(14757170082422194176,5,[0,5,3,2],true),(13369548,3,[4,2,0],false),(225176545394688,3,[0,3,2],true),(72340172838076673,4,[4,5,3],false),(45036683478958240,4,[4,5,1],false),(281470681808895,6,[0,1,2,3,5],false),(360293467831665920,4,[4,1,5],false),(13511005043687472,4,[0,4,5],true),(6124988953138320640,5,[2,4,1,5],false),(2290649224,3,[3,4,2],false),(14757395258967641292,7,[0,2,3,4,5],false),(14355442858917939,6,[2,4,5,0],false),(3689292519746568192,3,[0,3,2],true),(3377751260921868,3,[4,5,0],false),(12297829382473034410,8,[1,2,3,4,5],false),(12297641735351828480,4,[5,1,2,3],true),(1095216660735,4,[5,2,1,0],false),(71777214294589695,8,[0,1,2,4,5],false),(844437815230467,4,[4,5,0],false),(47851476196393130,6,[4,2,5,1],false),(4919131752989213764,4,[2,4,5,3],false),(3689348814741910323,8,[0,2,3,4,5],false),(289360691352306692,3,[4,5,3],false),(2863311530,4,[3,4,2,1],false),(1224997790627664128,4,[2,4,5],false),(562958543486978,2,[4,5],false),(868082074056920076,4,[4,0,3,5],false),(18446744069414584320,5,[0,1,2,3,4],true)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[(1,3,4)]),(21,[]),(21,[(2,3,4)]),(4,[(2,0,2)]),(22,[]),(23,[]),(14,[(2,0,2)]),(24,[]),(18,[(2,3,4)]),(18,[(1,3,4)]),(25,[]),(18,[(0,3,4)]),(14,[(1,0,2)]),(18,[(3,3,4)]),(21,[(0,3,4)]),(21,[(3,3,4)]),(25,[(1,3,4)]),(25,[(2,3,4)]),(23,[(1,0,2)]),(25,[(0,3,4)]),(4,[(1,0,2)]),(23,[(2,0,2)]),(15,[(1,1,2)]),(26,[]),(14,[(0,0,1)]),(21,[(1,3,4),(3,1,5)]),(14,[(2,0,1)]),(15,[(2,1,2)]),(14,[(2,3,4)]),(14,[(1,1,4)]),(18,[(2,1,2)]),(27,[]),(14,[(1,1,2)]),(14,[(2,1,2)]),(18,[(0,3,4),(1,0,5)]),(21,[(1,2,4),(2,3,4)]),(18,[(1,0,3)]),(18,[(1,0,4)]),(9,[(2,0,3)]),(15,[(0,1,2)]),(14,[(3,1,4)]),(23,[(3,0,2)]),(21,[(1,2,4)]),(23,[(0,0,2)]),(21,[(1,2,4),(1,3,4)]),(18,[(1,3,4),(3,0,5)]),(18,[(3,0,4)]),(25,[(0,3,4),(1,3,4)]),(21,[(2,2,4)]),(18,[(2,1,2),(1,3,4)]),(18,[(2,1,2),(2,3,4)]),(18,[(2,1,2),(3,3,4)]),(18,[(3,0,3)]),(25,[(3,3,4)]),(18,[(2,1,2),(0,3,4)]),(9,[(1,0,3)]),(15,[(3,1,2)]),(21,[(2,2,4),(2,3,4)]),(4,[(2,1,3)]),(10,[(3,1,2)]),(21,[(0,3,4),(1,1,5)]),(21,[(2,2,4),(1,3,4)]),(25,[(2,0,2)]),(23,[(1,0,2),(3,3,4)]),(14,[(3,1,3)]),(18,[(3,0,4),(2,3,5)]),(28,[]),(18,[(2,1,2),(1,3,4),(3,0,6)]),(29,[]),(15,[(0,1,2),(1,1,2)]),(18,[(2,3,4),(3,3,4)]),(18,[(1,0,4),(0,3,5)]),(23,[(0,0,2),(1,3,4)]),(18,[(2,1,2),(0,3,4),(1,0,6)]),(25,[(1,0,2)]),(21,[(0,0,2)]),(21,[(2,0,1)]),(23,[(2,0,2),(3,0,2)]),(30,[]),(23,[(1,0,3)]),(23,[(1,2,3)]),(23,[(2,2,3)]),(31,[]),(23,[(2,0,3)]),(18,[(1,0,4),(2,3,4)]),(18,[(3,0,4),(2,3,4)]),(18,[(2,3,4),(3,3,4),(1,5,6)]),(14,[(2,3,4),(1,1,5)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,6,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31,32,33,34,36,37,38,40,41,44,45,46,47,48,50,52,54,60,61,62,63],[0,1,2,3,5,7,8,9,10,11,23,35,39,42,43,49,51,53,55,56,57,58,59])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,64,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,68719476736,137438953472,274877906944,1099511627776,2199023255552,17592186044416,35184372088832,70368744177664,140737488355328,281474976710656,1125899906842624,4503599627370496,18014398509481984,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,2,4,8,32,128,256,512,1024,2048,8388608,34359738368,549755813888,4398046511104,8796093022208,562949953421312,2251799813685248,9007199254740992,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 109 109 8388607 41 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,1125900041060368,576460821022908416,35184376283136,18014400656965888,1099511758848,562950020530184,288230410511454208,17592188141568,9007200328482944,549755879424,281475010265092,144115205255727104,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,8796093022207]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,5,3,4,6,2,7,8,9,16,10,13,12,15,14],[17,20,23,19,21,11,24,28,18,22,26,29,27,30,31,25],[32,34,33,41,43,35,36,39,40,38,48,46,42,59,60,37],[45,47,49,56,65,44,52,55,53,54]]
def stop_d_4 := dS 66 [0x7c86158576885835c8615835728180d5858880d5832580d583b8257288a15858a88583258a583b8257f9615850420db8085]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 109 1 [0x2]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 11 = stop_d_4.length := by decide +kernel
def stop_d_5 := dS 711 [0xc851394367c8515846788558436c85158436715877d32615877d320867289b15846889b5843269b5843b826e0dc8785046c8785c9046728e851586e888558326e85583b82672840de810640de888032640de803b8267288ae81068ae88803268ae803b826880411d3260411d3b8267f9515846c86107a2668807a3266880b4d326e0dc860426c86aa1026c86c90426e0dc8604367c86481067286d3d1067648880366880c4d326c86481036728615857286158367615830866885832568858320866c9583208661581830866583b82528180d583267180d58326180d5832086180d5818326288a15832678a1583268a158320868a1581832672861058668805832660583b826c86104686604b8680867286e81066e88803266e803b8267da648106648880368664803b86867648e903673d6880326c8610a826c8610a83660a8b82086760a8b8266106bd326f7d6103267689158366fa15832661583ba267f9648106f9615832661581b326761583996610a86a086880d4d38326e0dc8043826c8c9043826e0dc8043836b3d0383b826c8104386860438b868086880420d32610420d180860420d3b826728e810386e888038326e80383b82688090d38326c898103826c89810383698038b82086798038b8269810386a086c85100926c851009365009b8208675009b826510096a086]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 11) (nx := stop_x_4) (dH stop_P 109 89 [0x77f2076f075f2a2a0071f070f06ff071f070f06ff071f070f06ff06ef054f077f2076f075f074f071f0e2d075f2076f0076f2073f070fd02d0e2072f06ff074f1a0d0303d01a00d071fd1a0d00d062f054f05df205af1e2054f05df2e206ef06ef02d20205af06df206dfd]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 102 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1426 [0x698880383208798c903832087981038182087981038183087289810381837798103818278b9803818327980383b82698038183b82798fa10383279810383ba277f91043827f99810383279810381b32779859103827985910382087981ab038327981038328c7710438b7d27104386a0860c98103832798103836a277981038f827981038f82087793d1038327751057e32788502ad432751067e32087c829510427c82951043729504b82087729504b8272951046a0878fd510432751086e4327751057d32751057d32087728510092772851009377510b093277510a09327285100920877510093087885009326885009320875c90093208751009182087510091830872851009183775100918278b50091832750093b8265009183b8275fa1009327510093ba27f951009327510091b32775951009275951009208751ab00932751009328c70c510093275100936a27751009f82751009f82087286b100932776b10093276b1009320876b1009183278850409327504093b827286100932776100932761009320876100918327193c10a43278829d504327c819510427c81951043719504b82087719504b8271951046a087a2e510432702e5104327286106c32776106c3276106c320876106c1832728191009327719100932719100932087191009183277610e4d327610bad32651b4e0432704d51a4e0437704d510437,0x76100bd327751a9d43277510ad43276aa8850327c86510427c865104376504b8208776504b8277651583276515832087651046a087610413d20877610423d277610b1d327610b1d320877610f1d327610f1d320877610c1d327610c1d183276107ad326614d0432d0d7610ead32675191d43275191d432087751a1d432751a1d4320872848d10383277c81043827738d103832710d4d38320877880438327ea880438327c81043826c8104382087c90438182087c81043836c810438327b3d1038183270438b8208670438b82604383b8b0d27710e1d3832710e1d3832087104387c208771043830d271043897d3277da104382772810438687104382b20878804383268710438186808745d1043832704383b826872810420d327710420d32710420d3208710420d1832728e810383277e81038327e8103832087e81038183277e90438327104c4383271c104383272a143832679880438327281090d383271090d3832087104383c7d2725d10438327761d103832761d1038183271007d438327a5d104383272c143832624d043832fb7728981038277289810383779810b3832779810a3832728981038208779810383087988803832]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 102) (nx := stop_x_5) (dH stop_P 109 351 [0x1b1e2a9a0e2a1a001a2a001a01a2a205af40a2db667a2a636639a26366ca660066050f209a9a66006626202084f02d2a2207ff076f22a2a2d2082f2d9b9a7a7a9a075f7a9a9a9bd200080f7a29b9b4e2a2207ef074f20e2a2073f227ad1e206a222a07af207ff2a07df079f2272d07cf205af07ef22024cd2a07bf078f223007cfd0d0d07afd30d00d11002077f2ab7ad09a09b20110e0076f075f014e058f6a2206ad074fd0073f6a6a073fd2e05ef6a220d6a6a1e06a29a9a1e2a2072f29a9a1e2a0e205af072f06a00dda02071f7a070f206ff206ef206df0a220071f070f01006a058f6a6a0dad06ffd006efdada06efd6a05ef6a6a0ddada1e0da06df0da00d8610686a006a2da058f2da05ef861068da00da025542540a301006a6a006a106a006a220023e06600]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1409 [0x327648102b327286481036877648103687648103680876481018368776e904327648e90326288a10432778a1043278a104320878a104183276104c432761c10432762a14326761022d32761022d320876798804327658d10323b764810323b76487b03267610d1d327610d1d183274b6105ad32761043c7d2725d61043274b6481032761007d43276a5d10432762c14326624d0432fb72861002d32761002d32087728610a827728610a83776102bd32776107bd3277610ba83277610aa832728610a820877610a8308773d610320876104bd320876880a83266880a8320876c90a832087610a8182087610a818308728610a818377610a818278b60a81832760a83b82660a8183b827741d61032741d61032087761012d32761012d320877648891037689158326648fa103276fa10a8327648103ba27610a83ba277f961042776c3d10327f964810327648101b3277648103997615832996f9610a8327610a81b327659158326765910a82765910a8208761ab0a8327610a8328c776104b7d2776107af82761046a0866104ad32661583f82676a3d103276106ad3260c610a8327610a836a277610a8f827610a8f820877610f4d32761048bd2087761049bd2776191d43276191d432087761a1d432761a1d43208776154d43276154d41832776194d43276194d418327601e0432e7d71dd6104327761b9d4327761f9d4327,0x88d14d504327286101bd3277c8610427286107a3277286107a2776103bd3276100a7a3276181d07a327761a9d43277610ad43276107a3208776aa10327610b4d320876aaea103276105bd320877688043276aa8803266ea8804327c8610426c8610420876aa101820876c904182087c8610436c861043276aa10183276108ad18327604b820867604b8266043b8b0d27728648106728648103776d3d10327764810308764888032664888032087648c9032087610c4d320876481018308764803b8266105c3ec2776481393276481393208728615832676158326615832086615818326180d583258a15832528610583277610583276105832087610581832776481583276481583208761585c32661583ec267648781037648781030876481bb0327648103eb2761047c20877610430d2728610dc3277610dc327610dc32087610dc18327610497d3277da610427728610468761042b208768804326876104186808745d61043276043b82687286e81032776e8103276e810320876e81018327da64810]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 102) (nx := stop_x_5) (dH stop_P 133 761 [0xf60b2f22096f1e20acf09ef2054f054f042f042fd60b1f0abf20c0aaf26d0cd20a9f0e2095f5e20a8f09df205df05dfdcdc229c052f2604efac0aff20aef220a7f0a3f22ac21a001e266336d2d0adf208cf086f220a6f0a2fac0adf221a003022663360adf9c0e2d20a9f0301add2020d02236360a5f0a1f0e2d229c201a01e2020d22036360a4f0a0fdddd332e01e1a9e8366be02e800dddd5e003ee6062e009ff03ef3003d2c303003030303d0db03030d040f2ac269c229c9cac33e1a032e604e1a69c9cac0e25e1a3e64e1a62ba2306aa37a601a6a21a361866a6a666a2097f09af2062f09cf099f2096f272054fdad205af09bf22024cd098f2095f205dfda09af2d9c3068d086ac0d2097f033003efd094f2c3838dbadb2bad040f094f2050fd2882e23e800361063da00da3662231a1e3662262ab3e80e20e020088003666a03368826631a300050f2050f666a6a62092f091f030100093f0306a5b0e22ebcd6a005b6ad090fd008ff6a6a08ffd20e6a22ebc0d29c08df2008efacdd202208cfd2002e22e008bf208af20e00e26604e6d0e2d6a089f26262089f088f62087fd2086f600d22dd23e00e21e023e6006a22002004e22e00e202e62e06a6a2caca2ca1e2085fcaca2e205af2a2a205af33001e63e25e02e21e02e601e6266000e2330085f006a6a00d230026263662263662203666a360ca6260362366236,0xb4f220bbf2d31e0368667a0baf6caaaaa01a01a0b9f0db1e06a6a60b2f2dcaca22093fd2aca093f1e209cf2092f2a2a2d0b7f220b6f2dcadca7aca7a091f9a9acad0b0f7a266ca66a7a22eca3e209bf2090f2a2a2e208ff2a2a20e7a0e20aff09ff205bf05bf0e20b3f2d0aef0b0fd0e20b2f0ad]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1413 [0xe81018327288ae81032778ae8103278ae810320878ae81018327728e851047e888504327e85043b8277da485104748885043687485043b8687da51394327513942b3272851394368775139436875139436808751394183687748e950437e95394326883a043263a043b8262810411d327710411d32710411d3208710411d183271c885043271c5c904327c851d80437e82a513262a5101d3262ae9543262a570d43262a60d143262a3a143262a5145e0437ddd2a5104372a51043d8e7ffd2a510437282a51043772a5104372a510430872a5104183700d5104eb271c51043275104c432751bb04c0d272a51432651394323b78850490d32757b3943264b513943272c51c9d4327b8d2c5143272c51c9d04276cd2c5104272c510424be7b8d2c51042798510a7a32798aa885032788504aad327c898510427c89851043798504b82087798504b82772898485107984888503279848503b827bed5104327510497e32773d88504327c85104a827c85104a837504a8b820877504a8b82751046bd327f7d510432778951584375fa13943275fa1584327513943ba27515843ba277f94851047f951394327513941b327f951584327515841b3277515843997510b5e43277f97851047798d5104379851046a0875104a86a087510a5e432750e510432788d5d504327d5d5c904327c849510437f1e51043275165e043277a8d510437,0x7c84851047728d3d51047748885043788504c4d327c848510437513925e43277285139437513905e43277513943087c0e51394327885394326885394320875c93943208751394183087513943f9e2753943b826772d513942772d513942087589d39432672d589d39432775139415d275139415d208772d514315d2772851584672851584377515843087885584326885584320875c9584320875158418308755843b8267c5d1584327c5d15843208715877d325289b158432779b15843279b1584320879b15841832772851058478850584327505843b827289b10432779b1043279b104320879b10418327510c5e432740e510432778db5d504327c8d510430878850a4d43277c878510477281c51047778885043788504c43275c904c4327c87851046c8785104087785c904180875104c418087c87851043778504b8086510487e3275155e043275139bb4327513943eb27885047c267851047c087778510430d7c85104686504b868086728e85106e88850326e8503b82628e851583277e85158327e8515832087e85158183272840de810327740de81032740de8103208740d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 102) (nx := stop_x_5) (dH stop_P 188 358 [0xb4f0d1f20b3f0b2f0d0f0b1f0b0f0d2f0cff12260d2f1e82e6a2262d10e26a6a0e26a6a0e2772266a6a10c7f20aff21e2a0ccf0e2d0aef0cff20d0f0adf00d0f20c6f20acf21e2a0cbfd0abf020aafd20a9f220c5f20a8f21e2a0caf2a0cef2a00cdf2add2a5e60dee00ccf0a3fd0a2f1a0d00a1f0d0a0f5209ff2a5209ef2ada5209df2ada10da00da1e2522d20c8f2d2e04ff2204ff0e2521e6a556a2551e21e509cf07ff4e5044f044f3e52255225509bf07ef20c7f0c4f0c1f5e520c6f0c3f0c0f5520c5f0c2f0bff0c7f0a3fd0a2f1a0d00a1f0d0a0f0c4fd30d00d0c1f0a3fd0a2f1a068d0860a1f0d0a0f209af07af2a2a2099f079f2a2ada2098f078f2a2ada097f2096f6a2095f0a6a0e18186a776a094f771e2da0bef55da0bdf10d00d541e80e200e70331006a6a006a10077f77220404076f25075f54074f25073f0e5093f092f091f090f08ff08ef08df208cf208bf1e208af089f0bcf20bcf088f02087fd2086f0072f40a40a085f5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 208 [0xc851047a27c8510b0427c85100a427c83c51042709d510a4327e2e10432087ea510b4327ea5199d432751db0a4327885047a32788500a43278850b4d432788504d4d327eddc850426e0dc850426c8aa510427c8ea510427c851db0427c88850426ea885041827c85c90426c8bc510427e0dc850436c85104268bc850426c8504b826b3d5043b827]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 102) (nx := stop_x_5) (dH stop_P 211 75 [0xbbf242506cf4da00baf40b9f2ada084f25220e0a7e540c9f50b8f083f440b7f5242525222e540c8f50b6f082f2e540b5f081f442522552522550e25221e5080f2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 567 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1543 [0x1009183208728195104208728195104308719510b43208719510a432087193c1043208762e510432087b2e51043208281951042080871951043080888195043278819504320808195c90432080819bc10432080829d510432080872e51043208081951041820808195104183080828195104183087195104182088b19504183208195043b82719504183b8208195fa10432081951043ba208f919510432081951041b320875919510420859195104208081951ab043208195104328c080c195104320819510436a2087195104f8208195104f820808281949104320871949104320819491043208081949104183208286191043208761910432086191043208086191041832087f5d51043208f5d51043208080fd5103263a1043264910432ebd7706d5104320806d5104320808d2e51043275104328be75104339e27510432aae76dd51043275104349e2712e5104327510432abe7286b5104320876b510432086b51043208086b51041832082851046c3208751046c320851046c32080851046c1832086106c3262829191043208729191043208291910432080829191041832081910093267682d10432084dd510432751043e8e2775104e4d3208dcd51043275104bad327610e4d326751c6d04320851c6d0418320804d51043604d510432751043fbd6510432fbd7d0e5104265104e9e26751017d4320851017d4183208,0x87985910383271ab043832710438328c70c104383271043836a27710438f8277104383f820810438f820879810383f827710d104383208710cb438320893d1038326728295104208728295104308729510b43208729510a4320874fd5104320879fd51043208282951042080872951043080829885043272988504320808295c9043208085102ad43208085fd51043208082951041820808295104183080828295104183087295104182088b29504183208295043b82729504183b8208295fa10432082951043ba208f929510432082951041b320872959510420829595104208082951ab043208295104328c080c295104320829510436a2087295104f8208295104f82080828629104320876291043208629104320808629104183208751037d4320851037d4320808510f6e326765d5104320865d510432080851057d326bfd51043275104321ce7510433ae275104329ae751017e3263dd510432751043a8e2751096e43275104321be751047e3262829510e2d3208729510e2d320829510e2d32080829510e2d18320828ac510432087ac51043208ac5104320808ac5104183208285100932775100932751009320875100918327895100932751009329975951009327510093f8276b1009326285104093208751040932085104093208085104091832086100932628295100932087295100932082951009320808295,0x759104382759104382]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 567) (nx := stop_x_6) (dH stop_P 109 1825 [0x25525441e6a22a0eda0a40a4042fda081f44da06c070407da700e4d0dada70d07ef25d54007df007076c07dfddc1edadcdadadc2a25521e6c5441e6a22a0eda0d50a0a501016c010140a10016c01016e01016c01010110100107cf06c01010140a40a1e0d0440a1e5103bda01b50da1052079f210018a078f8a361010011363da00101aa077f31aa0da01022076f2207af22007bf1e504ee01e3a13ee601e54e830bee008ee3a3e83e03011e8d20d550e80e0144336639e05e563639e02e805e43e33e12e405e35e43e33e13e45e3441e0803e436639e05e463637e02e8055331e71e31104401e31e104401e15e53e33e1455e75e3048f1881047f361010188663da001046f84410da04bf81822079f30038a078f300310100306a6a001aa077f030306a2076fdddd01e30eee002ee16e0075f4074f41003da030073f40da072f4dddd5e307ee0be18e02071f0a3602100144002e603e40e639e05e40e636e0444e03e248a071f200536046602e5603e531132e02e50054e054456613134e04e22e0070f600e2dca21e0d02ee02b4e02b2b5e00bee10006df5548c41005d004255450a0a00441e3de07e19e0d04ff04ff21e38e022d04ff21e35e02e10e054451e39e01e55e36e01e10032f4e0032f032f8e08e19e07e55e36e0152e0032f032f5e5001e18e35e0055f6e07e19e0de93e01e45e307ee0be1008e100110010104,0x8ef0a400d208df0a4086f20330085f8a3610033063da03030084faa0da3030083f220abf0acf201e55e607ee0be19e08a0aafd20daa0a9f2dd25e607ee0be1be0551e304401e31001044010015e51e30104454040503e35e463639e04e105e463639e04e101e41e6443307ee0be15e03e4333e41e310010e4010015e41e301010e403e35500344336637e00e12e05e563637e04e101e55e607ee0be19e0048f0330047f10033dada03030046f0da303004bf048f0330047f10033dada03030046f0da303004bf0a8f0a7f0a4f09df08cf048f048f075f04bf09df046f0a4f833810010dada01001dd0a3f09cf094f08ef08bf047f047f074f046f0a3f04bf09cf833811d0e0d10dada010010a3f047f0a4f048fdd09ff09ef38380101ddda0da0d0093f08df010108af046f046f073f09df09cfdd048fd047fd38380101da0d0ddda00101089f04bf04bf072f0e01eda0e60664e0ddadda1e60e00eda3e0ddadad1e63e00eda1e0da2e60e0dd00da00dada660e0ddadda3e60e05edaddaddd3e64e01eda2e603e62e0dddd31e82e35e109e600e309e105e102086f048f833436638a085f047f833836631034386363d0aa084f046f383863630d2083f04bfdddd31e82e35e109e600e30de10be102075f03308a074f10033dada03030aa073f0da30302072f05bf25080f5407ff5013511082f00e51d051010e042fda2e6a2a,0x2a20bff26e2a1e27a0e07a0e2000e7a1e2a2000bef22009b2e2a9b1e2a0e2dd0e06a6a006a6a0e00bdf6a0bcf6a2e04e6a660e01e6127a2e2a2d0e20022aa0e2a00236631002e2a4e20aa7a7a3e2a26362a2a20101d28b4e21eab0e2a9a9a2a20b9f21e2a0e2008a1e2a366310015e20baf29a228a0200e2a026362a2a201010b8f4e28b8b1e24c2a2a0e24c2e2a20b7f23e2a0e20c9a9a2d002207a9a7a7a4c209a22009a0e2d4e2a2000b6f20e9a4e2a0e2ab6ad6adddce01e6a3e04e60e066020210010b5f8a70072d9b2de00dee69e02e2520a8f0b1f547a0a7f0b0f0a6f0310a5f51508ad3020a4f07a0a3fdada042f6a0eda255254451c2dada0a2f088fda22a0eda40a0a400b3f44da1c0a1fda059f440ab0a0f0d059fda03aadd0aff209ffd7a09ef209df00aef209cf050a0a2209bfda0aefddadc6a0eda2552eda5445051f2dada09af087fda22a0eda0d50a0a22099f7a098f303dada3030ab097f0a404df096f033dada3037a7a095f2094f0e02093f02092f303dada30322091f2090f03300adf0da3032208ff0a22]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1513 [0x432651043bbd27510432cbd75154d43265194d43265104cad327510432e7d7281c2d043832082810d2d438320872810438277281043837728104383208710b043832087100a43832087181d04383208281043820877104383087710438320808ea104383208081db043832080888043832688043832087c90438320871043818208710438183087104381832080828104381837710438182731d1043818320810438183b0d2088b04381832704383b8260438183b82777810438320878104383208081bb0438327104383eb2710e1d3832669281043832086971043832086910438320808691043818320869781438327104387c32710438330d27da10438327104382b32728104383268087104383268081043832680808104381832680810420d326e81038326e9043832671d8043832081d804383208081d84383268700d10438327104383c0d272879104383208791043832080810cc43832710438323b71090d383267b043832674a1043832084a104381832084a79143832710438332d27104383252d74b10438327104383a0d277104383a920810438183a920861d1038326281d9043832081d904383208081d94383a92750d104383271043832fb7289810383277981038327981038320879810381832778910438320898891038327fa10438327104383ba27f910438327104381b32771043832990898103832997,0x610432cbd76154d43266194d43262883d6104320883d61043208086104cad327610432e7d728ac610432087ac61043208ac6104320808ac6104183208286b6104320876b610432086b61043208086b6104183208708d61043208610418e327610432eae7610408e3276104358e2761b9d432661f9d432628656d10432087286510420872865104308765107a3208763c1043208718d51043208286510420808765104308086aa51032080868850432768850432080865c9043208086bc10432080828d5104320808651041820808651041830808286510418308765104182088b650418320865043b8276504183b820863d61041832087648510320864851032080865158326286510a8320876510a832086510a83208086510a818320865fa1043208651043ba208f9651043208651041b320876595104208659510420808651ab04320865104328c080c6510432086510436a208765104f820865104f820808b92861043208b9761043208b96104320808b96104183208610413d3276104323d27610b1d326764910432086491043208086f0d1043276104342d27610f1d32675b610432085b61041832086104305d2761043233d7610c1d3262869a104320869a1043208086e5d104327610432d0d7610fad326751d5104320851d51043208085191d432651a1d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 567) (nx := stop_x_6) (dH stop_P 192 2289 [0x24c0ddddd00ee83011dee0dddd01ee016ee60067e02d9b201ee818ee0dd20113e011d0302e31e0221e33e1223308aaa07e31001022008aaa0e2be3110102e1202022337a20def04df20d7f7ad00d8faa0ddfab9b7a21e80032aa11e03663de021aa0e7abe8de0d7ad7a01ee61dee027a9b201ee818ee00dbf06a0dcf110016e00d6f02e9a08a029e31e1010113e20331108a029a9a04ee36e5b339a9a1e89e02338a1e036635e01e9a18a327e8be09a0daf8ad9ad0d9f209b9ad9ad01ee00fee6de0dd6a0111e011d033e07a21e32e10e2331102aa05e31001e201120aa0e7a9e3110102e18bd5e5b330d4f0d3f0d0f0c9f5e048f22bb0c9faa0d0f1e048f100106a6a01881dd0cff0c8f1e047f0bff0b7f1e047f8a8aaa0cffbb0c8f1e047f11d0e0d106a6a018810cff8a0d0fcbdd0cbf0caf5e046f0101046f046fdd6a06a0d00bef0b6f046f046f8181046f046faaaa0c9f0c8fddcbd8ad1e04bf010104bf04bf6a0d0dd6a004bf04bf818104bf04bf3e2abab2e01e6a4e00c4f6a0c3f6a0e04e6a660e03e61220e056f2bd7a0e8b0c08aaa00e9b007a36631001022008aaa0e25e9a63639a2b0101dabab0e8b20e9a8b8b29a9a8babab8b8bab0c2f9a9a2b0c1f04df20e9a2004e9a3663100102207a9b2000e209b07a636305cf2b01010c0f7a8b4c7a7a8b27a7a3e8b4cd7a202200200d6a6ad8e01e6a1e06a5e60e06,0x62210d0e204df11e2a222a220f1f0d4f22e2a0e29a9a100f2d2a2a7a9a9a7a7a9a0d3f7a1e9a229a9a0fdf9a7a9a20fcf0d2f7a10d8a0d1f17a7a0e207a7a9a1e2a20d0f29a9a2a2aaaaa1e2a0e22e9a7a0cff7a9a9a7a0e9aaaaa0e7a9a9a29a7a102f0c29a0101f01aad9a9a06a72102f9a1e2a21e9a2e1c9a9a2042f1c1c26a0eff20dff9a9a6a042f2a2a6a20cef0e1c22e8b9a9a2042f9e8b29ad1e9a26e9a1c9a9a29acad9a9a6a0cdf1c09b9b220e9a0c1e9a0fef6e9a6ba6ba9aca07070ccfab8b0e9b0e9a7a2dd5e2a220eef0cbf22d1e20faf1e2a22d9a0e7a2e9a7a7a9a0caf7a0e9a0e7a9a9a27ad24cab9b9a1e2a20c9f0e20e9a204e2a20c8f0e20f9f1e2a27a028a0e276a01d1e200f8f0e27a27a7a0e2a00e262a2a207070c7f28b1e2a2e20f9f7ad9b21e8b6edc2a2a9b2a7a4e21e7a2dc2bdc26a0ecf21e8b7a9b9b7adc2a2a6a20c6f0e051f1e27a22022d7a3e2a1e22a2a226ad20c5f228a0f7f0e1f2200e2faa0f6f221e81e038aaa13e036639e018aaa0e2de8de02dd201ee61dee020edf04ef107a0f4f010101052f6a001010f5f9a206a0f3f7e32e00e0f037ad2002be31be5b08b7a20332002d9a06ee36e5b330f2f9a1e85e023323e036635e07a0f0f23329e8be00f1f2a0ebf0e7f0e204dfdd7ad1b0eaf0e6f9c9c0e3f0c30033001039ad0eef3b0e9f0e5faa03acd09babdd2a0e8f0e4f0e,0xd11af2ad9a2a0119f2a007072a50a0a62b119fd2a2a1ebc2dadc21e2b7acaca7a1edc2a6a6adadcda25521e2b54452a1ebcda220d2dadc22a50a0a57da5100e2a118f1b53a333aaa2a633a33a8a117f9a52add2a04ee03a3a003a3a003a3a003a3a5e000ee608e602a2a10011b1b3010100103bc001019a9a0bc01012a2a056f010131312b01019a2bab313140a9a100113312b010105cf31312a002a02a01013136632b01012a3132a2a3610011331116f6632b01012a24c313140a2a20c40a0d2a2ab40a0e2a26b36137a114f8a113f8a01316dbdbda6313101115fcaaa112faa6da7b2a2a7a7ad2332112a2a63636e702b7a702e3a12302dca112a2a63636e701e10e2add2a0e6332e67e1000ee60bee1111f5363b6dbdb261b110f5223a7a1e738aaa01136634e703a2e108aaa0e20e3adb63639e72e3a12dd21e6ea2e67e1000ee60dee110ff5366b6da1b10ef51eca08a30e262e238e700e1220e138a02caca3a3a2e2c3a3a2c9e72e3a1cadcad1e6d0e6337e1000ee60bee19a43b63da67b9a47a0e21e132aa3362e21003e24e120aa0e7a3a3a2edb3a3adb3e12bd2e701e10e9a7a9a7a1e6d2e67e1000ee60bee110af108fdb262c109f107f2dd25e37e19e603ee37e12dd24e6307ee0be1be05e42e631e1be65e43e61e1be61e45e37e19e603ee33e15e44e6307ee0be19e0551134432e631e19e65e53e61e145be,0x1138a32caca662e2c0e60e2c2e1be61cadcad66e38e1ae600ee37e1cadcad61e81e635e10de609e106e109adb63da603ef9a7a21132aa361e22e63232e19e60e123aa0e7a662edb0e60edb3e12bdae61086f0330085f3610033663da03030084f0da3030083f048f079f1881047f078f361813188663da631046f8181077f6da04bf8181076f2071f122f121f36621059f059f0e17acaca261e22e63232e1be610e27aca20e63032661e23e134e21e624e6127aca20e67a2e633e12b0e62b0e60e2b6e612dca20e6059f3e62e1be612dca266e301ee12b4e62b2b6602ee37e12dca261e81e635e10de609e106e102a400e2a05bf05bf2a2511cf7aca9a5411bf1b533a663a56d2c2c3a051dd6132a09a011df663a63a39a0e42a2abcbc2da042f2042fcacada0e042f1c2a6a6ada042fda0e2b2255254452a1ebcda2240a0a4d1c042fcacada9a0054f44da6ba2b07079a059f4463adbda709a0e4da6163]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1476 [0x781032761bb0432761043eb2769286104320869761043208696104320808696104183208696781432761047c3276104330d27610dc326da610432761042b327286104326808761043268086104326808086104183268086e81032664810368664810326876e9043268a104326761d804320861d80432080861d8432687600d10432761043c0d2761022d3262867910432086791043208086487910327610cc43276104323b767b0432674a610432084a61041832084a679143276104332d2761043252d7610d1d3264b610432761043a0d27761043a92086104183a9208648103a9272861d904320861d90432080861d943a927650d104327610432fb761002d32628610a83277610a8327610a832087610a81832741d61032661012d32676891043208648891032768910a83276fa10432761043ba27f9610432761041b327761043299086c3d103266481032997610a8329977659104276591042087648591032765910a832761ab043276104328c70c6104327610436a2776104f827761043f82086104f82087648103f8276a3d10326610a83f8277610d1043208610f4d3267610cb4320864810cb32721d286104320821d76104320821d610432080821d610418320861048bd327610439bd27751d6104320851d61043208086104e7e3276104368e276191d432661a1d4326753d6104320853d610418320861043bbd27,0x70e51043275104329e275b510cc43208795104305d20830e51043233d087851043233d0875104c1d32085104c1d183208ccd510432751047ad327751d6d04320851d6d04183208a8d5104327510432ebe77510f6d43208510f6d4183208889a5043275c3e104327e99a504327d1e51043279a51043a0d2085e3e104327c1e510432788d510432d0d0878510432d0d0814d50432d0d7524e0432d0d714d9a504327fcd51043275104ead3275b3e1043275104327be72861c2d04320828610d2d43208286ed61043208728610427728610437728610432086107a32676107a3277610b04320876100a4320876181d043208718d610432082861042087761043087761043208086aa103266aa10320876ea10432080861db043208086880432668804320876c9043208728d610432080861041820876104183087610418320808286104183776104182731d61041832086104183b0d2088b604183276043b826604183b8278dd6104183208286481032776481032764810320876481018327648105c327648103ec2764813932661583256105832664815832676781043208678104320808648781036648]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 567) (nx := stop_x_6) (dH stop_P 297 3265 [0x20313105cf05cfd7a146f8a143f2622026622dca27e1a2b4e62b2b3e639e600dee6d22dd28383baba0e21e62ba0e2660d06e600d6a6ad002e5b009e6a1e06a4e600e213ef5e22a2a20e7a0e07a0e2660e7a2ca0e200213df266ca0e2ca2e22a2a221eba2664e2663881e21e60d0ae6dd03e6a006a6a013cf6a13bf6a08e6a0e60313127a2e2d226622aa2036631003e202a2a3131e20aa7a7a26263631e201022d2b4e21eab231312a2acaca0e2133f222a2a0e2668a3226622310010e2013311e2138f2ca228a6260e26263632301022132f3e22b2b1e24c0e24c31312a2a24c4e2131f4e20c2a2a20ccaca2d2d002207aca135f0e7a4c2626ca2266ca0e2d2caca2e2002130f0eca5e2ab2a2a2ab3e21eba8383baba2e26622626d26e60d0ae62dca27e1a9e6d9e600bee66ad6addd0022002e5b7e01e6a3e07e6028a12ff360210022dca201e302ee02b4e02b2b0010ee3670071e285b85b88660e30e633e60e06e60003ef2a040f36137a12df113f31366dbdbda631313112efca112f6da03ef2a7ad23320e67a2e632e11e602b7a6e612332dca0e603ef3e62e19e61111f12cf12af36db6dbdb262c110f12bf129f2238aaa30e67a2e632e1be6138aaa0e20e6db3e62e1be612dd266e38e1ae600ee37e12dd261e81e635e10de609e108e1010ff128f126f36040f6da2c10ef127f125f1eca38a3261e22e63232e1be61,0xaa0e7a6d2e83dceba5e827aca2d6e807070707007001e2070208009ee808a171f31a16df76a16ef2170f1a310e80e00e1169f80e11eca08a821a20e3623e3ae704e30e188a02caca1a1a2e30e1a0e3be74e31cadcad61e32e67e1000ee609ee1caca16cf4eba1e02118a0e80e6d31001022013311eca18a122863630e0101000e20313100cad31acad0ca8d82332e81a1a4eba33e1a9e8002167fd1a3daa166f6a70e1a3d8102e1007a21a20e33e71182aa036221e34e700e34e120aa0e7a1a1a2e30e1a0e35e12bd5e74e30e1d7ad7a61e32e67e1000ee60bee1165f164f15ff156f223e03efbb156faa15ff3003100106a6a01331dd15ef155f151f14ff8a8a13ef131f1e2caa15efbb155f33d0e0d311d0e0d106a6a0133115ef8a15ffcbdd158f157f0d0303d3150f14ef0101aaaadd6a06a0d013df130f31311edb156f155fddcbd8ad2203030101226a0d0dd6a031311e040f2dd25e003ee65e033e003ff07e6022dd2002ee3003e202006ee3001e6014df1e262ababd2baba2e2620e614bf2149f23881e2660d000ee6222e01e6a4e014af6a148f8e6a6e6122d7a7ad2268aaa0e2366310010220056f056f313108aaa2e2dab63630101abdab2b2b2eca2b2b1eab2b2bab31319a9a2bab147fca145f04df04df141f229a9a2660e236631001022013317aca2660e2144f7a63630107a7a140f2b4c0e7a27a7a2b2b7a,0x3363636360b6e82e062e02dd27e1a9e6866d0e6d1e1a4e6be1ade62219cf151f8a31a179f21a319bf2017af150faa5ebace801ee1a05ee8322dd221e82e23319af8199f885e21e801e24e836360022d81e018aaa12e8667a7a310010e2020e0313118aaa0e200d86ca2e8301011e020202231310022196f18cf04ef31a187a197f8a195f0181a1a881052f6a78101198fcaaa194f276a192f2193f21e3033000e100e1178f817ad28820e1a4e3ae702b7a704e30e12802dca0e1a4e3be74e31dddd61e32e67e16001ee60bee1191fca186f83e021120036631001022013317a18ff211200185f863630e01010020205e8190f18af2184f2204df03ef17efdd7ad189f8a183f9c180f0c2c17df100331a100101cad18df1a3188faa182f01acd0caabdb17cfdd187f2181f224c0d040f17bfdddd030303034e61e0338e60003ff007ee60e00aeeba0e8334e1a6eba0b09ee833d88ddddd2e832317ff828863eba1e31a1a1e80b836365e8002dca2d6e807070707007002e2020207ee8007dddd61e82e65e10de609e108e108a177f31ad1a3daa176f27118223d810e83118873100e1221a0e33e788aaa03e34e700e32e108aaa0e20e1a4e3be74e312dd201e32e67e1000ee609ee17a04df216af7a1a3d016bfabca0e1a2eba28173f830e86688172f28631a1a002e1a4e83636007a2280012aa336632e0101e20e031310021,0x6a18ef2175fcaca6a1c6a6a15bf6a2ce2b22da054f2054fcacada042f042f1c0ebc6a0e2bcacad1eca2cadca1e1cca21b2f1cdcaca6a1c15af6caca22054fcacada9a9aca0c1eca1bffca6ca6ba6bacaba1b1fab0707ab159f2b1eca059fcaca69a9a6dbda6caca39a7a2dd0e2d1e218df2158f2d1e21baf222a2a22dca0e7aca7a7aca7a157f0eca0e7a9a9a27add21aff7a24cabca7a22156f222a2a7a214e2155f221b9f222a2a27a11e7a0e276a02d10e201b8f0e27a27a7a4e207022154f26059f62a2a2b4e21b9f7adca22b227a1aef1e051f22e2b1e7a226a18bf21e2b7acaca7a051f6a6a153f6a22da05df21e2b7acaca7a0edc0ebc6a0e27a22622d7a7e26ad22152f2da05df22a2a6da2132a1b7f21b6f0e2184f3e21aaf1a4f203ef03ef7b7b22aa23885e266336d2d1b4f219cf183f14df143f228a8a1acf151f1a9f1a3f1a0f2c2c1b1baa1b4f2238836226aaaad63361b4f8a0e2d21aff838319bf182fdd2626d6228ad8aaaaa1abf150f1a8f1a2f19ff3636dbdb3b3b0e2d228a22181f8381e2626dae21a7f1a1f2040f040f36366b6b228a8aaa31e1a83833e68a0e61adf61adf0e619ef1aae68a8aaa0e21e1a83833e6aa61adf6d2e619df1a8e62dd26e1a38e6333e603ff1a0dee6dddd01a01a01a01a14cf0142f013ff0136f2e086868686d800d1e60dddd01e1a3e01a1a001a1a001a1a001a1a06ee,0x17e01e10011012531344020a303074101148a10ff36633663633664210ef3e634431e610010e644550154e634433e6010164e20e60110df1e61d5f5410100110254010104d2331e71e31104401e31e104401e15e5ae31455e7331e12e31001100101100454544dada9a3e5259a29a59a55e43e10e0336635e00e15e0407700e572e871e0441e02e10101e10e0336639e01e120a31377447747701100e43366310011e41e79a773e479a10010e43366310010e411001101d4f012015e5057f552d5572550e710cf9a07e5656ba1e7457e79a0e744779a0e5747279a2e746e51e63e51e610010e60150e01e7a6653323e6010164e20e60110bf1e69a9a331e71150021e31e104401e31e15e53e39e7331e12e322d2102204df1222a2131b7f2e2190f2165f062f062f2a2a1e2caca21d0f1c2f2d0e7aca7a164f7aca9a9acaca1e7a1befca7aca21b6f7a21d1f1bdfd8a1caf7a1e63ae1a01aee6d0e7a8a7a7a162f7a139f1b1b1caf0e7a0e8a1a7a1cef1a67a1cdf662c2c6161f8ad31a7a108a162f160f8d17a7a1e2d07a7a120fdd2c67a13ca2ca1e215ffcaca2a2aaaaa223eca7a7a15ef1eca9a9aaaaa2e7a2ca7a1c9f8a1b4f7a1c5f0c2aadca1c9faa1bcf5e1a9e639e600bee6cad1eca1c0fca1c7fcaca1a1c4f1eca61eca2eaa15dfddbcaca69acad8ca01c3f0115dfaa1a3caca0aad6a721c5fca21b3f3e1ccaca22,0x1e00e101e11e036635e05e11e063634e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1527 [0x5104f8270c985104320898510436a2087985104f8208985104f8208080c5104a832085104a836a20875104a8f82085104a8f820808759d51043208b1e5104327510432bbe75dd51043275104309e2775104f4d3208739d510432085104398e27510432bae7793d51043208749d51043208b988504327b95043b827b97785104308b978510430808b9e9504327b957b04327efd5104327510431ae27e0e51043275104389e27510413d2087b95043a9e277510423d2775104b1d32085104b1d32080875164d0432085164d043208085164d4326877510e6d43208510e6d432080872849510430875a3e104320874951043080888495043278849504320808495c904320808d5d51043208084951041830808495043b82777849510430878495104308084951bb0432084951043eb208da49510432084951042b3208284951043680874951043680849510436808084951041836808e949504327495104323b084957b043275d3e1043274b4951043208a1e5104327495fa10432084951043ba208f949510432084951041b32085f3e10432791e510432728f0d51042778f0d51043208f0d5104f82751041842d27785104342d208f0d5104342d20875104f1d32085104f1d3208082871d51043208771d5104320871d510432080871d51041832087871d51432728510f2d432087510f2d43208510f2d4320808510f2d4183208,0x5158432997510427e3277f3d51043208f3d510418320875174d0432085174d04183208f978510432087851041b320877851043990869f3d514327e8510329975174d4326873a10432997f951d804320851d8041b320851006e432790e510432750d510439975104399fb7f998510432089851041b3208f95104a832085104a81b3208769d510432085951394327595158432711e51043275164e0432741e5104327f0e5104327e859510327593a1043275154e0432751066e432759510423b74b5951042779859510420898595104208087595104a8208595104a820808751ab04279851ab04320851ab04a8320851ab042087985104328c085104a8328c08ecd51043275104b7e32778579d1432731e5104327510432cbe7acd510432751056e432751d81ad432722e51043275104329be7751046a2775104b7d27751047af82087510b04f820875100a4f820873c5104f820851046a08651046a20875104ad43275105c4f827513943f827515843f82751043c9e277a3d5104320851046ad3275104320be75175e0432751bb04f8275104379e2751047cf82751043b9e27e85103f8273a1043f82710e510432700d5104f8277e3d51043208e3d510418320869e3d514327510f5e43275104323be775144d0432085144d041832085144d43268798d5104327510432fbe75104f823b74b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 567) (nx := stop_x_6) (dH stop_P 470 2285 [0x44336631e104400e108e563631e1452e705e1a442eba03e436639e05e463636e0442e01e212ff300336042a041003303e400e263634e7440e74770100e2775e42e5b501013e401015b5b0b5f3668861010012a521eda2a3e5252a22a52a56e2a523eda2a7e5252a22a52a52210e2a012a2a0e01e702e54470e84e74e01e700e54470e874e00e70e01e12e00e133663de01e163638e05e10552772a400401103663100104411004e50101636301015577041e57754e72a770e51e2a2e545411115f2a5577270e5772a4e5447272a2e74e2a50e2a5114f2a1e5118a113fdb665166407a52a661aa112f505d110d44052a000e10e0101e310e0110e01e10100101012a05451d8f421ebc1e2a22a2ada225441e21ebc253e241daf021d9f2dd04d5422bcbc1e2a22a2ada3e29520e42e21ebc2521b209a1519a111b4415411331150a313222a5101b101db0bc09a0bc2a0a0a01e70772e054470e84e73e01001e70772e054470e874e00e75e00e1336635e00e13e012e00e12e01e136638e055442254400a5541002254010227720440011036631004e20102e21e70440100136631001044110010e252522553e211522050d6e277112277447700227721e4220a220e412e2d443e28a111f36633663639a226226aa110f20451b1b5410100106a6a001019a5406a220a0a1e11e01e300e1051001510011001010bcbc0501010bc5,0x236631e10440105e5656363531e1540403e523e122e1a5e292e20a20e2a0e405e50e90e0a550a13af0bbf50a45e540a0a139f0a0a4040a0a990a0a448c1e42e21e4255221def1ddf244e044f441e044f2e41e044f2e425522138f116f0baf2a22a0adf2a07cf440e044f448c8c45e255240e044f4e240e2440a255220e2a2634436e6201012e60137f7e622664466004e266224e63e23e65e72e22e676e63e23e64e03e22e63e0136f64e03e25e60100e266041e260e26e6135f2266220e63444e22e60101620e600120e601134f3e643433e60101422e6001010e20e014411e036631e04e22e02200441e03e200200220e03e50101636301015577041e57757701015b5b775500771a511000e5700e577577115b5b773e54e063633e02e51e00e50053e0ba0e03e55e02e51e002ee63e50eba5533e02e51e055e060e01e27722770440100336631001044110011e2113e2771122774477002277447007707004107048870e02032e0440e07001444e200224e81e00e86e0414163637e02e801dff5410100110254010104114000e30e21e3144e01e10d2331120e71e31104401e30e1002104401e15e53e33e1455e75e33e52e04e53eba2e0440443eba0e01e40044000b9f3618811def666a6a0b8f818140a0b7f40a0eba0d0b6fba440a133f30031ddf00306a6a40a132f40a131f00d40a130f9a541010019a2111e21e1,0xd22dd23e64e01e21e021e0142f62e01e62e42e601017e67006a6a77004107558c1005d004105540101041e0f54007704ff04ff003df2547440d2002700e30e0440e06e52e06e5be61141e0101e3147e501103e5ba5532e06e53e06054100154010221e00e433663004e40e0055f0e44eba2e0445b5b10010e4036634e41100155221127721122770022771001e51a500115e5115b5b0c1f1886a6a0c0f8441141f30030306a6a140f2a5041002a2a0221e726622664e23e60e70e20e60e20e0220022013ff62e01e23e60e00e20e0226626634435e610010e601002e243345e610013e601010021e022014411e036639e05522e5b400401103663100104411000e5007e52e00e5ae60e5002e50e0601e52eba30e00e50e00e522002241144e03663000e032f4e54eba3e04400110366301022774e201012e055000e5baba01e5004baba01e43e01e40bff1eba00befba413ef0e013df0e254e25222e400bdf21810300313cf420421e43e266a6a0bcf21810306a6a13bf2e2662660e5330e22e6100102e201124e653323e601017e63303df21e00e22e10105030e0100a0a331e71e31150021e31e104401e15e5655e323e121e3152e7032f032f3e5332e12e30e020e803e53660e2ce0511236637e081e0220e0578701e7010e2115]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1537 [0x1032dbd753e104326755d5104320855d5104320808ded51043275104322ce7510435ae275104328ae72dd51043275104378e275104a7e327510432fae72892d51043208792d5104320892d510432080892d51041832087285104a82087285104a8308751042bd3208751047bd32087510b4a832087510a4a83208285104a82080875104a83080873d510432080851044bd32080888504a832788504a83208085c904a83208085104a818208085104a81830808285104a81830875104a8182088b504a8183208504a83b827504a8183b8208741d5104320841d5104320808e851032683e1043267510412d3208510412d320808510438e327510432dae75104348e27510432cae77dd5104327510436ae275ed51043275104323ce72898510a83208798510a8320898510a832080898510a818320828a2d510432087a2d51043208a2d5104320808a2d51041832087488951043088951394327895158432721e5104327778895104308e889510327893a10432751e510432750d895104378951043fb751046e4327485fa1043208785fa10432085fa1d8043208985fa10432085fa104a83208510418ba274851043ba2087851043ba20851d8043ba2089851043ba2085104a83ba208785a6d14327795a6d1432751d827d432751d927d43277f95104277c3d51043208f948510432084851041b32087485104399085139432997,0xb74857b0432757b04321a76957b0432757bd80432757b0cc432757b04323b72826d5104320826d51043208084a510cc43208795104332d2087851043252d0875104d1d32085104d1d183208766d5104320866d51041832084b51045ad32084b43e5104320851043a0d271fd51032693e1043264b510432751043c7d2725d51043274b4851043208510e6e4327513943a927510432ae27761d5104320861d51041832085a51043a0d208510447d3a9208510430ae274b51d804320800e5104327776d5104320876d510418320851007d4327a5d5104327885d90432751043c8e2780e5104327e95d9043272c5143262c51042651d9043a0d2082c510432750d51043a9208510432fb778510432fb0824d50432fb7534e0432fb724d5d90432750d5104327510cc43275104323b728510402d3208510402d3208085104332d2751043252d72885d5104320885d51043208087289851042087289851043087985107a3208798510b43208798510a4320879ed510432087ced51043208289851042080879851043080898aa51032080898885043279888504320808985c9043208085104aad320808aed51043208089851041820808985104183080828985104183087985104182088b98504183208985043b82798504183b82082898485103208798485103208984851032080898485101832087510467d3208510467d320808485,0x5b6d04323]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 567) (nx := stop_x_6) (dH stop_P 485 1876 [0xb15cf25525446e6a2ada2a6a15bf6abc6a6a0a40a4d446a15af00405b6a159fd1f0f158fd157f156f01eff155f000a02154f6a1effd2552e6a5446e6a2ada2a6a153f6abc6a6a0d20a0a2152f2151f9c1edf20150f1eefac1e55e022ee601e55e607ee0be19e014ffdd2014ef520034433e63e08e605e53e63e08e605e41e301012e403e35e41e301013e43e3446600603e41e69e05e43e63e06e60521e304401e31001044010015e51e30104454040503e344301006a6a0406a4100110101006a6a001010106a0102214df21ecf0a772e20e674e61ebf21e9f21e60e70e20e61d2660e03e20e60014cf66e01eaf21e8f21e60e00e22e64466445e600e431e610011e40e61001220a25503e52e03e50e00e5de603e50051e060e03e50eba30e00e54e0445eba4e00e4336634e00e42e0272277227750e212e211000e2010e01055000e54e5b771e51a1a10e51101100e4036632e744770e46e5b3e714bfdd544220544005400c4f8443300314af221e48c41e2522e42240e2440a2520e2a0e2149f5446dd0a42203df254400a5544220a46a0c3f844140a0306a6a40a148f2e0110105030e010331e0440e10200e30044001010e0522700e201e70e040270027440401e70e01e7f51e0f59a5147f0c2f22e42e2146f266462201e7f145f541e6f1e4f664522144f5454461e5f1e3fd2143f1e2f0e6d22d1e63e70e21e62773e6,0x7e34e01e101e11e01e3ae04000e572e81e72e07e41a553ce40010101010169f10d6f011e0d55d110031a1a30e4010011e3de07e19e0dddd1e35e02e1020a20a0a149491e301010110011001014e03e12e025529e3111e0115e0529500206e53e33e1455e75e30120115e5050f552050f52550e72a550e7168f0d5f09e52e5b53e7458e75b5b70e40e5746e6a0e75e52331e71e31104401e31e104401e15200144336632e03e22e05e563639e02e80167f366336636366a6a6166f5e43e33e12e405e35e43e33e13e45e310100dada00101011f8f0d4f251fcf0d3f541fbf531a1fff560d2f531a0510d1f8d155810d0f00cff01fef630e41f7f4e6a0cef6abc25525440e6a22da2a2a6a40a0a4d6a0cdf01fdf446a6ba6a0ccfba4461dba6a68d1faf0cbf25d0caf540c9f01f9f0c8f00c7f26ba66a1f9fd1f6f6e6a0c6f6abc2552e6a5440e6a22da2a2a6a0d0c5f20a0a21f8f0e5d538aad68a56d68521f4f21f5f263e35661a1a50e61e30e61e51a1e83636302ee72e6ce107e104efd26d052f52251e2144336631001044010015e56e84e53e85e43e63e1be65e43e63e1be6448544883e4366310010e4010015e43e801010e400100e22e54423e63e1be65e53e63e145de6048f1661047f3610166163da66161046f0da616104bf25165f1f2f54164f1f1f163f0162f3161f5305160f55115ff015ef01f3f015df306a5,0x5e51e8be02e800e21e82172f881e25440e2d720e027044070071e544e207022540400700e200e70707700e54470e80e70e04e71e05441e20e70e0772e02e5442e22e05e22e05e53e8de04e8010100dada00101011025255440120a20a0a07400e1171f36633663633664170f101001041001010206f16ff3550105e46363ae02201e45e020ee601e41e81e407ee0be15e03e41e0803e436639e07e4636301012e40010116ef0dcf3e416df0dbf5e4366310010e40100116cf206f061e8300361164e81a82e1a0eba40401e801012d82116e8154e75e30330161226e8010140400100e240daf36633636040d9f3636320a3635529300331e07e3be04e10e010334e01e12e05e35e02e101001041001014401100e4336638e405016bf0d8f01013e416af0d7f10010e4336634e40100150e40e5246e6a5da2a53e41e11e03e3be]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 1502 [0x7e8e950326e95001d326da570d04327570d042b327e8570d0326da60d10432760d1042b327e860d10326e960d0432660d70d04326283a10432773a1043273a104320873a1041832710411d326da3a1043273a1042b327e83a103263a1001d326e93a043263a70d04326283a5104320873a510432083a51043208083a510418320851d8d2d432772851d8043085104c432751d804c4320875104c43208751d804308081c51043271c51043208081c51d8043208885d804327885d8043208085c9d80432080851d804183080851d843b0d275d8043b827e851d83268751d801d326872a5143262a514326872a51d843272a51d84326808e95d8432687570dd843268760d1d84326873a1d84326872a510436da51d804320851d8042b32082851d80436808751d8043680851d804368080851d80418368082a5104327e95d8043277785104320878510432080877851d8043087851d8043080851bbd804320851d8043eb2082800d51042700d7851043208510418c0d27751d804320851d8043208087851043c0d20800d51043c0d2087510422d3208510422d320808697851432751d8432687775d5104320875d510432080879885043277951394327a0e510432751016e4327510cc43ca20851007e32673e10432658d5104323b08485104323b0851d804323b0863e5104323b0828510490d3208510490d3208085b6d0cc4327,0x4878510430808785105c432087851043ec2087851394327778510431a0878510431a08087851043262d08b0e510432743d78510432085195e043272851bb04274851bb043208510418eb274851043eb20851bb043eb20875104e1d32085104e1d320808716d5104320816d510432080869510a432769ea5143276988504327695043b827782a514327692a51432769782a514320869287851043086977851043086978510430808697851041830851047c20877851047c320869504399e277510430d27785104330d208285104dc320875104dc32085104dc3208085104dc18320828b2d510432087b2d51043208b2d5104320808b2d5104183208510497d3277da5104277285104687510b43268751042b208751db43268788504326875104186808745d51043275043b8268728e85103277e8510327e851032087e851018327e8515832640de8103268ae810326dae8510327e85102b32728e8510432087e851043208e85104320808e85104183208da51001d32751001d2b327513943686da48510432084851042b320828485104368087485104368084851043680808485104183680851394326875184d432687510437e3275134d432687510434ae2751e9d4326877e9504327e95041832748e9504327e9504321a75ae950432769e9504327e95042b32]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 567) (nx := stop_x_6) (dH stop_P 520 2237 [0x1001100dada0010101010da0101010110e0442202000e2054521df2204400110366355010122404017af0e2f010105542e25522179f0e1f044110033663100104401001221ff21ef055040e26a225442e25221e2a3e24d0d2d54410e00e57e26a3e29520e43e25221e2a20e5021cf01a9e8330321bf0300e31e0300e51e23531a3e20200e20010101010178f10e0f010e00e10050a0a531a1a3022010013e5d8800d0321af1e0219f00218f1e0217f0e80111e0330050a0a1e31e70e33e11e01a1a302732e700d02e200202e50e0d070e872e07701100d0300e30e00e30e50e0d010e810e01101e3de07e19e0dddd1e39e0541014511050a50a0a1212f510211f1010210f6a0120ff0a006adddd1e301100110010101014e03e1ae054451e3111e09e71e05441e21e71e07e220df22020cf4205520bf14420cf1120df44120ef42522553e210e2115225d04420df0e22e41e20a10e20e410e220cfd2022d440d40e1177f36633663636226176f2e30e020af00e100d0103310e01101010012a00101010e50e45545175f0dff7e525208f244da2a2a50e45c5c554331144771e328209f23e3181e7207f7866e1a0eba1e830038e1a0e81044010011e203301663e250104e20101529366331e55e65e00dee69e01e54e8507ee0be19e056174f3209f036173f8d010e010090def366336636363d00ddf550074471e8055ae082e0,0x3e5be0be8233f218af0e7f2a2a17ef36636336d9c189f0e6f9c1b17df3663306886636acacd0188f0e5f8446ac9a17cf636320d187f0e4f3630e2a17bf556e801e52e839e03e56e837e004ee83e12e86e76e31e16e37e1230f186f5422df0363363185f50a363622cf02184f522bf53d8a227f183f22af383aa8dba182f229f21a2bad181f0a3228f11d88ddddd687e321821e100226f87e7332e14e3116560e530e510110e050e7311e361162e81e55e8010140405e81e5651e355120e10053e730e12e361163e852e8054e840403e8114464e81212e80e7330e11e30e42227f5180f0e3f1e40e2050f050f2700770074000e22e43e2507070700e21e40544d0e251e8217ff883e25440e5d720e02770074005e54e20702250700e23e50e42e83e544700770071e400e707702e54470e80e70e07e5402ee807e50bee00aee81e01e520fee80aee02e51e81e0801e53e89e03e51e865be02e801e55e026ee60555e81e50036639e03e5be83e07e81e55e021ee61e01e511ee808ee02e55e65e017ee67e01e517ef223f1e531a5310010e5010013e517df222f1e531a1a31150e02e501006e51a5530101d1e501e5010117cf221f6e531a301055050d550010117bf220fddddde61118ee01e54e801e51e8539e03e52e837e04e801e5de00cee8ae0601e56e8303ee001ee89e01e50dee80aee02e54e8518ee069e01001100110,0x2241e23199f8a446d01e20f7f366336636362200f6f1010012a00101011e300801e588053e0800e30e0440554e6a55247f550e42e6a225da2a2a5e56e6a4e5441e6a225da2a2a582e01050a0a1e86e07e32e51e31e72e101e1001212f1245f211f06a6a00246f210f006a120ff5e51a511246f5d3e545411198f0f5fd010250a50a0a1e56e6a4e5441e6a3e72e5245f544197f0f4f1e51a1a1144110d55445542196f36633604ef195f3663186303052f6a6194f636336266a193f10100110033dada030300da100100e5400401106360e501012240400101192f0f3f230f5191f0f2f52e40055242f5233f551e25505bf52a55190f0f1f5e5244f3e51a530e51033151e730e10e31e54400e54418ff0f0f4e5103315731335e5241f5232f551c5222ff5220e56a22042f52a55225f50ebc18ef0eff71e543e5d5e51e20e5044f044f1e5243f1e518df0eef551e218cf0edf40041003366310010455405510015540e54eb7e5d55240f5231f55051f5222ef5220e56a5522dc52a55224f50ebc18bf0ecf242f1e5223ff23bf237f1e530032e5001a6886d5e59c23ef23af236f1e51a350e02e501a0056886e50303d1e501e50501a8686ac23df239f235f5e50301e5050d55001a053686223cf238f234fdddd10ee0ae6067e01a5f660dddd5e003ee6013ee600dddd5e84e602e88e6001a5f007ee61e01e55e81e57e04e86,0x2ba19bfaa2350d0e2d440e31000e311249f8248f81e3180e760e12231a221a2ba201a8854e8166330030660100104405e1a0e8166103300660100440408801013e2550551e2319afd056aa551e42]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 1493 [0x284851043087d3d5104320874851043080848885043274888504320808485c9043208085104c4d3208084851041830808485043b827285105c427510418ec275105c43ec20828513943277513943275139432087513941832772d5139432751394315d2728513904320875139043208513904320808513904183208748513943208485139432080851395c4327513943ec27285158432775158432751584320875158418327c5d15843269b1584326285105843208751058432085105843208085105841832089b104326748515843208485158432080851585c4327515843ec27736d5104320836d51043208085043d9e21a7735d51042772851041a75104a7d208788504321a75043b821a7795d5104320895d510432080875184d0432085184d04320808786d5104320886d51043208085a8850432778d51043262d08b5d5043262d7514e043262d75ab5d5043275115e43265126e4326285134d0432085134d04320808c8d5104327510432dbe728510a4d43208510a4d43208082846d5104320846d51043208085185e432651e5e432643d510d5e4320860e51043275104320ce77851c2d43277287851047728785104308781c5104320871c5104320877851043080878885043277888504320808785c9043208085104c4320808785104c4320878510418087785104183080831d78514327785043b827748785104308,0x2851041bd320828afd510432082848d5104320828c2e5104320828c85104277c85104272851047a320872851047a20828510b043208728510b04208751043bd320877fd51043208285100a432087285100a4208738d51043208792e510432085100a47a3208510b00a432085181d047a32085181d00a43208283c510432087283c5104208751040bd3208709d510432087510b6e432083c5100a4320851047a320808510b043208085100a43208083c51043208087aa510432085199d04320808510b4d4320808f2e51043208087ea51043208aaea510432085104d4d32080882e5104320808751db043208ea51db04320851045bd3208086fd5104320808788504327aa88504327ea88504327885db043277bc51043208eabc5104320888bc504327c8510426c851042087c851041827aa51041820808ea5104182080851db041820808885041820875c904182087bc51041820808c8510436c85104327aa5104183208ea510418320851db041832088850418327bc5104183208728510427510418208751048ad18320813e5104183208b3d510418320823e51041832088b504182087504b8208650418b820877504b8265043b8d7d2768d504183b82085d9d04183b820831d5043b8275043b8b0d2768d510418320851d9d0418320863d5043b82772848510477]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 567) (nx := stop_x_6) (dH stop_P 588 2224 [0x6ff9c0e2d226bf63630301a23dfacdd2020d02201a01a1a8fac117facac268f264f0e2d229c2636301a0223cf1e2020d22001a021a7f21e2a263f2add2a5e61dee0d69e0dddd5e816ee01a5f6ae0262f521a4f2a25ff50043003d59c1a3f1b25ef30033003010350303acd01a2f9a25df01a055030220d1a1f2a25cfdddd6363636307ee0be1be021a0f04efac2619ff9c052f221e9cac39e1a035e619ef7e1a9c9cac0e2de1a9e619df3e1a1616612a66161013e54669e2662250e61e252252e466550e252522ae53e22e541e24e55e2552252550e29e549e2552252551e201a1a2201a44053615d163d44152636166162266161440e541c1c5e5446a5257f5da2a2a3e50259f015e5656266d556a6560e050f1c1c07e53e60707458e6460e54662e5643e050f1e66e55e65e10fee67e11e55e65e00dee69e021e51051818101258f556a62d331150e71e311500506600e1055104401e16e55e39e75e39300330010303d016166dada66161011e45e65e10fee63e15e45e65e00dee69e010e7a2331120e71e311044006600e1002104401e16e55e33e1455e75e3003311443314e250e2a4e2255f251f2d45524df2054d40e2254f22254f0e256a0e2a6e25442e251e2a1e24d20253f24ff2252f224ef04dd2055dd1e2d2224cf1e2d24450e2d204ff5443e31155330e511e2d204ff2256a0e2a6e29520e43e251e2a219cf8a,0xf119f0f9f2a22a0aef2a07df400ee957e24544e25220a0a220a2a0e208c0a0a50a0a578c0a0a255450a0a53e0a52e6a5e0a5441e6a255da2a2a9e0a94545d0a0a0e2550a0a55222a0a2ada1b8f0f8f0a00410a0a040a0a255400a0a7744e2a5dada6e2a544520a2a22a0a2a0a551f8f21b7f22a3e2271f262f0e2a4e2287f2d1b6f45282f270f5284fd1b5f40e2286f1b4f280f26ff6286f3e222ff1f7f21b3f22a3e25440e527ef6a2226ef261f2e2a1e24d1b2f6285f27df26df21b1f0c27cf26cf264d0c1b0fd21aff5427bf26bf4e222ef1f6f21aef22a5e29520e420e5279f6a2226af260f2e2a1e25225563e5251e41e20a220e41a0e20e61adf2282f0e222bf1e2052f2366312d1e2616622d280f204ef22af278f274f2204ef04ef052f280f22366318d162261661280f04ef0e2d227bf6363d181052f229f277f273fdd2626d6226161052f052f0e2d2204ef3e2228f21d22626d2266160e2dd331e1272f0e71e328209f23e31272f1e7d7d61e12206f82dd5e311272f1d6e75e322bf21881145122af8a54188118818181229f8101aa546a6228f2182250a0a166a21acf9c052f261abf04efac221e04ef052f3ae1a1ae6104ef04ef052f0e2de1abe6271f2270f2223ff21aaf21e2a266f22ac236631a001e201a002d2d26ff223ef9c1ecf1e2f221a9f9c118f9c9c269f265fac26ff2236631a00302201a001a2,0x7faa6d001aa0336868297f0103fda001010151d0020cf10e4036366a6a61c6fda73131001e5286f5254f59a51c5f102f3e40e25d6a6a5d5da2a2a53e455441fef1c1c4f1c11df1c1c4425523e46a1f3fd6ada2a2ada3e4290f455441c3f101f1e425521e421f3fd244da2a2ada0e40e54425520e46e6a2ada2a6a2e45519a09a9a19a019a19a9a05544da9a9ada25521e42da9a6a6ada9a6a4e42e2251f25244f5221fcf1f2f6e240a40a255221c2f11cf100f2a22a0b1f2a080f1e2a2e50a5250a50a5d44d552a50a55294f442293f44292f250f5291f1e428ff1e42a4428ef1c1f0fff552e41e54e2550a0a0e5428bf5528af3e2a0e25e5d41c0fd5290f452d525455d5544d425222e43e5d554424ff4e50e41bff0fefd42e91e47a7a1fbf1f1f7a9e42e9a1bef11bf0fdf9a7a9a0b0f9a07ff1e42e50a50a50a50a1e4d550a50a4e54284f557a544524df5521df54455e49a551d8f54451bdf0fcfde5366310012e40551000a0a6641bcf5430a0a60a0045410a0a00a0a5400a0a774552e45e255450a0a3e2a0e25e45c544740a0a5400a0a1e25252252e428cf1e5d41e24e541e2630336566a1bbf7da130031860289f0fbf318550da100100e5d51e25220e51e499de42e25e424cf25243f521e421faf1f0f21e425521e421baf11af0faf2a22a0aff2a07ef551e4d47e2550a0a1e2ade25521e8c21f9f1eff25e2a21b9,0x41d3f360336130331106f4563356101001e2525226e545454542e545454288f5256f506bf51d2f105f55448c1e544252a3f52a2f52a1f2e52a0f2a2a2e51d1f5663562551d0fd1e51051524d1cff360336130331e500150255d104f8618861010010108a60e7a1fff1cef0e53660e0a40a0a1cdf01000e0a940a0a1e51051524d458a120f2e2c6611b554129ff001b551001101b1082f1b001d03368a468a29af61caf29df120df10046a7911020cf4029bf299f0da71b11b100441c9f5aa60eaa629cf1aa10aaaa5546a60a40101a401a298f01c8f9adda661610145d01120df01c]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append (LevelN_append stop_l_7_3 stop_l_7_4) (LevelN_append stop_l_7_5 stop_l_7_6)))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1255 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1494 [0x61043f827610d104327610cb432721d610432751d610432753d610432783d6104327ac61043276b610432708d610432728651043208765104320865104320808651041832086485103276510a8327689510432086510432990865951043208651043f8208b961043276491043275b610432769a10432721d510432751d510432753d510432783d51043272810438327710438327104383208710438183277810438327691043832710438326871d8043832779104383274a10438327104383a9271d90438327981038326891043832710438329975910438327104383f82710d1043832710cb438327282951043208729510432082951043208082951041832082989510432082951043299082959510432082951043f820862910432751037d43274cd51043275104322be765d510432751076e4327bdd510432751043b8e273fd510432729510e2d327ac5104327510093265104093272951009327281951043208719510432081951043208081951041832088919510432081951043299085919510432081951043f82081949104327619104327f5d51043277cd5104327510432ebd706d5104327e1e5104327fdd51043275104359e2752e51043276b510432751046c3272919104327782d5104320882d5104183208682d10432751d4e043275104325be751c4e0432751043f8e275104e4d32751c6d0432751017d4327,0x5104323d27b95104323d2085104b1d3275164d04327510e6d432728495104320874951043208495104320808495104183208784951043778495104320849510436874951043268087949510432084951043a92088949510432084951043299085949510432084951043f8208f0d5104327f0d49510432085104342d27495104342d2085104f1d32771d5104327510f2d4327b94910432775b510432085b51041832085b78510432085b51043268085b795104275b79510432085b5104a9275104305d275b5104305d2080cd510432751043233d75b51043233d080ed51043275104c1d32751d6d04327510f6d4327289a510432089a5104320808789a510432089a5104326808799a5104279a5104a9279a51043a9208899a510432089a51043299089a51043f8208e5d5104327e5d9a510432088cd5104327510432d0d79a510432d0d0803e51043275104fad32761e5104327510a6e43275b9a104327286104327761043276104320876104183276481032667810432769610432761043268761d8043276791043274a610432761043a92761d904327610a8326689104327610432997659104327]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1255) (nx := stop_x_7) (dH stop_P 109 8964 [0x118e090e140e1fa0e163e100e15a3e11e93a33a33a3a33a3a307ee003ee89e0d0e0d0e0100fa0e068e04b2e05aae01e41e31e4be14e4003ee3115e0d0e1d0e10e0fa0e163e100e15a3e100d0e0d2e41e3a33a362e0fa03a2e417ee00bee89e01e95e304ee7003ee3115e0d0e1d0e10e0fa0e163e100e15a3e1dddd61e32e65e1005ee69e1033f033fce811880e190e140e102e100e15a3e1dddd03300330e0400336e6111fee01e3a7e0fa3e0d6de0dddd4e30b03ee00dee3ae0d3a7e05a0e00e424fb448c0e4fbfb407df0e1b2e52e48a407af4076f406ef40e1b0e4220b660b10010efb1e4010010e40090550e4222e4260b60b0100e2445a023e4ebeb40100e2ebeb2e21e40e90e45a0205a2e24075f406df0e4eb22dca261e0b2e6be12b4e62b2b4e601e10e61166116611660e1fa1e1077f68e10ea7e103e108e10fa2e155425e69e05a00900e45e65e018ee603ee01e42e0904067f42de603ee05a5e00e5a6e05a5a0dee69e01e41e61e49e0400440e05a00fa00448e05a5e05a5abe00e5a00ee605ee0d0e0d2e45a5a2e63a2e0fa2e4de021ee65e02e4d4200d0e0d0e040e0905e0b5a5a06ee05a4e02e5a5e00e5a09ee0fa3e0d0bde04d4d5e36e01e10dd1e0dd1e0d91e0d41e0fa00e3a0e01e5a4e05a5a00ee02e5aae101ee01e5a4d4d3a33a33a44301100110011001100110e0fa7e01e100aee5a9e101ee01e5a,0x29449208bf087f27b7b04af4404af7b082f6b0b3f3b0bdf3663100106c6c01000e15004005114dd0bcf0b2f0aaf0a4f1b0a1f09df1b1b081f1b1b09af55095f94498a08af086f8a1b1bfb44fb1b081f3b0bcf6b0b2f366311d0e0d106c6c011d1e1b0e1d00900d1190bcf1b0bdf7bdd0b5f0b4f63630101dd6c06c0d00a9f0a3f3b3b0101d3b3b0a0f09cf3b3b080f3b3b0d04414401d1099f55094f9449aa089f085faa3b3b5c445c3b080f0b3f0b2fdd7bd1bd636301016c0d0dd6c06b09ff010109bf6b6b07ff6b6b25529440e9010a100a09912088f084f26b6beb44eb6b07ff0e01e6c006c0e0776e0770077040707070e05a0e04b3e0d6cd6c36630e00e6c4e73e0105a00d6c6cd63633e00e6c1e06c002e700775e05a5a0e00e70e0770077040707075e0dd006c006c6c00773e07070e04007707075e0d6cd6c0036630e00e6c4e72e02e6cd6cddd0e63634e01e6c2e057f0e07004e75e07070e05a5a0e00e71e04007706070e05a0e04b1e0dddd4e3a308ee73e07e3a01ee1096f8e3aae1097f1e1dddd3a6e304ee706e81188118811880e1fafa1e1083f39e71e36e1001ee10fa2e12dd26e8307ee003ee88e0110090e040e0fa0e060aee01e55e304ee706e31e16e3118e090e140e1fa0e163e100e15a5e1042e092e5d062e0fa0fa03a3a33a3a33a33a305ee05a4e04b0bee0d5e0d5e89e02dd25e304ee7003ee3,0xe7c1e07c2e72e037c1e05a5a1e0255054404a4a000d1f67e0dd007c007c7c772e0d7cd7c0036630e00e7c1e0255094404a4a000d0f67e05a5a1e037c01e7cd7cddd0e63634e01e7c2eba4e74e0255037c1e05a5a1e094404a4a000cff61e04b005a5a2e0dddd3a6e304ee706e311331133113311330e100c9f6e311338e1002ee1fa1e102dd25e30e090e348e30010010101010100110013e20203e3005a13ee32e01e54e8307ee0be19e030090e040e0fa31e0d64e04b2e05a2e0097f3e042e392e5de300110011001001010101015a2e305e500dee3015e02dd24e8307ee0be1be030090e040e0fa31e0d601ee01e95e3d0e3d0e307e30101001001010100110011e500e903e3005a04ee301001100115e01e40e830e4307ee0be19e0d0e0d0e0300fa31e0d601ee033d0e3d2e40000ee30101001100110010010101ce400dee3015e01e94e8307ee0be19e0d0e0d0e0300fa31e0d64e04b2e05a5e0dddd5e303ee011ee30033003300330e0033f3de0dddd5e303ee010ee30033003300330e0033f3de0dddd38383838010101010101d0d0d0d66333e010101010d2e033f0e007ef2e0dddd38833880e343388663366336633660e31e0101010100110011001100105ee601ee311fa3001100d30e033f7e32e0dddd5e303ee011ee30033003300330e0fa3ae007ef0e00c4f0c3f0bdf0b3f7b0a2f09ef7b7b082f7b7b255,0x3f8b0e08b8b25e4a38b0e02e8b4a0e0d1e8b2d8b2d9b2de03afde4a03af4a600320038b005b00205b05b2e0d1e4a1e8b5e4a2e8b1e4a1e62e02d04cfd9b25e049f5e4a049f4a605b02005b005b2e0d1e4a8b3e4a4e8b1e4a1e62e0d8b8b2d8b8b20e0049f8b0e08b8b25e4a38b0e04e8b2d8b8b2d22ddd9b20e0de039fde4a039f4a605b0200320038b005b005b2e0d3e4a5e8b1e4a0e8b4e4a2e8b1e4a02d9b2de31102ee08b4e08b8b03ee033003300330001ee33e022d9b25e06363636377005b5b005b5b005b5b005b5b8e0d61e0fa30eee07e89e0112f111f10cf103f0f2f1e7b082f25529449cb20def0daf0d6f0cdf0c8f27b7b04af4404af7b082f6b103f3b10cf3663100107c7c01001005334335004dd10bf102f0faf0f4f0f1f1e1b081f0eef550ebf94498a8a0ddf0d9f0d5f0ccf0c7f8a1b1bfb44fb1b081f3b10bf6b102f366311d0e0d107c7c0100100d33933d00910bf1b10cf7bdd105f104f63630101dd7c07c0d00f9f0f3f01010f0f1e3b080f3d34404430d00edf550eaf9449aaaa0dcf0d8f0d4f0cbf0c6faa3b3b5c445c3b080f103f102fdd7bd1bd636301017c0d0dd7c001010eff1e6b07ff25529440e9300a030a3990bb20dbf0d7f0d3f0caf0c5f26b6beb44eb6b07ff0e01e7c007c0e76e0d7cd7c36630e00e7c1e0255054404a4a000d2f61e04b005a5a2e05a5a1e037c3e0d7c7cd63633e0,0x8a1b15bf155f14cf146f04cf13bf134f04cf1e1b8a12bf1e8a128f0c122f0c120f04cf0c119f118f04cf3e1b1e8a115f0c114f0c3b16cf16bf6b161f04cf5e1b5e8a3d004cf0d304cf0c0c8b04cf8bd004cf16cf1b16bf16df7b9bd9bdd165f164f163f03ee3bdeaa3baa3b0d39b09b3d15af154f14bf145f140f9b9b130f1e3baa12af1eaadd8b9b09b8b9b4ad09b9bab9bab11ff9b9b117f9b9b3e3b1eaa9bab9bab162f2161f04cfddd7bd21bd04cfce6b24ebb2623262326bbb6b2153f14af204cf13af133f04cf023d0d321e6b2129f0ebb3e24c204cf8b24ad02dd8b2023e6b2e24c24c2dd205ee80152f1aee03300d0e0d8e0fa31e0d6ce0dddd02ee3d02ee30e045f7e5b06e35e0d0e3d05ee300e38b2e30d2e0d0ddddea4e0dae0d062e0face85e0144fce00e03ff800d4e04a0aee02dd206ee3dde30e0d0e3d05ee32e2020de3008b300d04cfd04cf05ee82e0139f17ee0d0e0d0e037e0fa31e0d64e04a2e0d2e09bd9bd06ee3d4e301ee5b06e32e0d0e3d0e3004ee300e38b31e0d0e0d09bd9bd3305ee83d062e0fa8e89e012ff1dee0d04cfd04cf0aee3d9e3d0e3d0e301e30e004ee5b0de3008b300dddd5e033f030303032e033f0127f0121f011ef0116f02e033f2e0838383832e033f3fafa30e602d9b25e043f5e4a043f4a6005b00205b05b2e0d2e4a4e8b1e4a8b8b4e4a2e8b1e4a1e0d8b8b2d8b8b204,0x44607700605a664a4a1e65a5a0e6132b0e6100d2b2bd662e4a664a03031e00e2b1e62b660e70e60e76676767670e03af63e71e632b0e615a5a0e6125565446077004e6dd64a1e02b662b2b6676767670e049f63e71e6d2bd2b2e633000e2b0e73e611225569446077004e65a5a0e6132b31e2bd2bddd0e64a662e4a303030e0661e2b2e6766767660e70e60e7667670e039f63e72b2b664a4a66255632b0e615a5a0e61944607700605a664a4a1e6dddd3a1e0b3636306ee71e630e130b8e1ea7e10e3d0e1d0e1fa31e1d600ee73e133fa2e12dd23a1e0b3636306ee71e630e11e3d0e1d0e131e1d600ee73e10b0b4e1ea00ee1fa2e1cadcad3a1e0b3636306ee71e630e132e0b4e1ea7e1d0e1d0e11e31e1d600ee73e133fa2e1d3cd3c3a1e0b3636306ee71e630e13d0e1d0e11e31e1d600ee78e140e1eace1fa2e11e561e0b1e636e1304ee61e16e67e10e390e141e63e105e63e12dd24e636e13ce633e19e69e10e390e141e611d2e1d0e13300e15a3e11e44e636e1308ee61e12e67e1d0e1d0e130e611d2e1d0e13300e15a3e11e94e636e13ce637e15e67e1d0e1d0e130e65e13300e15a3e1173f172f171f16df9b162f27e7b2ecb9b9b27bcb7b2156f14df2141f9b9b131f1e7b212cf0ecb2e21e9b3e7b2e204df204df6b162f23b16df9b4e7b2326262323d020d32028b28b202ddd16cf16bf161f04cf7e1b5e8a1b,0x113311331100c9f4e31133111e3dddd601ee3ae66e31e12e3033fce83388338833880e3083f1e34e63e32dca261e4a1e639e1332b4e62b2b3e6331e101ee63e1d0e1d0e1d0e1d0e1077f611d2e1d0e10e32e11bdf1bcf1b8f1aefcccbcb1a5f2195f7b27bca7b184f2e7b27b0f2f7b09ef7b2204df255294490e03ef0daf03ef08bf04af4404af226b1aef3b1b8f3663300302b2b011d3e7b112115334335114dd1b7f1adf1a8f8a8a1a4f19df197f1b194f1b18ef1b189f1b3c2e1b8a1b0f1f1b09df1b07df1b0c2c5517ff94490e2c0d9f2c08affb44fb8a8a3b1b7f6b1adf0e8a0e6d3300302b2b011d3e1b113c11d3e2c1191b7f1b1b8f7bdd1b0f1aff6d2eaa31a7faa0303aa1a3fdd2b02b6d019cf196f3b3b01ca0e3b01d3b3b193f3b18df3bca3b183f2e3baa3b0f0f3b09cf3bca3babdbdb34414431ddbdb5517ef94490edb0d8fdb089f5c445caaaa1aef1adfdd7bd1bdccbb63630303bb1a2f2b6d0dd2b02192f6b26b188f6b3c3201d0e6b0123e6b26b0eff6b09bf6b224c2552944932310a0e040f3121e040f0d7f040f088feb44eb22ccddcc8838838383ae63a3a663a3a663a3a663a3a663a3a663a3a6e637e6d06e6ea8e67e0bde6ea1e6dddd01e310ee0110011001100113e0ea03ee06e3ea334e0ce64a0e0661e2b0e676676767670e043f63e72b2b664a4a6600d2bd2b0e633000e2b0e73e611225565,0xd0e1d0e18114a31e1d30bee79e303ee1ddddd030d30303010101014a4a01fef01f6f01f2f01e8f5e0331313131ea30ea010b100b1101302dca2d4e4a6baba27baba7ba7ba74a4a6d0e4a4e2b4e4a2e2b1e4a1e6d2b2b2d2b2b25e4a778282e2b226066f6066fcaca6043f043f60e762b2b0e4a6326632b2e6d1e2b2d2b2dca2d2b7e4ad6e4a82b778277ba27baba7ba7ba74a4a6d671e2b5e4a2b2b4a1e61e7632b66326626065f6065fcaca603af03af60e72e62d3cdca2d4e4a6227ba7baba7baba74a4a6d672b3e4a0e2b4a2e61e76d2b2b2d2b2b28e4a778282e2b226068f63ccaca6049f049f60e72e6326631e2b2d2b2b2d22dddca20e6d2e4ad2b9e4a6227ba782b778277baba7baba74a4a6d1e4a5e2b5e4a2e2b1e4a626064f632b663266064fcaca6039f039f60e762b2b0e4a62dca21a6e3be12b4e72b2bbeba11baba11baba11baba0e1fa31e1d35e77e1000ee122dca2d7e87788778877880e7300e60aee701e8601e106016331313131000e310303e1011310dddd61e0b1e638e1de631e10b8e67e1311d0e1d0e118ff64e15e63e12dd261e0b1e638e1de634e10b0b4e69e10e3d0e1d0e118af611d2e1d16e63e1cadcad61e0b1e638e1de630e132e0b4e67e1d0e1d0e10e3185f611d2e1d16e63e1d3cd3c61e0b1e638e1de638e10b0b0e67e1d0e1d0e10e3180f64e15e63e1dddd600ee309e600eee31133,0x13c25bf8a25af25cfcbcadcadd251f250f24ffdd7eaa244f6eaa8d1ca8ca1d23bf234f22af222f21cfcaca20bf0eaa204faaaadd2bca6ca2bca4ad6cacaabcaab1f4fcaca1ebfcaca1eaacaabcaabdbdb1ca3ca1ddb1e1fdb1dcfdbcaca1d0f3b3bdbdb1cbfdb1c7fdbcacaab24ef224df3cdddcbd28ad3c243f5ebb2623262322233f229f23c216f20ef3c821d8d120ebb203fbb3e24c23c2b24ad62dd2b263e24c24c21e0f040f2040f1d6f040f3c321d040f040f126b6b040f040f1caf040f1c6f040f224cdddd23af239f1a227f226f1a21bf1a20df1a1fff61f7f61f3f61eaf61a61e4f1e4ad6d6d1a202f6ddd1a2e60b0b60b0b60b60b60b60b2e6ea66ea662dd2dd7e83232f03eeba0e20200e81e01e1d880d88033202f2e84a2e8068802b06031131131310e01e1013030113310dddd1a6e3d7e1045f3ce700ee39e1811d0e1d0e14a31e1d39e7be1d1e80d8ddddd0e830604a833ddce8011221f11010103ff4e81d82b1e804a9eba00e82e00b8331030d03ee81101302dd21a6e31e1d7e10e811d0e1d0e14a31e1d30bee79e301ee1d3cd3cd7e830101215f04eeba00e82e0d880d88019e804a60e80d2b04ee811013030113310cadcad1a6e31e1d03ee700ee37e1d0e1d0e18114a31e1d39e78e180d880d8cadcad0e1d0aee801120af08eeba00e81e033131331030113113110e01e10130d3cd3c1a6e35e1d5e1,0x6e7b12182f7b7b3a5e712e9424502326262321102051e75a25a27711020511991e10e90e3a10e51e91e3a5e72e1ea44336634e701e13b551e95e3a07ee71e19e3a7e13b0e91130e16de76e1459945ea55955993a3a353a3adbdb3a53adb3adb3a90d110511d55199a9a1a1a3a3a15ad5a5775a54ad07e53a3a1e7100ee3b3a3a181f3b3b3a5e715e963633e1d52e703e10e90e3a7b0e54e91e3a5e7111e924e3a207ee71e19e3a7e17b0e91130e168e14a01e15a74e19a99a966d0e6d60e30e6ea3e61e0b30e1818188188102e60e3133107ee613e3a4e6114a633113180f1e6313e31319a99a95e31e1901ee7003ee34e12e0d0e1d0e1eaea1e106e38e77e19a9a99a94e83011001100110011001100113e01e108ee000ee105ee01e40e3a0b1e409ee75e143e3a3e16e43e3a7e15a0e1265f264f263f25cfca24ef2246f3ecbcaca22236f22cf221dfcaca20cf0ecb206fcb2e21eca2e204df204df21e3f03ef203efcaca1d1f7b7b03ef03ef1cdf03ef1c9f03ef2204dfbb24ef2aa25cfca326262321d828d12622b22b2621d1e03ef12ddd25bf25af24df3c245f6e8a23cf235f22bf223f3c217f20ff3c0e8a205f8a8a200f0c1f9f0c1f5f3c0c1edf1ecf3c1e8a1e7f0c1e5f0c2c1e2f2c1ddf3c1d7f2c3c1b1b2c2c1ccf2c1c8f2c1c5f2c0caa25bf25afbb24df3c3e8ad6d0e8a1d83c8d13c0c0c2b3c2bd63c1d1e2c,0x30e168e14a01e15a72e14e49544954554553a3a353a3a2c2c3a53a2c3a4450d110511d5515441a1a3a3a1447744774474472e4741e716e1b155115443a3a186f1b1b3a5e715e463639e73e142e3a6b0e0a4e41e3a5e7111e42e21e407ee71e19e3a7e16b0e41130e16de71e10e4d4d66d0e6d0e6460e33e640e630e1818188188102e60e313310dee61e3a1e6114a633113185f1e6313e31314d4d5e31e1000e41e32e1d0e1d0e12e0ea46e30aee7ce3de11e04d4d4e830110011001100110011006e12e01e104ee000ee105ee094499490e4184f7b0e50e9299a29a99a92e4990e436631001e4010013b94990e4994636349010194d1e471e4010190e4183f3b7b2e50e9aa99a99a99a93e48814e01e1011021270f12e814e01e1094403664e03e11e0d102e140093a06000b1e80e0111e01d01e71e0ea07e10110d012e0112e512e814e00e10e83de07e100be11e81e17e01e10dee0ea17e830aee0de100be1012e8117e01e10050d4949114e831e00e16e04e100119a9a19a13012e8de71e47747704477043f770e57004a662e705a0e74a1e702e436631000e40e7eaea041e75a75ad740e7001e4636301010e01e4770e401010447703afd40e715a5a712e57004a662e74a775a5a1e72e5940e63634e71e41e7477010104477039f770e572e04a662e705a0e74a1e7295592e23a23a2255199a9a123a3a3e27270e21e71,0x1100e9497710e90911221e71552e3a111b1e1294f3e3a5e70e11b1b3b01136634e701e141294f4490e4ea2e4d41e3a0a3adb62e432e4d0a0a102e411e41a1a3a3a104ee41e710e3b102e412e40e3a18bf3b3b3a5e711b1b3b0e21163639e7113b6e3a113b19294f1d6e3a5e70e12dd20e30e6ea0e640e69661e0b1e630e1881881818102e60e3133107ee613a3a8e6114a63311318af5e61e3a33131dddd5e3d9e39e7003ee34e12e0eaea1e12e090e145e38e78e1dddd4e8301100110011001100110011001e13e01e104ee000ee18e0097fce00e525e3a09ee71e1ea7e3a7e1ea7e3a9e15a0e140e94990e49944189f1b0a550e48a4282f427ef427af2e49440e9366310010e4010016b40e90e40e963699401014791e40e9440101188f6b2550e41b9424281f427df4279f2e4948817e01e101094403668e021283f12e814e00e1001e1d03e140093a06000b1e80e0111e01401e71e0ea01e12e01e10d012e0110e0a5512e814e00e10e83de07e10cee07e11e8117e01e100104949844317e03e10d0a0a00e3660e0700444e0285f5512e814e00e13014e8313ee06e100be1ea017e81e1ae03e40a0a4424490a4492e2623262323a44220a0a1021100a11d44123a3a1447447447744772e4741e71ce6b4412187f6b6b3a5e715e463638e703e142e3a10e0a0e11b0a441e3a5e7112e41e3a1e407ee71e19e3a7e11b0e411,0xf221b51b1b18ef1b1b0a1f1b1b94498a17ff293f8a290f0ebf28bf095f0a440a553b2b6f2236631001022010013b3bd2b6f1b0e2d22b1f6360edb01012aef2a7fdd2027d0222e3b53b3b18df3b3b0a0f1bd1b3b3b9449aa17ef292faa28ff0eaf28af094f0a440a550e2d221b3e22a6f01022720d2e26b6b0121ea20226b6b09ff229924296f422020441ea2213e228ef2289f2e2520e83de07e100de11e81e17e01e10bee0ea100e2dd20e8316e00e100112e0298f1295f10e8128df115e01e10d0d03664e0100eaea000e11e0ea100ee835e01e102ee0ea0ae1ce03e11e8117e04e1d00ddddd3a06000b2e831e00e1001d01e73e0ea06e100110e03010050a0a10e814e00e1880e12e01101e12e094410e814e00e120d00e3660e070e0d0e0100eaea000e11e0d12e0d02113e82e0114e01100ea06e12e0d012e01e194410e814e00e1002e2722770e20221e70054422662e74a77442e700d2d236631000e20e7eaea0213e04a220e700d22d63630101000e21e7201010e2022772e054422667e70e21e02773e202277009970e40e2667e72e20036631000e20e7eaea021e7474d2215e20e63630e0101002e2770e2770e200101221e700d20e71440e71297f970e4774a662e74a77442e7d2e93a53a2c1e9d5510e91a1a3a3a10e57997d0e53a3a1e711b55191990e3a18cf1b1b3a5e71ea0e940e90e1393a3a60e910e909,0x44ea0e4944d1e41e3a53a03ef62e432e4cc55102e411e41a1a3a3a102ee41e717b55102e412e40e3a190f7b7b3a5e713e51163631e103e58e3a5190e56e3a5e710eccddcc66ea60e30e640e6960b0b4e630e1881881818102e60e3133109ee61e3a5e6114a63311318ff1e6313e3131ccddcc5e31e1d8e12e0eaea1e190e145e30aee71e31e16e3de11e0ccddcc4e830110011001100110011002e10fee000ee105ee022b8f2e22a9f227b7b27b7b0a2f22299f920e43e2291f228cf2e250e23b236631001e20112eaea021122004ea2210e2d2b6f22aff2a8]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1531 [0x991a085a5104329908f3d51043275174d043277851043997785104329908695104329908510439968751043299680851d80432990879510432990851d9043299089851043299085104a832990869d51043277595104275951042087485951043208595104321a087859510432086959510432085951043268085951d80432087959510427595104a927985951043208595104a8320851ab043275104328c75104c7e327579d1043275101ad432742e51043270c5104327510436a2775104f827751043f82085104f820875104183f82084851043f820851043f821a08a3d51043275a51043f82087851043f82086951043f820851043f82680851d8043f8208e3d51043275144d04327795104f8277951043f82085104f8a92751d9043f82089851043f82085104a83f820859d51043277510487d3208510487d183208710d5104320810d51041832085194e043275104326be75184e043275104319e275104f4d32739d51043277510cb43208510cb418320848510cb43208510cb4321a085a510cb43208bcd5104327510d6e43272ed5104327510c6e432793d510432749d5104327b92851043208b9751043208b95104320808b95104183208b978510437b97851043208b951043687b95104326808b97951043208b951043a9208b98951043208b95104329908b95951043208b951043f8208510413d327b9510413d3208,0x751043a92085104183a92084851043a920851043a921a0861d51043275a5104a9275a51043a92085104a9ca276951043a920851d8043a9208795143a9274a5104a92776d51043272851d904320851d9043208087851d904320851d90432680851d943a92751d904a92751d9043a920850d510432750d51d90432089cd5104327510432fb751d90432fb085135e043277951043277951d90427510402d3274a51043274a51d9432785d5104327289851043208798510432089851043208089851041832089848510327510467d3272cd5104327510432dbd755d5104327510477e3279dd51043275104388e278ed510432792d5104327285104a8320875104a832085104a83208085104a818320841d51043270dd51043275104324ce7510412d3274ed51043273ed5104327510437ae27510428e32798510a8327a2d510432778951043208895104183208488951043208895104321a085a8951043208788951043778895104320869895104320889510436878951043268088951d80432087989510432088951d9043208988951043208895104a832085fa10432751043ba275104d7e3275a6d10432751027d432732e5104327f9510432751041b32775104329908510418329908c3d5104327485104329908510432]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1255) (nx := stop_x_7) (dH stop_P 705 8144 [0xf7b1e5366310010e5010013e525cc2cc5cc2e5226b3e52caf0e51b1b55194f1b1e536631001e50115eaea01e595542c0f0e58a52bff52bdf52baf2e51b5050441ea5517e56360edb01012c9f5d1e571e5ea5010150e3b55193f3bea5544144011e52c2f55440e5aa52bef52bcf52b9f2e53b6e5636cccc501055750d5506b6b520101192f6b5594497b5525cc2cc5cc2e5220e83de07e10aee07e11e8117e01e1001ccccddcc0e8317e03e101050a0a03663e05ecc1cc10e814e00e1301ae835e01e103ee0ae19e0ea08e11e81e17e01e107e53a06000b2e831e00e1001d01e73e0ea01e10e03e10ea012e0114e510e812bbf115e00e1880e13e03e100e500e3660e070e0d6e094410e814e00e1001e1d01002e0a113e82e0115e07e10e0d012e01e194410e814e00e103e57757721e7043f773e536631000e51001e54472662e7040e74a1e705e56363010106e5ea52e7121e703af4a4a0e711e02e54472662e74a77441e70e51e02e5021e7049f1e50036631000e510010094472662e74a77442e7440e71d5715e50e63630e0101002e51e757720e7ea54e7039f7700d50e71440e7194472662e7040e74a1e70e9d9940e9ea0e91e3a53a040f1e93a3a393a3a3cccc5513e911090e1a3a3a10e573e94a9775a9490553a3a1e716b551913e911090e3a191f6b6b3a5e713e51163636e70d1e58e3a5110e50e1451e3a5e70e1,0x2f40a0e42d1f1b1b0e422366310010551e4010010e40550550e4222e4263630100e20e4020e40eeb0e40103e22e4020e4102012e240a1e2a6b6b0e5421eba235443ae01100900e40e030e061eee0baba03ee01e42e090e5429eba23544305ee05a5e00e5a6e05a5a0bee0baba9e01e4ba55391e43be0400440e01e30e067e0441e03e4be00e5ace0baba05ee0d0e0d2e411beba1e4331ee0baba5e02e4d4203300330033008e31106ee05a4e05a5a16ee01e6f3be04d42a5e39e05a4e05a5a3e0de19e02e3003300330033003e305ee05e52e42cef48a2efb1e4fbfb41e5f114f1b442cdf4fb442236637553e475510010e401001222e46e23e40720e4073e201010a0a402441e21e4ebeb4010222e2a4eb5e285b85b1e64a4a3e81e60e30e61e4f7e6335440e6771e6001e67160e02e6010013346620e68830602e6077e57e85e60e3ce6433e51e41e64a4a0e841e60e38e60e5630e6771e6001e61001e601000e541e28544817ee71e5b778e0970e40e730e7604ee71e010e541e2854480e0970e40e730e7614ee75a5a07ee71e5b02ee701e45b5581e409ee744de71e5b8e70d0e7d0e70e030e7604ee70e04e45b5582e477440e70e030e762aee71e5b7e71e02e4d4261e8661e831aee73113fae87788778870e40e7009ee74d42a636363630cee01e1004e100ee0110011001100110011001103ee02e5cccc57b7b52195,0x4e28e003df2e2000e25e020e070d21e0441e0d500e40e2660e04a00444e03e50e5b55320e72e9f52e7100272e51e757701015b5b7700d50e71440e71d570e4772660e7040e74a5e74043e0d3e541e02e500d06004a2eba5531e023e02e4f50e02241e04a1e0032f2e51e0500039f1e0d5e0ba0e03e2004e2001011e0d20e71440e71d570e40e266773e2770e20e74a7047700101223e74d4d5e80d2e04de01e81e0de8be0d0e0d0e0100e40e030e065e01e5aae04d4d5e30e1d11000e44e1d0e1d0e12e04a46e30cee7ce3be11e01e57ebade0055f055f0093eba01ee0baba00ee0d0076e04a8e06e50eba44354451e043e040e942e047e0ba0e00e501e702660e04a00445e0d5e42e04a447eba2e43e04e45e0ae41e04405ee0bababe02e540e5b443010104400e573e02661e71e41e747741e74a7001015b5b3e7fcdfcddd0e64a662e4a301010061e71efc2e65e7116f60e72557baba0e71440e7baba570e47700e704774a4a3e7ecdecddd0e05020e0440e00e5b004050e63775e00e6001eec0e0401e4a1e67e01e8f62e04d42a5e3a08ee703e1039f039f1100e43e3a9e700d0e1d0e1000e40e1310e6de73e15e50e41e0c440c55448c2e41efb41b440c8a8a44224a553e44a55366370076551e477007222e42e23e464a20e464a5e207074c444c220e4625e41eeb6e2a223e5448c4fbfb0e41e7f115f0e52e48a42d,0x495e3abe15a4e75a5a2e72e0049f2e196e3a7e700d0e1d0e14a0e11e0310e6de71001e455442e254422552544522dff2dbf201ee5a2552544521eff199f11bf2a22a0f6f2a0a6f1e5a0e4921e4953262623212050215021e402120502152e4304f52fef2fdf44244304f95ebeb4492e2623262325442255202150512544522def2daf20eeb5a5a3eeb6e5a4eeb2e5a1eeb5a255202150512544521eef198f11af2a22a0f5f2a0a5f5a5a0eeb5a8c224d7e25521e8c22ddf2d9f2fbfb8c8c2291efb2e8c1efb0a5e2a21edf197f119f2a22a0f4f2a0a4f8c8c0efb0a0e4ebd525d2d050d505944095d2a2a2e52e42442f7f448a54422ebf442e6f5445540e90e490e0a440a1b442d7f54451ecf118f40a44eb550e266270072e44a5570074fb3e44a5e4dd2e42e21e402e425521e422dcf2d8f246e5c2e41e5c2e41e5c2e425521e421ebf196f117f2a22a0f3f2a0a3f440e5c43e23e4fb22fb46e22eaf442e5f54070225e44a2441e2440a1e2a0700e240a3e26623e60eba8383baba63e2661e22e61eaf3e626d21e6441e6d560e41e6d760d0674a66446677000e24643e6d3e24660e2662e20e61e4a230702258383baba4a4a6045e2661e2ae64d424a4a2e640e6225bba2baba4ba45b660e4a0bee61e9fce6d0e6d0e6360e43e610e6002ee62e542e6340e684435461e41e6446e60e564a4640e6700744664a4a6670073e2,0x24665e2607071eba461e4a0e266224e6d223e643e22e633880e26333e22e003df21e022004e201e2330cf020e01e20e07709500e40e2668e0441e0d21e05520e700272e50e5b1e52e5b31000e51001009570e4772660e74a77444e7440e71d53e741e02e5d06004a0eba51e020e02241e04a0032f032f4e50049f1e0d1e0ba0d553e043e52eba30e00e51e02e22e09570e40e2667722776e27702e201e230e70307f021e7474d2211e210011eba5e0055f00ee0baba9e00e541eba94094e097e0d08ee04a4a1e0d5ebace0406ee03eba5e05e4772eba4404e44e0dd64a0060e7fc77fcfc0e711ef60313ffc310ffc2e631000efc100125579570e47708e7440e70eba0e71dd05020405771e00e60ec00ecec6e01f2f60e0312fec30ffec2e5b3e03040e630e00eec1e04d95311f492e25442255254452dd20e40e04af50e4d402326262321502051201ee5a440244022552544521f1f19bf11df2a22a0f8f2a0a8f021505121e5a2e405444a249549262326232e2544202150512255254452dd25a5a4e5c0e5a6e5c9e5a021505122552544521f0f19af11cf2a22a0f7f2a0a7f1e5a494266d0e6d64e4a661e4a661e4a0e6225bba2ba94ba4902e612e65a4e65a5a21ee649495e3d2e195e32e15a4e75a5a7e700d0e1d0e14a4a1e106e38e7ce301ee149495e800d0e0d0e010e04a0e060e032e0d2e093e808ee0ce803ee049,0x605ee04d4d5e31e1331f0e100e43e12e04a4a1e1910e45e30e11e5a4e75a5a00ee7ce3be11e01e03df6eba2be003df1e003df03df03ee0baba0e07e708ee0d22d2d04ff6e21e022e00e03df22e024e02201e7054422668e03e55b553d52e712002275e501015b5b4a50e714e00e54472660e74a77444e72e04a04a6e5ceba50e03e032f8eba4e00e032f1e0032f032f09ee0baba0e09e73e04a01ee5d06004a7eba4e0d52e0202241e04a01e032f4e503af1e0d7e0ba0e0d22d0e2301010e24e05442266771e21e720e700101221e7001e4ba443543e040e00e42e0055f44e0ba0d402e4002e50702660e04a00446e01e45b44301010e0440d472e40e71d277d5770026672e4770e474a74477001015b5b1e700dfcfcd662e4a664a01010060e70efc1e7fc3e7121f60baba0e71440e7baba277ba577544708e700dececd0e0440e00e5b0050204050e63775e00e600eec1e0ec9e01f6f60e04d42a5e3abe15a4e75a5a2e703e103af03af1100e43e3a9e73e04a0e1910e40e1310e6de73e12e25522318f316f28caefb255221f5f19df120f2a22a0faf2a0aaf1e2a314fbe94fb2e9444e90509509e94054a3e91e42e202e425522317f315f22e44a1e41e5cae4255221f4f19cf11ff2a22a0f9f2a0a9f4e4311f02ee41e2662eba622662261f3f663e20e4a221e633880e26332269560e41e6d760d02e677007441e6d2661e,0x2e413e9a1fcf1a0f125f9aab9a0fdf9a0adf440e5c0e0a424e4a0e640e69661e4a661e4a1e6ba25bbaba2ba445b02e612bee62e0a5e3d4e1d3e304ee7004a4a1e12e0910e41e30e168e7ce300ee12e0a5e80010e04a0e040e090e060e032e0d2e0d3e8be02e5a9e0de804ee00e0a42a5e3a08ee72e0043f1e1043f043f6e3a7e7004a0e11e0910e40e1310e6de71001e4342f1e4340f5504df1e4336f5532ff1e404df329f327f04df01ee49a5529df2e9a1fbf19ff124f9a04df9a0fcf9a0acf1e490e44a3e430e460e410e408e410e400e4993e4044991e433ff554c1e462e434335f5532ef1e402e4144c328f326f4c41eeb9e40e5aae405cf5529cf1e402e4144c1faf19ef123f05cf4c05cf0fbf05cf0abf1e455d1e492e42341f448a33ef533af44338f334f3e50e48c441b44325f069f51f9f122f4a553e4055440e266270074a551e477007221e4224404af220e48e2339f44337f250703e21e44a2444e2a250700e24d424a4a2e640e6baba25bbaba2ba445b660e4a65a4e65a5a04ee61f8f8e66e4a0e6960e43e610e6004ee6d22dd3e20e68223baba61e21e621e61f7f660e4a0e265440e6d760d02e6770077e4ace521e61e4a2e260707822325461e4a2e21e629e61e40e6340e68443ba551e4660e43e6d462e4662e5640e670074a664466770074d4d5e80333f2e0404ee0ce89e010e04a0e0900e40e030e0,0x21e6466baba55461e466443e62e44a641e633880e40e61e5640e6700744664a4a667007441e6d41e60eba25e003df6eba9e0babaae01e03df21eba2206e03df11ee04a4a00e2d04ff3e23e003df03df1e20222e0222e0350f234af1e23346f020e01e20e077054422660e04a00443e00e71e04a2000e2002272e54e5b773e50e5b31000e5100100e54472660e7040e74a3e70ceeba3e04a00e032f6eba01ee0babaae00e72e52eba504e032f3e08e5d06004a3eba3e0202241e04a0e0032f032f1e500500043f1e0d3e0ba0e075e50eba30e00e51e00e21e05442266773e27220e74a7042e23e70034ff2349f1e230e70344f0213e04a2211e21001540041e01e055f41e041e0ba1e02e40eba3345f040e01e40e01e50702660e04a00444e0441e0d44e0440d277d577002661e71e47747741e74a1e5b3e702e40e5b30e70343f040e11e4d73e4100164a0061e71efc0e61e7127f60e70034effc348ffc1e61000efc1001ba277ba577544700e704774a4a3e7440e70eba0e7105020405771e00e6001eec0401e4a1e63e01fef64e034dfec347fec0e5b3e03041e60e00eec1e041e94d550c1e4d55d1e40cdd0c02ee4990e403e460e430e400e416e4056f5529ff1e40c1fdf1a1f126f056f0c056f0fef056f0aef1e402e410e490e44a2e4d1e4d55ab62e432e4d55d02e412e4abddab5c5c2e5a8e46e5c2e41e5c49a5529ef,0xa40a1b0d9f1b35ff205f8a1a4f8a8aaa37ffbb376f33d00500d335366331d0e0d10ecec0100137ff8a380fcbdd379f378f0d04434403d3371f5536df54456363362faa01010eaa362faaaaddec0ec0d0315f2d8f40a40a01013b0d8f3b35ef204faa1a3faaaa377f376fddcbd8ad2552544502030a300a03236363361fbb01010e2361fbbbbec0d0ddec040a40a01016b0d7f6b35df203fbb1a2fbbbb2dd25e616ee0202f6be030090e041e60003ff02ee01e509ee34e5003ee3668e090e3402ee300e34ae3042e092e5d8e68e02e605a4e04a02ee0ea4e0dae69e02dd20e090e341bee33e2020330040aee30201f3e365e01e55e65e00dee69e0d0e0d0e030e62e04a2e05aae01e407ee34e4003ee3665e0d0e3d0e309e30e05e48e300d0e0d2e4339e68e01dee69e01e5d0e3d0e3019ee34e50330040eee3665e0dddd01e30bee011ee15a01e18e0dddd5e60cee08e1ce0110011001100110011001103ee00e4235cf5358f551e8c2e0a440a06af5200f128f40a5448c0e49448a40a40a40a40e0a1b1b0e40e266270072e44a5570075c55222e45e25070223e44a2441e2440a25070220e2a2490e434cf0e4021e44a2442e240a40a1e2a6b6b4d22660eba63e260e261fff5e6351f234bf24a221e633880e20e62265440e6d760d0674a664466770074e4a21e64e53e260702254a4a6045e260e25e64a4a4e520e633880e,0xfc01000e15884885114dd3aaf3a0f39bf0e8a363f8a318f2ddf8a8a12bf8a047f398f55394f54458a363f8a8a0a440a389f1b1b08afaa3aafbb3a0f0e8a0e6d311d880d10fcfc01000e1d88588d1153aaf8a3abfcbdd3a3f3a2f6d2eaa339afaa0101aaaa362faaddfc0fc7d0317f2dcf0101aaaa12afaa046f8d84414481d1397f55393f5445aa362faaaa0a440a388f3b3b089f3a1f3a0fddcbd8ad399fbb63630101bbbb361f2fc7d0ddfc00101bbbb129fbb04bf2552544582810a180a8121bb361f220a440a387f6b6b088fdddd88388383830bee637e60de63396f3e634ace63370f0e632dd20e1984241eeeba0e27274277410ee835e711e5603ee3ae703ee37e181190e141e37e7be142e892e5370f5e833d11ee815a842e84a4eba2e51e61e71ea8331133d00ee835e712dd25e305ee703ee37e181190e141e311045f5e78e11e5d0e8d0e8121eeba57884a8775a8410ee835e711e45e305ee703ee37e1d0e1d1e40e37e74e102e4d0e4d2e41105ee8102e412e42e3100ee470dee835e711e55e305ee703ee37e1d0e1d0e180e37e78e1dddd66e304ee7012ee31133113311330e12e0033f300ee73e1386f385f380f377f25525445364fcb0e2364fcbcb40a40a7b0daf7b360f206fcb1a5fcbcbbb377faa380f335004005334366310010ecec01001dd37ff376f372f5536ef5445363f1e8a363f8a8a316f2d9f4,0xf3b5331000e100213bff101e30e12e01e102e1054400e30e0d16e03e51a05e30e02e10e01d2e5101e30e1d01e76e03306e12e05e41e1a5534e41e51d4940e00e31ce41e7001012e0101020af112ff02e15e01e36e07e1d03e31e104ee09e102ee050d49497e301011e00e1001013c1f0a0a1d0101e30e1ce07e16e02955921a231a23531a221551151d1e31354f2732bf0e27270e21e7331131131313209f112ef35e711e95424502336262331102051e7424277111e3115533110e5110e510e51e35e72e30e11e54401e31e13c0f550e701e11e55e303ee703ee37e1d0e94e38e7be1450545955955951a1a3365331a1a31a5350a0a303bff110511d1551150a0a1e315ad4577454ad77353f5732af2e573751e70e311331131131131313208f112df35e715e53e33e10e513bbf0e51e10e51e30e1d58e76e30e11e525e39e1d0e94e301ee73e14a1015a77ce301ee11e55e8431e0403ee003ee89e0d0e0d0e01e30e063e04a2e05aae003ee31e100ee05e10cee05a19e0d9d9633660e303366333e60dee31be60bee3207f2e36e711e45e31e1400ee7003ee3115e0d0e1d0e104e38e72e10e04e45e31e14be703ee33e16e43e15a8e1d9d95e304ee70ae31e101ee3113311330e10e03e3de73e13b2f3b1f3abf3a1f39cf0ecb364f0ecb12cfcb048f25525445cb364f220a440a38af7b7b08bfbb3a1faa3abf366310010fc,0x1e0a440e9443d4f448a945544993e41b443cdf4920ff134f44d40e931a1a310010e4010014542994e4d40e93d3f44294931a355449901014e4091e406b443ccf49010120ef133f2d823381a1a3686364a6e81a1a6eba3e820df1e833d81a3e86869440e1ad1a1a1e810440100133020668660d28258249492e1a01ee8358eba9e84d4d61e86640e6303030303011ee63132fae866880e6330e40e60e0330e0ae61e010deeba1e410ee1a90e344aeba3e8454d49493363631e44e84435e47e8d0a0a92e34410010e401001ae44a42e834ae833e41e841e37e40dee83e34432e0a5e300e10e0110013e04e10e0d019441e30e16e0d025e3112e01e10e0d019441e30e18e05e14e07e47e82e4be003ee89e05a004403ee01e30aee0be100be15a03e31e15e03e4d4d2e84430cee04e1001e100ee0110011001100110011001103ee02e50e43e5253b8f23e420cf131f53b4f7b550e434531001d51e4010014e541a443010150e4d5e5aa53b7f544d1e475e4010120bf130f53b3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 1511 [0x751047c3276951047c32085104330d27695104330d2085104dc32751d804327b2d5104327da5104327da510432680851042b32751042b32680828510432680875104326808510432680808510418326808e8510326e851032687e8510432751001d32687485104368748510432680851043681a7510432681a085a510432680851043ca2680878514326876951043687695104326808e9504326e950432687570d043268760d104326873a1043263a104326873a51043272851d8043208751d804320851d80432080851d80418320851d843268751d804368751d8043268087851043277851d804377851d804320800d510432700d51d804320851043c0d2751d8043c0d208510422d3276951043276951d8432775d5104327287951043208795104320808487951043208795104321a085a79510427795104ca277951043ca2086979510432087951d8043208510cc432779510cc432085cd51043275104323b7795104323b08dfd5104327510490d327795b6d0432757b043267957b0432726d510432774a510432084a51041832084a78510432084a51043268084a795143274a795104274a79510432085104332d274a5104332d2081cd510432751043252d74a51043252d081ed510432751043a9275104d1d32751d90432766d5104327cdd51043274b51043274b51043a92085104325ce751043a0d2751043a0da9208,0x31d510432731d510418320851043b0d275104183b0d2088b504183275043b826504183b8275104183b820863d510432763d5104183208284851043208748510432084851043208084851041832085105c4327485105c4320851043ec274851043ec20851394326513904327485139432751584326510584327485158432736d510432735d510432735d5104321a085104a7d3275104a7d321a08285104321a0875104321a085104321a0808510418321a0848510321a795d51043275184d0432786d5104327285a510432085a5104320808510447d3275a510447d32083cd510432751043262d75a51043262d08fed51043275134d04327510a4d432746d5104327add510432743d510432743d51043ca2085104326ce751043abd2751043abdca208751043ca2085104183ca2085a5103ca2720e510432751e9d0432733e510432728785104320877851043208785104320808785104183208487851043748785104320878510431a7785104321a085a78510432087851043ca20851bb043277851bb04320851043eb277851043eb2085104e1d32716d5104327692851043208697510432086951043208086951041832086978514327697851043769785104320851043268]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1255) (nx := stop_x_7) (dH stop_P 987 8208 [0x44e03e6f55101e30e15e03c2f02e40a0a4424490a44921a231a23623362331a442210a0a11021100a11d441e31447447447744770e473741e733113113311331131313214f1138f4e31315e43e33e145e705e310e0a0e13b5f0a441e33e71e12e45e303ee703ee37e13b5f0e44e33e14a01e15a75e105e49544954554551a1a3365331a1a31a53544303e5f110511d155115441e31447744774474470e473741e70e311331131131131313213f1137f4e31315e43e33e146e75e33b6f0e0a4e41e33e71e12e45e303ee703ee37e13b6f0e44e38e78e1003dbf0e03def2e411be81e433e03e407ee00bee85e02e4d4d6336633660e306e3660aee31be60bee3212fbe311e55e31e1000e43e13bbf0e13c0f0e104e30aee7ce3be11e04d4d5e304ee700e307e104ee311330e10e033113e38e1011331004e41e81e403ee001ee89e03def0e40030e0602ee01e4554553d8f5585448005003cff04051e84040319f402e0f0e4043e0502a1f04050211f8136f888e0951e49588656d8813cff1e015001e4001d1e0151e00e0a1e42e841e00e44e04e80e0d0a0a1e40e83ae03dbf5e4d062e04a4e81e4ce05a4e04a04ee0ea4e0dae85e05e40a0a4424490a4491e28628862883d2f448000a0020010a00120403c3f1e84040440044002e4043e00a020010a0012040274f0210f8135f886e00e0a2e0d0a0a5e46e845e00e48e08e80,0x5021af813ff88001500125e055880e54410e83055ae00e83e00e500e51e803b9f50e03f1f0e03ebf3e02e55e805ee001ee89e03b9f0e9004a31e0d64e04a2e05a2e0d2e0ea5e0451545955955956d886588d55850a0a800150013f5f00500d00a051e845004501e5031af502e1f508054e015001d0502a4f00a050219f813ef885e05e53e82e0556e04e803baf0e51e00e51e80e03f0f0e03eaf3e01e525e803ee001ee89e03baf0e90030e063e04a2e05aae0d9d9688668861e3488661e8661e831e030303030033003301fee6313df60335e01e57e81e0903ee003ee89e0d0e0d0e070e80e063e05a8e04949d8d894480d0d04091e840402e4043e02c7f02a3f04090218f813cf885e01e57e81e0403ee003ee89e0d0e0d1e94e83e04a8e0d9d94e830cee01e1004e1ce0110011001100110011001103ee042e91e4217f13bf0a550e48a43e4f452e43e2f1b1b440e931a1a310010e4010013d9f40e90e41e90a0a0e94401014791e400101216f13af2550e43daf94243e3f452e43e1f6b6b43311e01e11e01e100e1094400e38e0213e5f101e30e15e03c7f00e140091a05e30e011000e101401e71e0306e103c8f0e0a55101e30e15e01e41a553ce40010101010215f1139f011e09e90e43e00e410e00e31e72e13c5f9441e3de07e10cee09e31e1ae03c4f01049491e30101000e1001014e03e12e0d0a0a02e30e07004,0x43f4e31313baf99545052e36569331105091e7454577111e31122331550e1d1e1405f3e35e72e31e12408f407f03e31e141405f0e701e14490e43def2e4d41e1a31a362e4331a1e43406f0a0a102e412e42e3104ee41e73313133113311311311321ff1142f4e31310dd0e25e310a0a4e1d19405f1d6e39e76e31e12dd20336633660e34336611ee315e67330340bee321efbe311e55e3402f8e39e7003ee3118e090e145e38e77e11e525e3d4e3ae703ee37e1d7e15a8e12add2a5e304ee706e31e105ee30e10e0331133113e38e1011333e192e50e4550e4521df141f3e5253f3f24404af552e43e9f7b7b550e434531001e4010013caf1e50e499541a4435401014455d1e401e401014521cf140f3cbf5e5aa53f2f5445c552e43e8f3b3b585e1a4eba8821bf1e8283f6f8334a88662e866883eff23e8335440e5d1a1a1e8104404e8686d81a0064e5857e85535e55e8d2866066802e5834e866883eef2ae82e31e51fee8332e5898197eba553e81e34a84e1a0e83907eeba4413ee8304ee84547a494931e94844301012e435e47e83faf0a0a83e3663446480e43e83301e11e010e01e100e502e30e070e03edf3e01e5441e30e15e03cef00e3110112e05441e30e12e01e12e0203f5f02e30e03d0f1070e03ecf4e0295591e2858d2e954245128862628800500203e7f051e800150013e20200e204200424e05020286f0,0xae84e041df8e805a06ee0443f4e0438fce89e0330d2e0d2e5d062e00b9e834e041cf8e80d4e0d04ee0097f00ee87e0dddd3a83a83a83a8010101010101356f0330f031df02eef1eba3e010101010224f1d014e00e10d2e0d2e5d882e0dae84e041bf8e80d4e0d04ee0eace89e0dddd4e830cee0110011001100110011001101ee0110011001100110011001103ee02432f2e2417f2240bf520e43e253e20e2a7b0e2407f1e231120d0211220043baf2212e2010022d42ef240ff55416f411f40ff54458a394f404f8a552240a40a223f146f1b400f1b095f407f42ef2231a1a31001ddd0220100142ef408f0e2d2427f1a31a3010140ef55415fddd410f40ef5445aa393f403faa55dd2027d02240a40a0101222f145f3b3fff3b094f0e2d22408f5e2414f0121d200e29524409f4220204413def2213e2522720d4e2010220e2a6b2115e52d800d1e23531a3dddd0e050a0a180e381d0e0d02e20200e21e70d0e0d0010101010221f1144f02e16e06e38e0d07e31e109ee08e10001ee1d00ddddd1a07e31e00e1001010101d010050a0a1e30e1d01e7ae03308e16e02dd26e83402f07ee003ee88e0110090e040e030e0605ee003ee31e100ee05e10cee05a16e022dd21e3111e040af1406f1e31402f114e03e12e0d0d00e30401f7e0d1e951a5539531a9340af55151992e310e579572ecf573751e7331313113113220f11,0x5506b56b5543ff5434f52a6f0101229f14afdddd01a01a01a01a357f0332f031ef02eff3e03a03a03a03a5e08686868603ff80d03e6d00d0e1a0d2e0d2e54e0424f3e044cf4e0448f00ee0445f4e043bf04ee04a0bee80dddd68866886688668830303030360663003ff03ff880cee600228f663148f1e635e03318866880e640e60e01630003ff0be6ea660e0224f0e6330d2e0d2e5370f9e834e0423f8e8044bf4e04a04ee00b4e043af13ee84a0feeba01ee83227fce835e1a8d1a1a9eba3e833d88ddddd686364a0e81a1a54e8320e803ff88451f828863eba60e833a3e8226f1e82e350a0a0e5d1a1a1e8105506e84a4a82e51e81a5e89e1a02eeba552e82e515ee82e316604a02ee58686364a81a1a53e8010d23e8320e80e50450f828863e5010160e833a5e83e5686364a2e8350e80e52e844ff846461e560e833a3e8d553e863e50e85d150e02e501001334840e8004d3e0a484933686364a1e80e53e81a1a0e8010d1a2e84846461eba505060e833a7e80402f5e52de8de005ee85e05a0e0401f4e801ee06e35e01e103ee08e19e05a07e31e19e06e51a07e3402f1e00e100144ef01e73e0308e100e51e31401f115e04d4dd8d8d448044ef0412f0403c6f1e802c8f02a5f040276f0225f8147f882e0402e404046e0d042e0d2e5d882e0dae84e041ef8e80444f4e0439fce85e04a08ee0770d2e0d2e5d062e04a,0x104ee41e733131331133113113113230f1150f4e31313e55e357e34e75e35190e56e33e72e1dddd60e3033660e342e36605ee3110e045f6e315e67330340bee322ffbe312408f407f25e31e1401f7e10e090e145e30aee7ce3be11e0dddd5e304ee700e303e19e34e15e03311331133113e38e1011333e14478f1e445ff5581e4050419f02e41e88e43e0502abf1e4022ef814ff885e090e43b5f0e40e030e460e4140e06e400140e00e4551e02e5468f8800462f1e8000e52e841e044af1e0447f1e043df2e8093e52e839e0995475f5545153c0f9950e045ef5580e9865886988050418f0e9005001900151e84e50450045008053e0502aaf990500190015022df814ef885e00e51e01e543e500467f8800461f4e83000e56e844df1e0449f5e0446f1e043cf6e803e5477f1e546ff5466f55cb5245df5220e5417f2240e5404af1e57b57b55442f5437f52a9f22cf14dfd3e531a5310010e50100155d0e54955d1e546ef5465f558a58a45cf55411f0e5416f9c9c453f0e54fb3e51b51b55441f5436f52a8f22bf14cf3b5f5505500413e531a1a3d150e02e5010010504414403c0f5e540e54d1e5472f551a55346df5464f55aa5aa45bf505010d515410f0e5415facacd1e505040e545c3e501013b53b55440f5435f52a7f22af14bf5e5d55d3e546cf5463f55bb5245af5531a3220e5414f010122452f0e54eb2e5050d,0x862e432e400a040cf00e4001402e41e804ee43e00a02acf00e40012e40237f8158f885e01411f410f0e24e830a00ee04e8040cf09496f0d6e88e02dd20e366880e646488661e81e631e030303030033003301fee63157f60335e02add2a4e830cee08e1ce0110011001100110011001103ee02e548af50e2236f156f1e531a5310010e5010013e525481f222e547df7b7b5471f4e5489f5504ef04ef55235f155f1e531a1a31150d02e501000e59554483f0e58a5480f5408f2e547cf1b1b50504413dbf5517e51a553d50101515488f55052f052fd1e571e50101234f154f3b9f5544144011e5486f55440e5aa547ff5407f2e547bf3b3b7e531a55487f550101225750d5500101233f153f3e5479f552547ef222e547af6b6b1e522553531a5e503050010101010232f1152f010e01e150a0a030e838e01e51e31e72e1422fddd1e3de07e10aee09e31e1ae041af010dddd1e3000e10010101014e03e102e1050a0a00e3ae0485f1482f1e30e15e0413f00e1042e092e5370f062e04a9e834e0401f8e805a4e04a04ee0ea4e0097fce89e0995d5545053b9f9951e1a5539531a9365336933d5515199110511092e310e579572f1f57454a9775a945773751e733131311311331133113231f1151f4e31313e54e3557e33e70d5705e35110e50e1451e33e72e1443dbf0e4944d1e41e1a55362e4331a1e43d55102e412e42e3,0xe1d0e101e14a46e30aee7ce303ee147a47a2e644308ee737e102ee611660e1010e4113e6de73e14b3f24b2f1e2548af2e2a2e249af520e43e253e2a7b7b0e2410f1e23d150e02e2010010051143bbf25004d2d4aff24a5f4a0f5489f540ff358f334f222caf2aff23cf15bf408f40ff54458a372f495f8a0e0a440a493f1b1b0ebf410f4aff2231a1a310010220100142dfdd4aff411f0e2d4a9f24a8f1a31a34a4f49ff01015488f540efdd2020d004ff04ff2201012c9f2aef23bf15af431fdd407f40ef5445aa371f494faa0e0a440a492f3b3b0eaf22d2d22411f3e235487f220d210201e2020d1e2a20102e29524498f4251514403b6f2203e253e2a6b6b201eeba9e8323af11ee8ae1a7eba223e81e34a84a0e2dd281a1a1e23e82e21e8239f1e833499f8497f84a88661e81e22e833d2d0e2d120e02e2010013e34a86e1a0deeba0fee8303ee8331e21a1a22dd20e1a20e83010151e86e27e82e350a0a4e86555e81a1a354eba1e8335444e86442e821ad230e1a100102204e8686d81a0062d1a2332e1a881a1a8eba20205e833d1a8440440e809444e86442e8d1e95d5580e9805040df0e90051e83bbf99545152e8656988191e011e509502f3f508052e04500450e0502adf99050238f8159f883e01900151e0228852e02411f410f12e839e00e82e040df1e0496f3e80e04496f6e04490e43b6f2e4d40e0d0a0a,0xe63a63a1e62e54436556e1a8383ae60e560e56aa53e1a5e62e59e1a0e9519ee6aa0e92e610e6005ee645354595595595beaa60a650d15051a1a49ef551a50a0a2e1a5ad4566454ad05e52e65650e615663a3a63a563a3a63a651eaa0e63a63a1e65e52e6556e1ad5be6cb0e51e60e53e1a5e62e54e6225520e9519ee6cb0e92e6d11e6d01e64a2e65aae6d9d95e30e1456f1198e311d0e1d0e14a91e106e30cee7ce303ee1d9d96363636301a1a001a1a0e0100ae1a5e090060fee08e805ee0d9d94e637e108ee61e1de6116611660e10113e6de73e11e48e1a21e415ee61e4bb0e40e644d11e4d09e410e401e4554553e8a644549cf551a5442e1a46460e42e646466563a64451e8a0e63a63a1e60e4955e8a1e6351a1a050d15661e4663a3a1e6151e40e0a1e41e60e43e1a47e644bb0a0a1e40e6338835e648a5e406ee1a1e41e65a4e44a1cee65e40a0a4424490a449262262266326632644220a0a2021a1a00a17a7a441a26624646446644660e42e6464663a62663a3a66126443a1ebb0e63a63a1e640e0a2e48a0a0a5e44e630e47e1a401ee61e0a449e7a447a94e41b447a8a8a44bb40e9366338831e43a3394542993e48ace7a447a9483832e4692e46b447a33a39bbbb7e42e1a1e492e417ee65a6644be647a47a7e1a2e042e069e010ee1a001a1a0e0100e40e0100e605ee047a47a5e30e1454f1e10e44e311d,0x9ee623df5e61e3a2e6866d0e6d3e6045f1a00ee62a2add2a4e637e104ee61e103ee60e1011661166113e67e13e63e144d3f0e42e264466225521e42662ce4665621e41ecb0e63a63a1e690e44a0e40e6340e60e410e406e466146600e4553e69e2662257e693e52e6338835e69954d1f5545354a9950e61e26626656632663225520e950519091226624e56454a9665a9453e6565665629965661966151ebb0e63a63a1e60e51e61e543e56be26622583835e6d59e63e54d2f556e2552252e2550e2bb3e5366338832e533255d0e54955d2e58a50e8a4cef554ccf4a0f6e51b554caf8a8a4a5565566433e54a350e6533881e563a3356564434464a5e540e54d3e5656364a535aa50eaa83834cdf554cbf49ff5d1e565e53533a3b554c9faaaa7e5cb2e59e2552258385e5656d1e255233a30e24a4a6e5ce1a514ee63e4a02ee622dd27e1a6e069e001ee89e010e04a0e090e040e0100e604ee022dd21a6e31e1458f8e31101e14a4a1e190e145e30aee7ce301ee12dd261e0b1e637e1ce633e19e69e10116611661166113e67e13e63e1952e40e54cbcb3e5444c1f54bdf51e44bbf7b7b550e4366338832e5334aa6e5463634455844354d1e461e43433aaaaacb5e5444c0f54bcf51e44baf3b3b559553e95454535665622626566356632255251a3d1f50215051226624e564566453e6565663a563a263a65661566121ecb,0xfaa4fdf223663388362263a333aaaaad4fdf8a0e2d24f8f3eaa5aa83834a4f45bf39afaadd2626d62233a33a244faa1a7faaaa8ad8aaaaa5440e54f1f4ebf4e8f371f4e3f4ddf4d9f393f0a440a4d5f3b3b17ef0e2d228a2e264a2361e245af8383399f1e2626d22633a32243f22a1e295244f5f4253534464a22656554f0f4eaf224e2f4dcf4e2a6b6b2d1e951e8a0e96654a99545350e6391e6354a3f551a0e92e1a05190911e569562fbf52e64566450556566563a63a0e951e8a1e619661563a63a1e6225662e8aaa37e1a83835e6242f5e68a1e64f4f2e644f4f64e7f1a664d8f1a7e64490e44a2e4d40e61eaa60e4663462e44a2f0a0a1a02e411e42e1a08ee4663a63a00e46611e463a41eaa0e63a63a1e68a8aaa0e2660a00ee1a9e6241f660eaa694f4f6d5e64e6f1a664d7f1a7e6dddd7e045f1460f459f1d1d1e3135bf633df6324f62faf1e61e73313131311e045f4e3131dddd5e34a1f1e1460f459f1e13fdf0e13d6f5e30e14a4a1e101e190e145e30eee7ce305ee12dd2045f08ee1a08ee63240fce60e3d0e6d3e603ff1a01ee6dddd6868686801a01a01a01a046bf0e03ff835af033cf0323f02f9f1e63e03a03a03a03a023ff03ff1a6f1e03ff6d0e0d2e0dddd636363630010e04a0e040e090e0370f61e010e01a1a001a1a001a1a001a1a0e0601e03ff819ee023ef83e0ea4e0dce02dd203ff08ee1a0,0x37e13b6f0e100e190e105e33e100e147e13e0a1e931a3222e90a151229797505f0a0a7313124cf160f2554544500a0a20ad252e0ad2a2a0a0010e03def1e0a912e0900ee81e0426f5e093e800ee009ee88e0be0a910a0e9d0a0a290a0a8221e50500a0e9221e0a9090504f0a0a02a0a0ad00a0924bf15ff0e95d9504af1e951e20e9565ba2699225520e9505790972239ff375f225520e9505790972224af1acf15ef2a22a101f2a0b1f5e55a9eb2e250a50a50a50a1e5a4509f9d491e44f7f051f4cff051f1e5a94494a6f48ef470f425f1e5a9449051f39ef374f051fdc2cbfdc2b0f1e5a9449dc249f1abf15dfdc051fdc100fdc0b0f1e50e95d6e4ebeb95d9955e22e95051f2d9922552d44d2e95d9d992239df373f25e2a2e95501f9dc9922248f1aaf15cf2a22a0fff2a0aff3e55e40558c45e25d44d50a0a2e55e4ebeb5493e240a40a1e2a50a0a0e20a441e0a94e3a907ee71e16b2e194e1ae6b0e100e190e100e130e168e100e143e12e0a1e90a3a990a0a99797d0a0a7222e90a1511a9f2a2554544500a0a20a2a22a0a2a2e0a55500f24fff4e245df39cf2246f22a1e24f6f520e420e54f3f4edf224e5f4dff4e2a7b7b0e2aa24a350e6533881e263a3326653344a25664d2d4fdf28a8a58a4a5f45cf39bf8a35cf33ef22245f8a1a8f1e8a5440e54f2f4ecf4e9f372f4e4f4def4daf394f0a440a4d6f1b1b17f,0xe0a95e34a7f2e193e3ae703ee]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 := dS 385 [0x51049ad3272851049ad320851c2d043272851c2d043208510d2d432728510d2d4320856d51043272856d510432087285104277285104377285104320851043208751041832751047a327751047a3208510b043277510b0432085100a432775100a4320875181d0432083c510432773c51043208285104208775104308775104320808aa5104327aa5104320808ea5104327ea510432080851db0432751db043208088850432688504320875c90432087bc5104327bc51043208085104182087510418308751041832080828510432728510418372851041832087510432775104182751043d7d275104183d7d208]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1255) (nx := stop_x_7) (dH stop_P 1297 2208 [0x6f9aab9a108f9a0b9f2e4525f4513f5e3a07ee73e13b3b0e10e43e3a9e100e13b0e1010e40e130e168e1010e40e11e4d1e451af43a44dbd441d1e471e43b3e455441b2f3b3b0b8f1e3b53b3b1e4aa1b1f9aaa9a106f9a0b6f3e4995ddd50e4d445e25d44d4a9f25472f5250a0a223a3f379f2d0e4d44044f54044f54450cf550bf50af43e240a40a2a44d255250a0a22251f1b0f165f2a22a105f2a0b5f0a440a0e4d41e92e44e951e490e42e97a7a3a2f378f7a5e43e9de44e959a250f1aff164f9a7a9a104f9a0b4f1e4551e49954d3e5d4424f8f557a544550a0a5d44d4a8f55427f544550a0a5d1e4eb8e45c52e42a44d9a552b1f544550a0a524ff163f512f2e42e20e4225521e40ecb2de425521e4cbcb5e7b1e492e430e460e410e408e410e400e401ee9223a1f377f23e99e44e92224ef1aef162f2a22a103f2a0b3f4e44a901ee4951e4512f47e255250a0a52e404af5441e255250a0a0e2511f0e545454542e5454512f2e951e8a5445411f55408f54451e8a5efb0e40a40a40a40a1e1b54458a8a5e1b0a440a41e953965693519050915051e40519050915d97e25520e9223a0f376f21e50e95509f98c3e250a50a25520e92224df1adf161f2a22a102f2a0b2f0a550ad954a01ee95662ebb1e0a232e69661ebb5e69de1a929ee64e294540e232990e21e560e290e20a0a220a0a3e2626508f1e20a0a263a60e2,0x2a22a10cf2a0bdf1e45a0e4511f15ee47a7a3aaf37ff7a03ee46e9a25bf1b7f16cf9a7a9a10bf9a0bcf1e45a403ee95512f1e49954535f448a4fdf557a531f4452df4aff5542ef529f1e4fb5e41b44525f9a552b6f25af16bf511f55aa5d5d5d51e4d3b3b54535f4517faaaa2e6400ee1a09ee6259fce630e6aa0e6360e43e610e6002ee64d1e451ff3e4aaaa5544530f441a3a9faa528f1e461e46463a258faa1b6f3eaa5aaaa3e4d37efd3a4f1e4d3b3b1b1f4531f4516f5e80490f2e0401ee001ee89e010e03b9f0e0100e40e030e0605ee04d1e451ef4d4482e4052cf5544527f1e401e4040524f257f16af1452cf407f55410f1e4aa37efdaa3e4d3b3b106f452df4515f5e30e1474f0e10e43e100e13c0f0e1010e45e37e71e41e33e1014ce301ee14d1e451df41a44352cf3e4554404d410f55407f1e4aa3a4fdaa44526f1e475e43131256f169f3bd3b0b6f4529f4514f4fcf1c4d0f1c4c8f441c4aef48ff473f42af3fef443c9f1c3a8f37cf1c042f2ccf042f2b5f042f44278f1c255f1b5f168f042f1c042f10af042f0bbf02ee5a44d5e451cf44d2e41c44fbf551c1e4d2e4d44adf55429f1e41c3a7f37bf1c042f2e4523f9a9a552b4f2e9a254f1b4f167f9a1c9a109f9a0baf4a09ee4fb5e451bf4462e4ba44faf55ab1e402e4744acf55428f1e4ab3a6f37afab5a04ee402e479a9a552b3f2e9a253f1b3f16,0xbf5547f51e453ff2a2a5518f40e95e4511f449eaa1e402e414410f55407f1e41eaa5a4e44a04ee49e3b1e4aaaa5e3b1e40e95511f0e41e951e254456532623225525445051909150ebb21e53e44a9055a94402e240a40a2552544505190915bbbb5e6b0a440ad9539f90e8a0e630e65e8a5e6908ee1a1bee6262fce6d0e98a548a5440e52e7a3adf383f7a3b0f8a9302f40a40e0a1b1b9f1b7a261f8a1bbf8a8a539f0e91e8a2e951a9543f969541f63a669d9538f95e30e1476f1196e31100e13b5f0e190e105e303ee73e1014ce303ee1d0e91e53aff382f411f55408f54458a3adfd8a0e9301f0a0a40a40a260f170f110f0c2f1bd1b0bff538f0e931a1a0e95542f1150542f97063f063f71331d9537f95e8003dbf0e010e010e090e060e0300491f5e090e811ee08e805ee0d0e9411f54408f54458ad383f8a1e53aef381f0e9300f40a40e0a25ff16ff1b10ef1bd10ff0c1f537f0e989d81542f9d2e9509540f053af0095e5944fbfb1e40a40a40a40a5492e0a440a4425ef16ef0a440a40a440e25d5063f5d505541e955da2a2a5d9536f94e3a907ee73e11b1b1196e3a6e72e100e11b0e190e100e130e168e100e143e1d1e92fff1e51baf1b1b0c0f0a0a1b41b1b54458a1b9fd8ad10efd0bff0a440a55536f0e92c3a3a919d77dada71e1b1151b1b94512f1e42e21e4255223abf380f205ee42552225cf1b8f16df,0x1e5662ecb0e61e43661ecb6641e64422552544502e612cee6be5440e2555e2550e250e430e52e4554542e56641e55e34b4f3e10e40e32e13bbf0e100e1010e45e303ee73e1014ce301ee13e544221e51e425d55e4268f175f5d2a550e43450e4550e4052e413311e55e80010e03baf0e040e010e060e032e0433f0046e8de05a4e04a5e08e803ee0ae5d525544224e404af50e4267f174f2a55d50e4845410e52e43e50041e51e3a544507ee71e17b3e10e43e3a4e71e17b7b0e100e1010e40e130e168e1010e43e13e5441bef2a3e51e4252a52a52a52e43e54541454e4550e4054500f254d2f224b3f25477f5223b2f386f6e240a40a05bf2505bf522265f1bdf173f2a22a112f2a0c4f0a440a9955454545448c48c0e5451e42554cf554af5546f2e553ef2a2a5522fdd590e40e91e47a7a3b1f385f7a9e490e40e9a264f1bcf172f9a7a9a111f9a0c3f06ee401ee95519f490e499544fff557a54454b2f55432f54455e49a552b8f5445263f171f2e545454542e5450e40e2554df554]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 586 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 278 [0x285104327751043275104320875104183274851043275104321a75a510432751043ca2778510432769510432751043268751d8043277951043274a510432751043a92751d9043279851043275104a832789510432751043299759510432751043f827510487d32710d5104327510cb4327b951043274951043275b51043279a51043276104326651043271043832629510432719510432782d5104327]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 586) (nx := stop_x_8) (dH stop_P 109 3069 [0xf10b0b0b7f1d3afa1d1095f1d107ef14b75a15a74b1eadea4d4d3a0b3a0b3a0b3a0bd1d1dd1d410b3a3a147470e470b3a3a1e716eea0e2feaea0baf9eeaddd1ddd12e0b0b6f1d3afa1d1093f1d107cf14b75a15a74b1ea0e2fead9d93a0b3a0b3a0b3a0bd1d1d91dd10b3a3a1d7d797d70b3a3a1e713eea0e2f2eea0b9f9eeaddd1ddd12e0b0b5f1d3afa1d1091f1d107af14b75a15a74b1eadeaddddd6efadddddddd0efadfafad053fd053fd053fd053f1efad053fd053f0bd0bd0bd0bdeaea0b0bd0bd0bd0b053fddddd5efa8818181810efadfafad053fd053fd053fd053f1efa1881eaead0eead0eead0eead4eeafafa0eea099f0eea082f0eea074f0eea053f0b0b3d0b0b3d0b0b3d0b0b3d2e0b108ff0b0b1079f14b35a15a34b1fafaeadddd5eea5efaeafaeadddddddd1eeafad1efad05ffd05ffd05ffd05ff3eea1efad05ffd05ffdddd3a33a33a33a3010101010101d0d0d0d033a3a2e06eead6eea077f2eead3d0d3d0d3d0d3d0fafad3ad0ddd3afa00eea4b05a05a04b0ea077feadddd3a060f3a060f3a060f3a060f010101010101d0d0d0d0060f3a3a2e01eead3eead3eea077f5eead0d1d0d1d0d1d0d1fa0d1d0fa10eea4b05a05a04b0eadea4d4d3a061f3a061f3a061f3a061f0101010101015a4e4b2e5a4e4b1e5a6eead5eea4b4b2e5ad0e5ad0e5ad0e5ad0e5afa0e5ad0e5ad0e5ad5a5a0eaea1e4b,0x5e4b9e5aea2e5ad5a03af125f03af110f03af440edf4a0d2f0bff0a6f03af4a03af09cf03af086f1e5a4d9d49d4ad4a9444addddd94d494add4a5a3e4bbe5a049f124f049f10ff94494a0d1f0bef0a5f049f4a049f09bf049f085f1e5ad0e5ad0e5a4b5a5afa0e5ad0e5ad0e5ad3e5ad0e5aea2e5ad0e5ad5a4ddd4d4b4b5ad4ad4ad2e5afa5ad444addddd2e5ad5add4d4d4add4a4b4b5e5a5e4b2e5a1e4b5a039f123f039f10efea2e5ad5a039f440ecf4a0d0f0bdf0a4f039f4a039f09af039f084f5a5a0e4b5a4d4d5a4a4a5a5a4a4a5a5a4a4a5a5a4a4a5a5efa4b4bbaba1aba1aba441a4a1e5a4a4a5a1efa5a4e4b5e5a5e4b1e5a0b3a0b3a0b3a0b3aea0e5aea4a4a5a1efa0e0b3a0b3a1e5a4d4d1a31a31a4430101010101015a4e4b5a5a4e4b2e5a00101010100cff10a3f02e10e5a1d5a5a1d5a5a1d5a5a1d5a5a1fa5a5a1d5a5a14b1e5a0d1ea1ea5a5a44d4dd8d8d4485a0d5a5a0d5a5a0d5a5a0d5afa0d5a5a0fa5a070707070707ae4b5e5a1e4b5a00707070700cef70a2f07ea5a5a0ea0d2e05a5a0e4b0dddd3a0b3a0b3a0b3a0bdd1dd1d1d10b3a3a1d7d7d7d70b3a3a1e712eea106f3eea0bcfceeadd0fcf1dd0e9f10b0b0b8f1d3afa1d1097f1d1080f14b75a15a74b1ea106feadddd3a0b3a0b3a0b3a0bdd1dd1d1d10b3a3a1d7d7d7d70b3a3a1e71eaea106f6eea0bbf5eea083f5eeadd0f9f1dd0e6,0xd8f80acf885e0ddd0ddd01dcf1b9f9fa819ef0d8fa01def1caf04b4bd05a0d5ad04b0d0ea0ea0091f04d4d1a31a31a443d1d1ddd1c9f41b6f1e3147472e4741e733131344130d7f10abf35e71ddd1ddd1d1c9f4fa31aaf1d3fa1d1b6f14b75a15a74b1d1ea1ea107cf1d0ddd0dd4d4d1c9f1b7f4d8d8d8fa019cf0fa8dd4d480d0d1caf1baf0d0d41c3f1c2f1c1f1e840405a04b05a04b0165f4014af0e4043e0127f0112fea0093f0ea0d000fff400f0f0eff00d6f80aaf885e0d9d91a31a3931a3d1d11b9f91b6f1ddd0e31ddd1ddd1dd9fa31a8f1d3fa1dd118cf7172f797149f731a1a1e715a14b75a74b33131313130d5f10a9f32e1ea1d1ea107af1e71ddddd5efa8818181810efa19affafa118bf7171f7164f7148f70efa1e710b10b10b10b10efa10a8ffa033ffa2e10b10b1d8d1d8d1d8d1d8d1fa19af0efa14b75a15a74b1d1ea1ea1079f1ddddd0d3d0d3d0d3d0d35efa19affafa030303031efa0d1efa18af0170f0163f0147f05a04b05a04b00efa3e03a03a03a03aea008ff0ea0d000d4ffa0c1f2efa5e04d4dd4ad4ad444addddddd44d4add4a4b4e5a4e4b2e5a1e4b5a043f126f043f111f043f440eef4a0d3f0c0f0a7f043f4a043f09df043f087f5a5a2e4b5a5ad0e5ad0e5afa0e5ad0e5ad0e5ad3e5ad0e5aea0e5a4b4b5ad2e5ad44d4dd2e5afa5ad4ad4ad444ad2e5ad5addddddd44d4add4a1e5a,0x57f4b3ad3a1e0b0b5f3ad4ddd4dd4d4d4efa250ffafad3efa243f1a21cf1ad1a1aaf419cf4d1a1faf1f9f41cdf41a1efa44a44a5a44b45a44b2e41efa44a44a0b3a0b3a0b0b0b6f4ea4d3a0b443a1efa0e0b3a0b3a0b443adddddd8dd8d8d8238f237f236f21bf0209f208f01e9f01c5f1e8193f192f0179f178f016af0152f1eba3e012cf12bf0117f116f0103f00f3f00dcf80b0f885e022ff209f208fdd1daf0dd1f1f0fa81a2f0d8fa0235f21bf04b05a05a04b0d0ea0ea0095f0dddd1a31a31a31a3ddd21af219f201f11f8f11ccf1045f0e3045f1191f7177f7169f7151f731a1a1e733131313130dbf10aff35e71d21af219fdd1e2f1dd1bef1fa31aef1d3fa1d201f14b75a15a74b1d1ea1ea1080f121af202f219fdd1f4f01d7f0ddddddddd8fa01a0f0fadfa8dd8dd8d8d821bf20af0d0dd20df20cf20bf01e8f01c4f03ff88003ff8dd5a04b05a04bd4b0190f18ff0176f175f0168f0150f1eba2e0eadea0097f0ea0ddd0012af129f0115f114f0102f00f2f00daf80aef885e0dddd1a31a31a31a3209f208f201f1ddd1f7f11cbf1e31ddddd1dff1dd1bbf1fa31acf1d3fa1dd118ef7174f7167f714ff731a1a1e715a14b75a74b33131313130d9f10adf32e1ea1d1ea107ef1e71d9d9d8d8d98dd80d0d1e7f1e6f1e5f1caf01b9f91e818df0173f0166f9014cf14bf1eba3e0128f0113f0101f100f00f1f900,0x69faa262f44aadd1e2f41d7f4dd24af23af227f20ff1fef441c6faa1b2f1a4faadd5a44b45a44bd4b445c45c16df44158f0e45c45c45c45c3b3b0fcf4ea4dd3b12ef3b119f3b440f4f3b0dff0c4f0b2f3baa3b09ff3b089f5c445c28ef28df28bf9dddddddd927bfbb268fbb9bb251f925cf9bbbbddfa9249f239f226f20ef91eaf1d3f91f1f9dddd1bbf9bb1b1f1a3fbb197feb180feb9eb157f95a94bdebebdd5ad4b9bbeb144feb142feb13afeb6b12df6b118f9104f6b9ea9dd6b6b0e6f96b0def0c3f0b1f6bbb6b09ef6b088feb075f6bebdddd0efa267f4efa248f247f1a221f220f1a1fdf1a1d2f1afa1b0f1efa196f4a17ef4a16cf4a156f4a1efa1a4a139f4a0b3a0b3a0b3a0b3afa0ddffa0c2f1efa0b0b3a0b3a0b3a0b3a0efadd258f3add25cf3afa267ffaddd1a1a2f3addd1a1acf3a4a4a5a3a5a057f4b3ad3a1e0b0b7f3a0efadd25ff3a255f3adddddd267ffafad7efad1a1aef3a1a0f3ad1a246f245f1a21ff21ef1a1fcf1a1d1f1a1efa5a057f4b3a5a3a4a4a195f4a17df4a16bf4a155f4a1efa1a4a138f4a0b0b0b8f3a0b0bd3a0b3a0b3a0b3a0b3a1efa0e0b3a0b3a0b3a0b3ad9d94efa250f0efa244f1a21df1a1fbf91a1cff1cef1a1efa194f4a17cf4a94a153f4a1efa1a4a137f4a0b3a0b3a0b3a0b3a1efa0e0b3a0b3a0b3a0b3addd3addd3a1efa250ffad1a19ef3ad1a1a8f3a4a4a5a3a5a0,0x2aef2adf2acf2a0f428ef28df27efcb26bfcb263f44cb24cf23cf229f211f1fff441c7fcb1b4f1a6fcb404af404af2e404af4cb404af404af7b130f7b11bf7b440f5f7b0e1f0c6f0b4f7bcb7b0a1f7b08bf7b4404af2aaf28ef28df2abf2a0f4cbcb258f4ddfa4dd1daf4dd1dff44b45a45a44b4dd1e7b0f9f4ddd29ff29ef28bf927df8a26af8a98a252f924bf23bf228f210f91ebf1d4f98a1b3f1a5f8a198ffb181ffb16ef9fb15af159f98afb145ffb143ffb13bffb1b12ff1b11af9105f1b91b0e0f0c5f0b3f1b8a1b0a0f1b08af1b076f1bfbd29ff29efd28bf98a8a25ff9ddfa9dd1f4f9dd1bef9fbfb5a95ad4b9dd1e1b0e9f929ff28cf29ef2a0f28ff4d4dd292f291f290fddfa4255f4aaaa27cfaa2]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 35 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x5104326]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 35) (nx := stop_x_9) (dH stop_P 109 62 [0xdddddfadfadfadfaddddddddfaddfad4bd4bd4bd4bfa4bd4bd4bd4beadeadeadeadeadddeafaeadead4bdea4b]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17318015638836342864
def wit : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [11]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 5) (p2 := 21) (p3 := 23) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129101__k13

theorem PEqualNP.Outside.V_meta_129101__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17318015638836342864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17318015638836342864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129101__k13.upper, PEqualNP.Outside.V_meta_129101__k13.lower⟩
