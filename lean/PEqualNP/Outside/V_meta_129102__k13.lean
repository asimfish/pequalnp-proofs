import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

-- Adapted from open-goat/pequalnp-proofs PR 142829 by davidmacro (Apache-2.0).
namespace PEqualNP.Outside.V_meta_129102__k13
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
def WT : Nat := 0xffffff00ffffff00fffff000fffff000ffffeeaaeeaaeeaaffffccccccccccccffffcc00ffffcc00ffff30f0ffff30f0ffff0cccffff0cccffff0c00ffff0c00fffaaaaafafaaaaafff0fff000000000fff0ff00f0f00000fff030f0fff030f0ffaaffaa00000000ffaa0000ffaa0000ffaa0000aaaa0000ff50ff50ff50ff50ff0fff00ff0fff00ff0fff000f0f0000ff0fff0000000000ff0f0f0f00000000ff0f00000f0f0000ff00ffff00000000ff00f000fa00f000ff00cc00ff00cc00ff00500050005000ff000f00af000f00fefafefafefafefafafafafa00000000fafa0000aaaa0000faaaffaafaaaffaafaaafaaa00000000f5f5000000000000f5f0f5f0f5f0f5f0f4f4f4f4f4f4f4f4f3fff0f0f3fff0f0f3c0f3c0f3c0f3c0f333f000f333f000f300f000f300f000f3003300f3003300f2f2f2f2f2f2f2f2f0fff0ff00000000f0fff0f0f0fff0f0f0ff00fff0f00000f0f0ffff00000000f0f0f000f0f0f000f0ccc0ccf0ccc0ccf0a0ffaaf0a0ffaaf0a00000f0a00000f00f0000f00f0000f000f0f0a000f0f0f000a000f000a000f0000000f5550000f0000000f0f0f0f0efafefafeeaaeeaae0a0e0a0f0f0f0f0dcdcdcdcdcdcdcdcd0d0d0d0d0d0d0d0cfff0000cfff0000cfcc0000cfcc0000cf0fcc00cf0fcc00cececececececececcf0fcf0ccf0fcf0cc40cc40cc40cc40c4c4c4c4c4c4c4c4c4c0c4c0c4c0c4c0c3ccc3ccc3ccc3ccc3c30000c3c30000c0f0c0f0c0f0c0f0c000f0f0c000f0f0c000f000c000f000c000ccccc000ccccbb00bb00bb00bb00bafabafabafabafabaaabaaabaaabaaab0b0b0b0b0b0b0b0afffafffaaaaaaaaafff0000afff0000afafffffaaaaaaaaafafffff00000000afafafaf00000000afaaffaaafaaffaaaeaeaeaeaeaeaeaeaa88aa88aa88aa88a2a2a2a2a2a2a2a2a0aaa0aaa0aaa0aaa000a000a000a0008c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a8888cccc8888cccc77003300330033005f005f005f005f005555550055555500555550005000500055554400555544005555050005000500555055505550555055005000500050005500110055001100545454545454545450f050f050f050f05000ff005000ff0050005000550055003cf03cf03cf03cf03ccc3ccc3ccc3ccc33f3f0f033f3f0f00fff00ff0f0f00000fff00005fff00000ff0ff000ff0ff000ff0f0f00ff0f0f00fcfcccc0fcfcccc0fcccccc0fcccccc0f5f00000f5f00000f0ff0f0f0f0f0f00f0f5a5a5a5a5a5a0f0f00000a0a00000f0c0f0c0f0c0f0c0f0c0c0c0f0c0c0c0f0affaa0f0affaa0f0a0a0a0f0a0a0a0f000f00ff00ff000f000f00000000000c00cccc0c00cccc05ff000005ff00000545444405454444054444440544444400ffffff0000000000fa00fafafafafa00f0f0f050f0f0f000f000f0ffff00f000f00000ffff000000f00000f0f0f0f000cccfcc00cccfcc00cc00cc00cc00cc00500050f0f0f0f000500050505050500044444400444444000a000a000a000a0000ff005500ff000000f3000000f3000000f0f00000f0f0ffffff00ff00ff00ffff00f000f000f0fffafafafafafafafff0f0f0f0f0f0f0fff00000fff00000fff00000f0f00000ffaafaaafaaafaaaffaabbaaffaabbaaff0fffff00000000ff0f0000ff0f0000ff0f000000000000ff00bb00ff00bb00ff003300ff003300ff000f00ff000f00ff00050005000500ff000000ffff0000ff000000aa000000fcf0cc00fcf0cc00fcccfcccfcccfcccfaff0000faff0000fafaaaaa00000000fafa000000000000faf0faf0faf0faf0fabababafabababafaaafaaaaaaaaaaafa00ff00ff00ff00fa00fa00aa00aa00fa00fa0000000000f8f8f8f8f8f8f8f8f555f000f000f000f500f500f000f000f500f000f000f000f3f0f0f0f3f0f0f0f3f00000f3f00000f0fcfcfcf0fcfcfcf0faf0faf0faf0faf0f50000f0f50000f0f0f000f000f000f0f00000f5f50000f0c0c0c0f0c0c0c0f0a0a0a0f0a0a0a0f000f0f0f000f0f0f000f000ff00ff00ee00ee00ee00ee00dc50cc00dc50cc00cc0c0c0ccc0c0c0cc0f0f0f0c0f0f0f0c0c0f0f0c0c0f0f0c0c00000c0c00000afffaaaaafffaaaaafaf0000afaf0000aafafafafafafafaaafaaafafafafafaaaaafaaafaaafaaaaa00fa00fa00fa00aa00ee00aa00ee00aa00aa00ff00ff00a0f0a0f0f0f0f0f08c8ccccc8c8ccccc88aa88aa88aa88aa5f5f00000f0f00005500050005000500550000005500000050ff000050ff0000500055005000550045444544454445443f3f00003f3f00003f330f003f330f003f0033003f0033003f000f003f000f003c303c303c303c3033f0f0f033f0f0f03000300030003000115511550000000010501050105010500fff00000f0f00000f0f0f000f000f000f0f0000ffff00000c0cff0c0c0cff0c0c0c00000c0c00000c00cc000c00cc000c000f000c000f000808cccc0c0ccccc05550000055500000505555500000000050505050000000005050000000000000500050005000500040444440404444400fff0f0f0f0f0f000ff0000f0ff000000ff000000ff000000ff00000000000000fafafafafafafa00f050f050f050f000f00000f0f0000000aa55aa55aa55aa005050505050505000000f000f000f00fffffffff0f0f0f0ffccffccffccffccff303030ff303030ff00aa00ff00aa00fcf0f0f0fcf0f0f0faaa0000faaa0000fa000000fa000000f0f0a0f0a0f0a0f0f0f0a0a0f0f0a0a0f0f00000a0a00000f0303030f0303030cfcf0000cfcf0000ccc0c0c0ccc0c0c0cc00ff00cc00ff00afafaaaaaaaaaaaaaaa0aaa0aaa0aaa0a0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0a000f000f000f00088888888888888885f550f000f000f005050505000000000500000005000000022222222222222220fff0fff000000000ccccccc0ccccccc0c00ff000c00ff000500ff000500ff00030003000300030000fc00fc00fc00fc00f0000000f000000055505050505050ffffaaaafafaaaaaffff505050505050ffff0c0cffff0c0cffeeeeeeeeeeeeeeff00fa00fa00fa00ff00ee00ee00ee00fafafafaaaaaaaaafa00ff00fa00ff00f3f3f0f0f3f3f0f0f3f0f3f0f3f0f3f0f3330000f3330000f0fff0f0f0f0f0f0f0f00000ffff0000f0a0f0f0a0a0f0f0f000f0f0f0f0f0f0f000a000a000a000cfcccccccfccccccafafaaaaafafaaaaafaaafaaafaaafaa5f005f000f000f00550055000000000055000000000000005050000055550000505000000000000033ff000033ff00003300330033003300330000003300000030f0f0f030f0f0f00fff0aaa0fff0aaa0ff00ff00ff00ff00f0a0f0a0f0a0f0a0f005f000f005f000a0a0a0a0a0a0a0a0000f0f05050f0f000004444000044440000000055550000fff0fff0f0f0f0f0fff0ff00fff0ff00ffaaafaaafaaafaaff00af00af00af00faffaaaafaffaaaaf0ff0000f0f00000f0a0f0a0a0a0a0a0f000f500f500f500f0000000f0f00000cfcccfcccfcccfcccf0f0000cf0f0000cf000000cf000000c000cc00c000cc00af00ff00af00ff00af00af00af00af00aaaaeeeeaaaaeeeeaaaaaaaaffffaaaa554444445544444450550000505500000fff0aaa0aaa0aaa0000ff000000ff000000f000f000f000fffff0f0fafaf0f0ff0fff0f00000000fc00fc00fc00fc00f0a0a0a0a0a0a0a0f000f00000000000babababababababaafafafafaaaaaaaaaaaa0000ffff0000a8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a03c3c3c3c3c3c3c3c0f0a0a0a0a0a0a0a0c0ccccc0c0ccccc050500000505000000ff00ff00000000fffff000f000f000ff000c00ff000c00f3ff0000f3ff0000f0ffa0aaa0aaa0aaf0a0f0a0f0a0f0a0dd55cc00cc00cc00cccc0000cccc000033330000333300000f0fffff0000000000ff000055ff00000000444444444444ffccccccffccccccff0c0c0cff0c0c0cfafaaaaaaaaaaaaaf3000000f3000000f0fff0fff0f0f0f0f000ff00f000ff00cfcfcccccfcfcccccc000000cc000000c0ccccccc0ccccccaa00aa00aa00aa0050005000500050000f0f00000000000000ff0000ffff000000f0f0f0f0f0f0f000aa00aa00aa00aa0000fafafafafafa0000cccc0000ccccffff0f000f000f005f000f000f000f00ffaaffaaaaaaaaaaff00f000f000f000fa00aa00fa00aa00eeeeeeeeeeeeeeee00f000f000f000f0ffaaaaaaffaaaaaaf000f000f0f0f0f055555050505050503f003f003f003f000ccc0ccc0ccc0cccfff0fff0fff0fff0aa00ff00ff00ff00a0a0a0a0f0f0f0f00fff00000fff00000f0000000f0000000500550005005500ffff0000f0f00000f0f0000000000000cf00cf00cf00cf00c000c000c000c0008888cccccccccccc444444444444444400f000f0f0f0f0f00000505050505050f300f300f300f300eeaaeeaaeeaaeeaaaaaafafafafafafa00f0f0f000f0f0f0fff0f0f0fff0f0f0f5f50000f0f000000000550055005500fffffafafafafafaf5f5f5f5f0f0f0f0c0c0ccccc0c0cccc0f005f005f005f0000cccccc00cccccc0055000055550000ffffffffaaaaaaaafafa0000fafa0000f3f30000f3f30000c0ccc0ccc0ccc0ccff000f000f000f00fa00fa00fa00fa0000000000ffff000030f030f030f030f03030303030303030f0f0f0f0000000000000ff00ff00ff00ffff0000aaaa0000faaaaaaafaaaaaaafcfcfcfcfcfcfcfc0f0f0f0f00000000ff00000000000000faaafaaafaaafaaaf5f5f0f0f0f0f0f0f0ff0000f0ff0000f0f0a0a0a0a0a0a00c000c000c000c000f0f0a0a0a0a0a0afcf0fcf0fcf0fcf0f0000000f0000000a0a0f0f0f0f0f0f0ff00ff0000000000ffaaffaaffaaffaaff00aa00aa00aa00ffffaaaaffffaaaa50500000505000000f0f00000f0f00000f00ff000f00ff000c0c0c0c0c0c0c0c5050505050505050fafafafafafafafafffff0f0f0f0f0f0c0c0c0c0c0c0c0c00000f0f0f0f0f0f0fafaaaaafafaaaaa5555555500000000ffaaaaaaaaaaaaaa5500550055005500cc00cc00cc00cc005555000000000000ff000000ff0000000f000f000f000f00f000f000f000f000ffffaaaaaaaaaaaaf0f00000f0f000005555000055550000ffff000000000000ffffffff00000000ffff0000ffff0000aaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0ff00ff00ff00ff00cccccccccccccccc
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
def s0_d_1 := dS 3 [0x302]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 2 := lowSearch s0_B s0_l_1 (by decide +kernel)

def s1_T : Nat := 7957419012188434030
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (17361641481138401520,2,[0,1],false) := mkSlice (w := 4) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(17361641481138401520,2,[0,1],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32,64]
def s1_QM : List Nat := [1,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 7 5 3 8 (ofL [4681]) (ofL [32767]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_2 := dS 8 [0x3c80392d303]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 1 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x3023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (dH s1_P 1 4 [0xd0d]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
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
def s2_d_3 := dS 4 [0x3023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 1 2 [0x1e0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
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
def s3_d_2 := dS 4 [0x3023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 9114861777597660798
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32,64]
def s4_QM : List Nat := [1,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 6 2 4 (ofL [1365]) (ofL [4095]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 := dS 60 [0x42e023d2d02382e023a2e0233c83a352e323344e233c3e233f3e2392d0e83313e0330a5e33034e33045e397d20d23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 15 = s4_d_2.length := by decide +kernel
def s4_d_3 := dS 60 [0x8a30240930243023a43c8024f83024c4d3024302e8492d30240c302457d30243020d2497d3024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 15) (nx := s4_x_2) (dH s4_P 0 18 [0xdddd00afddddd005fddddd000fd]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 12 = s4_d_3.length := by decide +kernel
def s4_d_4 := dS 4 [0x3023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 12) (nx := s4_x_3) (dH s4_P 0 12 [0xdddddddddddd]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 12442509728149187756
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 := dS 4 [0x3023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 4485090715960753726
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,2,[1,2],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,2,[1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32]
def s6_QM : List Nat := [1,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 7 5 3 8 (ofL [4681]) (ofL [32767]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_2 := dS 8 [0x2e83020d23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 1 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := by decide +kernel
def s6_d_3 := dS 4 [0x3023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (dH s6_P 1 4 [0xd0d]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 2170205185142300190
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,2,[1,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (3689348814741910323,2,[0,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,2,[1,2],false),(3689348814741910323,2,[0,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16]
def s7_QM : List Nat := [1,32,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 15 4 4 16 (ofL [4369]) (ofL [65535]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1]]
def s7_d_2 := dS 3 [0x20d22]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 2 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 1 = s7_d_2.length := by decide +kernel
def s7_d_3 := dS 4 [0x3023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 1) (nx := s7_x_2) (dH s7_P 2 5 [0xd10]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 3182967604875373612
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,2,[1,2],false) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,2,[1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32]
def s8_QM : List Nat := [1,2,16,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 31 3 5 32 (ofL [1057]) (ofL [32767]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_2 := dS 8 [0x92d02357d023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 1 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := by decide +kernel
def s8_d_3 := dS 4 [0x3023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (dH s8_P 1 4 [0xdd0]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 434041037028460038
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,2,[0,1],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,2,[0,1],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4]
def s9_QM : List Nat := [1,8,16,32,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 63 2 6 64 (ofL [65]) (ofL [4095]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 := dS 4 [0x3023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 1 2 [0x1e0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 2929636260306233512
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12249977906276641280,2,[1,2],false) := mkSlice (w := 9) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(12249977906276641280,2,[1,2],false),(18374966859414961920,4,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,32,128,2048,8192]
def s10_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1]]
def s10_d_4 := dS 5 [0x30214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 2 4 [0x1e13e0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 7992322441884626666
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (17294086455919964160,2,[0,1],false) := mkSlice (w := 12) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,5,[0,2,3],false),(17294086455919964160,2,[0,1],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(0,0,2)]),(2,[(0,0,1)]),(2,[(3,0,1)]),(2,[(0,0,2)]),(2,[(3,0,2)]),(2,[(0,1,2)]),(0,[(0,0,2)]),(2,[(3,0,1),(2,2,3)]),(2,[(3,0,2),(2,1,3)]),(3,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,16384]
def s11_QM : List Nat := [1,4,16,256,4096,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 13 13 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,9,3,13,23,2,4,5,6,7,10,14,16,8,11],[12,21,28]]
def s11_d_3 := dS 10 [0x783b3e14f83d3e24]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 13 2 [0x23]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 2 = s11_d_3.length := by decide +kernel
def s11_d_4 := dS 94 [0x78302825b7d3014b7d3021578b7d30157830b5e1578f0d302581e30215f83028153a3d0243a3d0215f83a3d025f8302c6e5e0d3021512e3021562e30215f892d3015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (dH s11_P 13 23 [0x1e5a0d2321a1a111e1a1d2321e30]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 16 = s11_d_4.length := by decide +kernel
def s11_d_5 := dS 30 [0x30282157830215f0d30215f83021592d30215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 16) (nx := s11_x_4) (dH s11_P 13 89 [0x12e0115e4a8a17a03a6a6a2a1d1e0a0e1515ddd0e0d3a1e0a11211e951e1dd002a1e9110d1e80e04ddd0e1dd041e800301e740e0d11d0d1e700]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
theorem s11_n_5 : 5 = s11_d_5.length := by decide +kernel
def s11_d_6 := dS 5 [0x30214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 5) (nx := s11_x_5) (dH s11_P 13 16 [0x10d9e6d11dd00d1e6]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 12304021926451391168
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [64,128,512,2048,8192,32768]
def s12_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 := dS 5 [0x30214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 1 1 [0x0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 3380566053639302890
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,3,[0,1,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192]
def s13_QM : List Nat := [1,4,16,256,4096,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 4 4 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[2,0,1,3]]
def s13_d_4 := dS 6 [0x3028215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 4 1 [0x0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 1 = s13_d_4.length := by decide +kernel
def s13_d_5 := dS 5 [0x30214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 1) (nx := s13_x_4) (dH s13_P 4 8 [0x30d9e29e1]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 210546495264129772
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (723401728380766730,2,[1,3],false) := mkSlice (w := 1) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(12297829382473034410,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(723401728380766730,2,[1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,6,7,9],[0,1,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,64,128,512]
def s14_QM : List Nat := [1,2,16,256,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,3,1,2]]
def s14_d_5 := dS 5 [0x30214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 4 10 [0xe317e06e213e0]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 623758066183571624
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,32,128,2048]
def s15_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 4095 4 12 4096 (ofL [68736258049]) (ofL [281474976710655]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 := dS 5 [0x30214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 0 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 4538571777592016636
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (6124988953138320640,2,[1,2],false) := mkSlice (w := 8) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false),(6124988953138320640,2,[1,2],false),(6148914691236517205,4,[1,2,3],false)]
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
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13],[0,1,8,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,4096,8192]
def s16_QM : List Nat := [1,2,256,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 3 3 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2]]
def s16_d_5 := dS 5 [0x30214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 3 4 [0xbee021]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 552825289704212396
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (1085102592571150095,4,[1,3,0],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (2459565876494606882,2,[2,3],false) := mkSlice (w := 1) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (723401728380766730,2,[1,3],false) := mkSlice (w := 1) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(14757395258967641292,3,[3,2,0],true),(1085102592571150095,4,[1,3,0],false),(12297829382473034410,4,[1,2,3],false),(71777214294589695,3,[0,1,2],false),(2459565876494606882,2,[2,3],false),(723401728380766730,2,[1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(3,[(1,0,1)]),(2,[(0,1,2)]),(6,[]),(0,[(0,0,2)]),(0,[(2,0,1)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,32,128,256,512,1024]
def s17_QM : List Nat := [1,2,16,64,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 11 11 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[1,0,2,3,4,5,6,8,7,9,10,11,14,12,15,16],[17,19,20,21,22,23,24]]
def s17_d_3 := dS 20 [0xf6da2d214a2d3dd3a143ccd3a1439dd3a14]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 11 1 [0x5]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 4 = s17_d_3.length := by decide +kernel
def s17_d_4 := dS 187 [0x72e30215c1e021bc5d7d0214d7d021bc5d7d3021530236d154bd02144bd3021580e3021592e30215f6d323a153203d3a1591e23a14a2d23a14a2d323a15f6d30215a2d0214a2d30215a0d383025a0d302bc5a0d35d3025a0d302b8d5a0d093215a0d323a15302ccd15f0d302bc5f0d302b8d509f0d3215f0d323a153029dd15a0dc4d02153fd30215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 4) (nx := s17_x_3) (dH s17_P 11 60 [0xe8310400a0012a055660655d0990e6d0e6212909059705712330a6623ad3821ad0e8]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 32 = s17_d_4.length := by decide +kernel
def s17_d_5 := dS 64 [0x38302153021bc535d302153021b8d5093214323a143023a15a0d30215f0d30215c4d3021557d30215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 32) (nx := s17_x_4) (dH s17_P 11 228 [0x2240e2ca40e241001d334220e40e20101223d31a3dddba6a100110aa41120d0e0dd00e30011d0020e01e10300d9a5a011e258a54a1e21e123e10d0d1e20e177a72ad700dd0e26220d041101010e02e130303d0d551001dddddd0e343a30a0a3321ad210010e4d4ddd4433883324d210013422d1e324d743310012210102e505020523311]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 11 = s17_d_5.length := by decide +kernel
def s17_d_6 := dS 5 [0x30214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 11) (nx := s17_x_5) (dH s17_P 11 26 [0xd2d2d1d12d1dd13d3d3d321d31]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 553388248247699374
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s18_B s5_B s5_L (by decide +kernel)
def s18_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false),(3689348814741910323,3,[0,3,2],false),(14757395258967641292,3,[3,2,0],true)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5,7,8,9,10],[0,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32,128,256,512,1024]
def s18_QM : List Nat := [1,16,64,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 3 3 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[1,0,2]]
def s18_d_5 := dS 5 [0x30214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 3 6 [0x5ee10220]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 12316407014408104684
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s19_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 := dS 5 [0x30214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 0 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 774630955838081728
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (9838263505978427528,2,[2,3],false) := mkSlice (w := 3) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false),(9838263505978427528,2,[2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [64,128,512,2048]
def s20_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 2 2 4095 4 12 4096 (ofL [68736258049]) (ofL [281474976710655]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1]]
def s20_d_4 := dS 5 [0x30214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 2 3 [0x4e01]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 786453085251308266
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,32,64,128,512,2048]
def s21_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 := dS 5 [0x30214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 0 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 1079191527864536826
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s22_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (4919131752989213764,2,[2,3],false) := mkSlice (w := 2) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(4919131752989213764,2,[2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s22_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 2 2 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1]]
def s22_d_4 := dS 5 [0x30214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 2 4 [0x3e011]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 200976200024851146
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s23_B s5_B s5_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(71777214294589695,3,[1,0,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,64,128,512]
def s23_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1]]
def s23_d_3 := dS 10 [0x7fd3024c4d0214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 2 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 2 = s23_d_3.length := by decide +kernel
def s23_d_4 := dS 5 [0x30214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 2) (nx := s23_x_3) (dH s23_P 2 4 [0xd1d0]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 481329554681366190
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s24_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (1080880403494997760,2,[0,1],false) := mkSlice (w := 8) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s24_B s5_B s5_L (by decide +kernel)
def s24_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false),(1085102592571150095,4,[0,1,3],false),(1080880403494997760,2,[0,1],false),(14757395258967641292,3,[3,2,0],true)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(0,0,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,5,7,9,10],[0,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,32,128,512,1024]
def s24_QM : List Nat := [1,16,64,256,2048,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 5 5 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,2,3,4]]
def s24_d_3 := dS 10 [0x343e024303dd14]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 5 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 2 = s24_d_3.length := by decide +kernel
def s24_d_4 := dS 17 [0xf0d30240c3021597d30215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 2) (nx := s24_x_3) (dH s24_P 5 8 [0x4400d01d]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 3 = s24_d_4.length := by decide +kernel
def s24_d_5 := dS 5 [0x30214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 3) (nx := s24_x_4) (dH s24_P 5 18 [0x5e02e120022d00e12d33d]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 12385087956713516
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s25_B s9_B s9_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,5],[0,1,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,32]
def s25_QM : List Nat := [1,2,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 8191 3 13 8192 (ofL [67117057]) (ofL [549755813887]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 := dS 5 [0x30214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 1 2 [0x7e0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 215613122155512574
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,16,32,64,128,512]
def s26_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_3 := dS 5 [0x30214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s26_P 1 1 [0x0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 3828169772757967904
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,2,10),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (18374966859414961920,7,[2,4,0,1],false) := mkSlice (w := 8) s27_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (6148914691236517205,5,[3,1,4,2],false) := mkSlice (w := 0) s27_B s10_B s10_L (by decide +kernel)
def s27_Z : List SliceD := [(18374966859414961920,7,[2,4,0,1],false),(6148914691236517205,5,[3,1,4,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(2,0,2)]),(1,[]),(0,[(1,2,3)]),(0,[(3,2,3)]),(0,[(1,0,2)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[5,10,13,14,21,24,26,28,29],[0,1,2,3,4,6,7,8,9,11,12,15,16,17,18,19,20,22,23,25,27,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [32,1024,8192,16384,2097152,16777216,67108864,268435456,536870912]
def s27_QM : List Nat := [1,2,4,8,16,64,128,256,512,2048,4096,32768,65536,131072,262144,524288,1048576,4194304,8388608,33554432,134217728,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 6 6 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[2,0,1,3,4,5]]
def s27_d_7 := dS 6 [0x302145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 0) (nx := []) (dH s27_P 6 11 [0x10ee13e20504030]) s27_cfg (LevelN_nil true s27_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 3850705706683495536
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,2,10),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (14757170082422194176,4,[2,3,0],false) := mkSlice (w := 18) s28_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (280375465148160,3,[2,1,0],false) := mkSlice (w := 8) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (18374966859414961920,6,[2,4,0,1],false) := mkSlice (w := 8) s28_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (18374686483949813760,3,[1,0,2],true) := mkSlice (w := 24) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (6148914691236517205,7,[2,3,1,4],false) := mkSlice (w := 0) s28_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (18446462603027742720,6,[2,3,0,1],false) := mkSlice (w := 16) s28_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (281470681808895,4,[2,3,1,0],false) := mkSlice (w := 0) s28_B s21_B s21_L (by decide +kernel)
def s28_Z : List SliceD := [(14757170082422194176,4,[2,3,0],false),(280375465148160,3,[2,1,0],false),(18374966859414961920,6,[2,4,0,1],false),(18374686483949813760,3,[1,0,2],true),(4919131752989213764,4,[2,3,4],false),(6148914691236517205,7,[2,3,1,4],false),(18446462603027742720,6,[2,3,0,1],false),(281470681808895,4,[2,3,1,0],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_7
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(0,0,3)]),(4,[(0,1,2)]),(2,[(3,0,3)]),(5,[(0,1,3)]),(6,[]),(6,[(3,0,1)]),(5,[(3,0,2),(2,3,4)]),(5,[(3,0,3),(2,2,4)]),(5,[(0,0,2)]),(6,[(0,0,3)]),(5,[(0,1,2),(0,1,3)]),(5,[(0,1,2)]),(2,[(1,0,3)]),(5,[(3,0,1),(0,1,3)]),(5,[(0,0,1)]),(5,[(3,0,2)]),(5,[(3,0,1)]),(5,[(0,0,3)]),(6,[(0,0,1)]),(2,[(2,0,3)]),(5,[(2,1,2)]),(4,[(0,0,2)]),(5,[(1,0,2)]),(5,[(3,0,3)]),(5,[(2,0,2)]),(5,[(0,2,3)]),(5,[(3,2,3)]),(5,[]),(5,[(2,1,3)]),(5,[(0,1,3),(1,0,4)]),(5,[(0,1,3),(2,2,4)]),(5,[(0,1,3),(2,0,4)]),(5,[(0,0,2),(3,0,2)]),(6,[(3,0,1),(2,3,4)]),(5,[(3,0,1),(0,1,2)]),(5,[(1,0,2),(0,1,3)]),(5,[(0,1,2),(1,0,4)]),(5,[(0,0,2),(0,1,3)]),(5,[(0,0,2),(2,1,3)]),(5,[(0,1,2),(2,0,4)]),(5,[(0,0,1),(3,0,1)]),(5,[(3,0,1),(2,2,4)]),(5,[(3,0,2),(1,3,4)]),(5,[(2,0,2),(3,0,2)]),(5,[(0,1,3),(0,0,4)]),(5,[(0,0,1),(0,2,4)]),(5,[(0,0,2),(0,3,4)]),(5,[(1,0,2),(0,1,4)]),(5,[(3,0,2),(2,1,4)]),(5,[(3,0,2),(0,1,3)]),(5,[(0,1,2),(0,3,4)]),(5,[(3,0,1),(2,3,4)]),(5,[(0,0,3),(2,2,4)]),(5,[(0,0,3),(0,1,3)]),(5,[(3,0,3),(0,1,3)]),(5,[(0,1,3),(0,2,4)]),(5,[(0,1,3),(3,0,4)]),(5,[(0,0,2),(2,1,4)]),(5,[(0,0,2),(2,3,4)]),(5,[(0,0,2),(0,1,2)]),(5,[(3,0,1),(0,2,4)]),(5,[(3,0,2),(0,3,4)]),(5,[(3,0,2),(2,1,3)]),(5,[(0,1,2),(2,3,4)]),(5,[(0,0,1),(2,2,4)]),(5,[(0,0,1),(2,3,4)]),(5,[(3,0,1),(0,3,4)]),(5,[(0,0,3),(3,0,3)]),(5,[(3,0,3),(1,2,4)]),(5,[(0,1,3),(0,1,2),(1,0,5)]),(5,[(0,1,3),(3,0,1),(2,2,5)]),(6,[(0,0,1),(1,2,4)]),(5,[(0,0,2),(1,0,2)]),(5,[(0,0,2),(2,1,2)]),(5,[(0,0,3),(2,1,4)]),(5,[(3,0,3),(2,1,4)]),(5,[(3,0,2),(1,3,4),(0,1,5)]),(5,[(0,1,3),(0,0,3),(2,1,5)]),(5,[(0,1,3),(0,2,3)]),(5,[(0,0,1),(0,3,4)]),(5,[(0,1,3),(0,0,2),(2,1,5)]),(5,[(0,0,2),(0,1,2),(0,1,3)]),(5,[(3,0,1),(0,2,4),(2,3,5)]),(5,[(0,1,3),(3,0,1),(0,2,5)]),(5,[(3,0,2),(2,1,4),(0,3,5)]),(5,[(0,1,2),(2,0,4),(2,3,5)]),(5,[(0,0,1),(2,2,4),(2,3,5)]),(5,[(0,1,3),(3,0,3),(2,2,5)]),(5,[(0,1,3),(3,0,4),(2,2,5)]),(7,[]),(2,[(2,0,3),(1,2,4)]),(5,[(3,0,3),(0,2,3)]),(5,[(3,0,2),(0,1,3),(1,4,5)]),(5,[(3,0,1),(0,3,4),(2,2,5)]),(5,[(0,1,3),(3,0,3),(2,1,5)]),(2,[(0,1,3)]),(2,[(2,1,3)]),(5,[(3,0,2),(2,3,4),(2,1,5)]),(5,[(3,0,2),(2,1,3),(1,4,5)]),(4,[(2,0,2),(2,1,3)]),(5,[(0,1,2),(0,1,3),(2,2,5)]),(5,[(3,0,1),(0,1,3),(1,0,5)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,5,6,10,12,13,14,20,21,22,24,26,28,29],[0,1,2,3,7,8,9,11,15,16,17,18,19,23,25,27,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,32,64,1024,4096,8192,16384,1048576,2097152,4194304,16777216,67108864,268435456,536870912]
def s28_QM : List Nat := [1,2,4,8,128,256,512,2048,32768,65536,131072,262144,524288,8388608,33554432,134217728,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 107 107 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,3,2,5,7,10,6,9,4,14,17,24,23,8,107],[108,11,38,119,126,18,113,136,144,166,199,13,109,110,114,117],[118,122,123,129,131,132,135,149,165,176,193,288,76,112,115,116],[125,127,133,145,156,157,162,167,206,216]]
def s28_d_3 := dS 45 [0xffd021400e0214388ad3043804a9b473dda248404aa94843051da943da271d49ad32484]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s28_P 107 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 9 = s28_d_3.length := by decide +kernel
def s28_d_4 := dS 671 [0x3c3d01d2485ab3c5d215f0e302156c024a485024a19b5028dd4815d0e30215024a181d573d0992158ad30215028dd145e0e302153c3d4b2485ab321d215ab3825d3053831cd04853830fcd4853873d0248530e4e248538311d09b53815d30485383088d4853830999b538024a4853834b248538321d248538301d2485383c5d24852b3da24853da24881d58fd38302538ead02485c93f3d24853a3e21456c024a4538024a45cc30222d53830226d541e3214531e30215cad302485aad302485e9d302485301d68248530e3e248536808d248537d368248568024a4852b7c3682536828d24853688cd248534b6824853c3d02485f9d302485302edd4853815d30459a34b145199a30453830e3d253680207e59a3012d157c30a94853099a94852930a94853008a948532c0a948551e3014538302a8d53682a8d48a32a94852b3d3d3c25303ce3d252b33c2485cc33c2453830d3d2538d2d024853830271d53680271d58a32171d59a30ea1582d32ea1530251d22d53830251d53680251d527d302db5302db22d5c98a32485c930a94853012da915c93da2485c930271d5c930222d5c930251d50930a948530eaa91530dba945093da24853da23a48573dc8248159a3c8684853c82a94859ad321453c868a94853c80a94853c8203d48582d32481582d393e2152bdc32485dc324881d53c82171d5093c8222d5c93c82485]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 9) (nx := s28_x_3) (dH s28_P 107 55 [0x8a0052f3c4c2c4cdcad00ca006ffd3cd00d0112c3b027700d016a02b05a2b2b8a16a8a01edd0ed0e01]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 112 = s28_d_4.length := by decide +kernel
def s28_d_5_0 := dS 1236 [0x83680a94632c680248632c0a91462b8a3248163021a8d5388a302486cc8a321468a3682485388a3682468a32a9146383018d2163018d2821630d3d3c259a303c24632c03c246303c248538303c246303c2824630d3d21530d3d3c216d2d02481538d2d02146d2d02821461ad30215091ad30216302171d509302171d609383024860936802486099a30146098a3248160982d3214627d3021538302ea1630282ea16302ea46d1636802ea1662d302ea1627d0930216098a32ea160930222d50930222d160934b21461fd302db1630251d1530251ddb1638302db4636802db468a32db1460930251d16302dbea16302db1a6d6c9302485c93024846c98a3214630212d15c930212d16c9302147e6c930a9146c93da2146c909302486c9302ea16c93021a6d6c9302db460930212d160930a9146093da214630203d485383023a4863830203d463da23a1462b3c8248163c8248181d62b3c82146383c8024863c8236d1463c8285e1463c86824853c86824846383c8682469a3c8681463c82a91463c868a91463c868024863c80a91463c823a48163c8203d14682d3214582d3c8214662d3c82146dc302485dc3024846dc3028246dc3680246dc3c802486dc3c8682463832c02469a32c0146cc32c2146dc32c02469a3c80146cc3c8214643d093c8216093c824816093c82ea16093c821a6d63c82db146c93c821463c802ea16,0x23e028214630226d15cc30226d16cc302157e6cc3830246cc7ad321463028226d1632c2ddd146abc1d3021638c1d302486cad30214630275e1463f7d02485383f7d024630cd024816aad302146363e0214630246d4816e9d30214630265e1463008246d163d1d0219b6383d1d02486302ecd15302ecd36d167c36802486ab3680248636802489b636809924862b36824852b3680248636824881d5368024846e6368029b46293680248634b6821463c3d021463004e21463680082486193680246f9d302146302edd14636802e9467c3680246383da6824638368f3d2463845d30246373e0214630295e14645d3680248638311d024615d30214630288d146311d6802486299a301469a3008146389a3024630e3d2159a30e3d2169a302167e69a36802486389a3680463680e3d216c936802486c99a301463680212d16302a9485302a948462930a91463008a914636802a94863]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5_0 : LevelN true s28_T 5 s28_d_5_0 := levelStep_fast (nl := 112) (nx := s28_x_4) (dH s28_P 107 545 [0x110b5f11e05bf0d10b5f9c0b4fdd0d30fb0b2fd110e0fb12e7100b1f1dfb11d110e0113e01af000aafbcd0fa00e20d0d0e2d03aaceb77dd202069f200d2177203e20d11000ff00ff770e2003009bfdc0fadcc1d01003009afeb0a4f0a1f0d10d0027f110a3f0d100200dd00a0f4d2e11e05af093f10109a0d01a1a0abcb0409ef098fcbd082f22ddab5db0e1a3db6c6b4c3e04af009bf09af1d0d035cab099f099f55dd092f12e0097f200096f21e72eadba08ffbb49c0e0bbdb3e700d20401a000ff70e0027f4d1eaea11e0d2e7d09c1e031d4e7ea0dd11e012e71e008ff05ff3e7d00067f0e1067f1022002008ef2208df08cf2b0e061f2012080f2b7bdad556ccbd45508bfbbdca08af0066f0e1066f1dacbd07cf086f10e0d0e06a051f051fd227c000a06a0e051f068f8c227c120a008c0e1da11cb1e059faa086f0d0d08b01aa2d01d01bb5a058f058faa0e07c1aab49b058f058f00d05b111e057faa0082f7c18add8b0d8a0aad5a06c7b1aa207cfd18ad08b00ddd0d8a0e051a0e04b1e755079f0d5b06ff010a3bd15a2a000e0a9a5a6b5c22005a1e41e056f77002a2adddd04c53d4bcad0d1e9d0e0dd055f055f000e45055f055f1e05a16e05ad0e0d00d01]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_1 := dS 588 [0x301d24815301d0248163c5d24815ab7c3021632cd024816308d0248163099219b637d3024816024a4815ab25d3021631cd024816302fcd48162b7c302163028d24816302dcd481670e3024816308cd2481630992181d673d024815311d0219b615d302481630288d481632cd02146308d021463028d2146302dcd146ab29302162b29302163031d248534b24815bad34b21463c3d4b214634b024816bad302146321d248153008219b6321d082151930248562d302481630255e14662d2930216ab3830485ab383024863830489b538302489b63825d3024862b38302486383024881d638311d02486383099248638302482ed6ab38302462b383024638293024863834b214638321d2146383008248620e30214638302e9486301d2145301d021467c38302486383031d24638301d2146383c5d21463da024853da024846383da0248607d3830248607d3da21463830f3d2486383014e21638ead02146c938302486c93f3d21463830212d1634b282146321d282146353e0214637d302146024a14519302824602824a146388c302463830992463024e28216]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5_1 : LevelN true s28_T 5 s28_d_5_1 := levelStep_fast (nl := 112) (nx := s28_x_4) (dH s28_P 183 308 [0x110c0f11d1e05df10aff0fa000bff10d9f15e700d6fc1020adf010c4fd0d6f0acf0eb0e1d11031f0c3f11d10abf10d3f0ccf00d1f0cbf0b1f1fb110caf0aaf00d4f226000a9f7d03a211620610a8f3ad0d2fd000c9f22d2e0078f1e70bd0c6f010010c5f220e9d10cdf3a3a0d110e011fa0e063f1000c2f11ec1e05cfdcc01dcfa1000c1d15e700611005e01af0011052f052f0e311eb052f11eb11000ccf0e212210e20b06af2310c4f220c4f0e2ddd0fb0b1f20bef0e2dbad600bdfddd00d2bad1e26631330c2f0c00dd1020e10e062f1620c0f0bff00dd10dd7b079f000e59b3e04bf8a09b550b9fdea0bbfba40bafead9b0bafda61ad0dda02e1031fd112c0b7f112c112c0b7fd0]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5 : List (List Nat) := (s28_d_5_0 ++ s28_d_5_1)
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := (LevelN_append s28_l_5_0 s28_l_5_1)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 266 = s28_d_5.length := by decide +kernel
def s28_d_6 := dS 957 [0xd30214662d300821473830248538302484638293021473830082147302e914638302e91477c3021467c383021473da02146383da0214707d383021473830f3d2147c938302147293028214730280821478c3021468c302821473099214630992821473830282467ad30282147cc302146cc3028214730282ddd14732c0282147c1d3024816c1d300821638c1d302147c1d302821473f7d0214630cd0214630246d1463d1d024816293d1d0216383d1d021473d1d0282147383e0214630236d146368024853680248462936802147368008214738368024645d30214645d36802147311d02146311d68021479a3021469a36802147c936802147302a914636802a914732c68021478a3024816388a3021478a302821478a36821463018d215303c245303c2146d2d0214543d0930216093024816093024814709293021470930082147093830214709302821470936802147098a32146302ea15302ea14609302ea1609302ea147093021a6d60ad3021460ad09302147302db14609302db147c9302146c9093021473023a481630203d146383023a147302823a14743d3c802163c80248163c80248147293c8021473c80082147383c8021473c8028214735d3c821463c86821463c868021473c823a146dad302146dad3c8021473fbd021463fbdc802147dc302146dc3c80214732c0214632cc802147093c82146093c802147,0x7c3024816ab30248163024819b630992481625d30248162b302481630248181d6311d024816ab30214630219b462b3021462930248163031d214634b214534b021462934b21462934b02147321d214529321d21463008248162930082161930214662]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 266) (nx := s28_x_5) (dH s28_P 107 2150 [0xe0ca043f2e50e0ca0e043f021f50043f043f1e0dd1e00bcf550bbf0b9f003c1e036f1e530a3f509bf0abf1fa2d2d10043c0e036f4a010013cc12210adf011e01100ddb00b6f60a9f300e50b5f3a1add096f0b3f00a8f0e40e50d3e030f1e0025f0e0fb1e0dc0a1f00030f030f080f0dd0e10abf1d11d00d1010d0d0107a05a03ee7a8e10019e06e7a1dfad0006ff1e7aeb1109af2e05a06ff1e7a0010e0d0d0e03b1e02ff7a07a0a4f22099f000a03b1e02ff110e042f17a3e1000a010e042f1107a0d055100d0d1d5098fd501e5d5544d2b4e035f4a0ddd5098f32b55dd5d6a0e041f5d1d0e0d15098f1ad4d0e041f4adddd56ad0dd30e03300094f1a00201093f1a053e0082f07e028f00d01a3e0092f1a51a1a34e09b4e034f4ad3d3055d01a5440ca001e40e0ca4e02bf021f44e002bf02bf0008df0e408af4bbdd03c082f06c4079f2e412210053c6e02af4a0e0a089fd0100107cf112210a010a000aaa012e0dda39a06a2a4b08b302e433000e04ef4019f019f00400dd004ef04ef44dd4d41e0d6add078f0e4006a1e43e040f010f010fd004cd7b550e40d0e0d0025fd0d002e04df011011e00e03ff4e11e00a011e00e03ff4a0a010a000e12e03e10e014e033f4a0a100d044dd44d4d0e03ef4100145c033040e50e03ef4add45c06a0e4d4100145c2ad5d4e032f4ad4dd3dd001e025fd0a0a0ddd002e025f0e0d00,0x9a5bd8b2a0e0115f1d10014e7112f10331e1033100110f010df3e70e10114e01af10e010af0e07a12e01afd111f310010cfd00110ef0d0e0d1101d13e05e110cf110ef9e90d7e0d11dbe90d1e07a00b4fd11d0e0d01ee900108f11d00110e06e100e10101001e053f1000e100e100060f110110110e0111e0060f060fd30ecf0110011001011e43e01e4be9552e0d0d3e56e008cf1e008cf5e9dddd0ddd00e9f0d0f00bbf008afbb0e08d0e9f0e2f0a3f0dff0dcffc0d6f0e304ee00ff7330fcf000f8f0f3fd2e020e0089f0edf2e00e9f2e0cc0dbf337e00ffd010e8f0daf30f3fd0d1d1dd3100e7f0d9f1dd10cffda0f0f0ecf0e6f0e1f0d7f9a333e027fdd33d00d9a0e00b027f027f1101d1000e044f0e11e0d1d11e00e044f1d010e00e10d1001100d1d1014e037f1d100202a2add2ad2a2a0baf4c3e02cfd1d0e0d1000caf0e2a046b30030e02cf9ddcb0def6bd00301a1addbcd00a8f441a1add1a10010330dd1a1abc5ec01e1a3ec096f086fab7e029fd03d038c2abc0d5fd6bd7b55000d2f2a000d0f2a0d00b9f7e700c8f2a00e3000c5f100d20040e04a4a000c3f700d0cff0cdf60b3015f0c2f00a1f42ad00ccf3a0c6f44330013f0c00d02ad2a1e00a1fd5e90e00e30401a0010f90e0d11d1e00c5fce0ce900ee0d0d0b2ad0bee96e0d02ad2a2ad2e0d0d002a0e400ee94a1e0d2e0d05ff05ffd08ee90e01df4,0x3ff11d0e10fcfd11e03bf158f5e1330e100157f154f10152f0110e03bf0e1d113a1136f1105e11e3a10100faf2e050f1190a0a00d1100113ef11128f1001d11d00e0a03ee00cf0d2e0100fbf00adf00a1e0d110faf1e0118e00cf9110a0a110a10e00cf4e12e00e00cf10a1010012e0d2e0150f013df11127f0fee93e01100111e00e049f100150f3e1000a010e049f10013cf1e1d14ff11332e1330e10110f8f0e014ef014e03af0e10014cf11e048f110e00e10d01048f048f11d0e161123f1610f7f0e04ff1104e103101000f6f04ff04ff190d14cf3e0aa1e039f7a00b2f1e0d110f6f1e0110e039f9d1e100137fdddd143fdddd0d2f0bcf093f08dfbebad668d137f0e3133f131f130f12ef0a3f12bf3eba3313ff6613cf2d21c115f66108fd0ecf3eba13af2e6137f1c1e611132fccbabad136f3dd101001d31c0126e1610311610f4f0d014e038f1d31c61011616110f3f0e047f2e121dd10e0110e047f1d16d2dd044dd48a8a44db9c10011e403305ac6e02ef9d0f2f39a12ffac0dd0092f55d6d30b0f1fd015f4012afdacdd60a9f1a0012dd123f3101000e13a1121f13a10e046f4e13001d0010e046f13a1121f00e13a1c2e12113a0d010e054f11919d1054f113a1cd20013fddd3311af9a1e02df332e02df119f0d3a0c6f44013fd5511af0e50d1f4b0e045f5d1d0e0d11e5300445b0e045f9dd5bd3a050117f,0x11137f11171f0e1105f168f11e03df158f1e121dd10d0110e03df12214bf214af221d0e2104f16bf20e024f2822332e211d0020e024f2102034e211149f2148f1e2116ef020d2103f2161f4e022f211143f1e1d14ff1e1211102f1163f0d011e031f14a14ad1031f100147f1d10014e7112f0e10d0d3e70e0146f2d0e2101f2100f10010d4fea0e023f223223e0d2d2110e023f23010081e200d00d145f22d1e00fff20e010008ffd77004a2e7200144f11d10e9f0e13e0d1d1214e03cf122115af0e2141f22116f20e024f232e2102e2011d0020e024f1e2037e21151f110e2109f020d20fdf4e022f0e2159f0140f2001e2008ef0e023f23225e0d2d2110e023f9001]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 130 = s28_d_6.length := by decide +kernel
def s28_d_7 := dS 103 [0x43d3021530248153024814629302146300821463830214630282146c1d3021463d1d0214635d302146368021468a302146093021463023a1463c802146]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 130) (nx := s28_x_6) (dH s28_P 107 597 [0x5e30097f07cbe021f32e82e01e021f1e830d4f2e3dddd1e30aef3dddd09ff096fabaa03ee4a38805e30e00e1f1e800d9f80d3f2e3ec1d2d20c3f10bbf1e800b4f00e300adf300d200dc10db06c0dee4a8800d0e80e0fc80d2f110b88000b3f00100acf0094f007cf03ee01cf016ffc8d13131ec10e0dddd00d0d0089f13e01cf1b18800d8fc2e800d1f110c6f8d8d1305ef310c3f05ef0e00baf0e80e0100abf0093f08b00dd004b05ef0bee016f2e3dd33d66d2e30c30b9f660b2f1e30aaf309ef092f9b7b03ee015fdd1e6dd30c1e3dd0d0d8cd5e015f3e3d3a3ad0c3e3dd1e3add3d1e30b8f3a3a0b1f1e3bc9c080f079f0ddd0d3bd0bee013f1e0d2e0d0d065f065fdce0de01ff4e0d0e030e0d0e0d3e02e01ff4e0d0d2e0d064f064fd03ee030e0dc0e0089f0e04b1e004ee01ef2e01b02e32e01e31e037e0078f004ee019f6e0010f00d0e0d3e02e019f0e00e300dd33d00dd2e33e00e400ac0ea09a6bdd1e0dd0e0dd8cddd3bd0e40dee010f1e0d2e0d2a2ad7e0d008ff3e002ee01df2e0d2e082e0dd1e0341e01b2e01b1b1e0d01df1e05d00ddd00dd55d2e050dd1e06a5a03ee014fdddd0080d0dddd1e5dd0e01b6a5a5e014f1e0d8e040e0d2e0d1a1ad0014fde05b0009ee01bf1e04d00ddd00dd44d00e0a00d040dd006a5ad00dd1e0dddd1e4dd0e0014fdd0dee1b]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_x_7 := toC16 s28_d_7
theorem s28_n_7 : 15 = s28_d_7.length := by decide +kernel
def s28_d_8 := dS 6 [0x302145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_8 : LevelN true s28_T 8 s28_d_8 := levelStep_fast (nl := 15) (nx := s28_x_7) (dH s28_P 107 28 [0x3d83ddd88dd33dd88dd33ddddd03ee020f]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 9 := lowSearch s28_B s28_l_8 (by decide +kernel)

def s29_T : Nat := 1104892981536972368
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (3689348814741910323,7,[3,4,0,2],false) := mkSlice (w := 0) s29_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (6148914691236517205,6,[1,2,4,3],false) := mkSlice (w := 0) s29_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (14757395258967641292,6,[3,4,0,2],false) := mkSlice (w := 2) s29_B s18_B s18_L (by decide +kernel)
def s29_Z : List SliceD := [(3689348814741910323,7,[3,4,0,2],false),(6148914691236517205,6,[1,2,4,3],false),(14757395258967641292,6,[3,4,0,2],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[4,6,9,10,11,12,14,16,18,20,22,24,25,26,27],[0,1,2,3,5,7,8,13,15,17,19,21,23,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [16,64,512,1024,2048,4096,16384,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728]
def s29_QM : List Nat := [1,2,4,8,32,128,256,8192,32768,131072,524288,2097152,8388608,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 3 3 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2]]
def s29_d_7 := dS 6 [0x302145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 0) (nx := []) (dH s29_P 3 6 [0x9ee01e203ee1]) s29_cfg (LevelN_nil true s29_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def s30_T : Nat := 1104875045753540096
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,9,13),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (280375465148160,3,[1,0,2],false) := mkSlice (w := 8) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (5787213827046133840,4,[1,4,3],false) := mkSlice (w := 4) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (4919131752989213764,4,[3,4,2],false) := mkSlice (w := 2) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (6124988953138320640,3,[1,4,2],false) := mkSlice (w := 8) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (3689292520605548544,3,[2,0,3],true) := mkSlice (w := 16) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (3689348814741910323,5,[4,3,0,2],false) := mkSlice (w := 0) s30_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (217020518514230019,3,[3,4,0],false) := mkSlice (w := 0) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (13889313184910721216,4,[3,4,0],false) := mkSlice (w := 6) s30_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (14757395258967641292,6,[3,4,0,2],false) := mkSlice (w := 2) s30_B s24_B s24_L (by decide +kernel)
def s30_Z : List SliceD := [(280375465148160,3,[1,0,2],false),(5787213827046133840,4,[1,4,3],false),(4919131752989213764,4,[3,4,2],false),(6124988953138320640,3,[1,4,2],false),(3689292520605548544,3,[2,0,3],true),(3689348814741910323,5,[4,3,0,2],false),(217020518514230019,3,[3,4,0],false),(13889313184910721216,4,[3,4,0],false),(14757395258967641292,6,[3,4,0,2],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(1,[(2,0,1)]),(8,[(0,0,3)]),(2,[(0,1,2)]),(2,[(0,0,2)]),(8,[(0,0,1),(1,2,4)]),(8,[(0,0,1)]),(8,[(2,0,1)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[9,10,11,14,16,18,20,22,24,25,26,27],[0,1,2,3,4,5,6,7,8,12,13,15,17,19,21,23,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [512,1024,2048,16384,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728]
def s30_QM : List Nat := [1,2,4,8,16,32,64,128,256,4096,8192,32768,131072,524288,2097152,8388608,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 16 16 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,2,4,3,6,5,7,8,9,17,20,22,10,19,21],[11,12,16,18,23,13,24,25,28,30,32,14,15,26,31,33],[35,36,37,39,40,43,44]]
def s30_d_3 := dS 40 [0xd4d000d448bd32844a4d05d31480d05d31493d281494d4d069494218ed49424ed69494]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s30_P 16 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 8 = s30_d_3.length := by decide +kernel
def s30_d_4 := dS 154 [0x50e0100d4507cd100d454fd2100d453218ed45393d281458bd32145e1e32145d4d30149505d3014953094e14950280a1495a4d3281495324ed1495cb21494d4d3014505d3014580d3281495323ed149593d214947893d2145a1e3214502100d4950298d69495048d169495a4d21694950c2100d45]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 8) (nx := s30_x_3) (dH s30_P 16 31 [0xd0a2a4ad39a5a1d4a8a0a1e3441ad4a0a339d91d9dd]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 26 = s30_d_4.length := by decide +kernel
def s30_d_5 := dS 232 [0x306cd14530f4e14502e0214502100d45302100d463022ed146302814a7e630280a14680d38314580d328145323ed145393d21453836814536828145321477e53cb214573028157368215732e321580d7321530298d14963048d149530281495a4d3214953682149530298d1463024814963048d14530281449680d321495702149580d7832146787021530f1d145021694950c32481460c328145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 26) (nx := s30_x_4) (dH s30_P 16 335 [0x1e03e41e03e43e03e401a00dd1e0dba001153201a8aba515514b50e9000e7009955050da050558b3e30e0ca5ad9d1e25ad22aa322a252321e0773e455050e053e432e030e0d30344331e2ea34425262110e00e11e010e02200e20024e00e2021e0220e01e210b33204a11a11d0b36a6a336a3119a11dd11fa7a441e01d11339d3220a22d0e3aa22e34433221e022d32115362003211a11d536a6a0e51e1d557da7a0339d1e01e2d322d23003300320012e090dd60e15e01e400113e01e10d0d0e1d000e100d21e01d621e10e57a4477]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 37 = s30_d_5.length := by decide +kernel
def s30_d_6 := dS 126 [0x49d30214643d30214630214b7e6302481460fd30214630082146383014510d30214630281453028214680d321453682145730215730214630214953021449678302146302169460c32145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 37) (nx := s30_x_5) (dH s30_P 16 494 [0x5e03e41e0d500e1006600e22e49e0332b2e01130220066013015e010101d0500202006061e0d440013e47e01513e0606202003b0101d0d10a1b0e101537733e1d0030062261e100115e013e060620207e12e0cb3e700ab705ee13a9e13e01e11e0113a106600e2000e13e05d00e10bb2e3a7009b2e57b01faca4400151d18a0e3a7115100e1011033011e57751e726269e12e0330d700d55b02aa325a0025771e2d9e6d622e0330d744d50e6d6023e66b04ea32e45774664d641e1d12244d21e11ace11e01e1d2e212a11e00e10e02d01e20e0112a01000e13e01e16202e210434d1e1d2e1d12d3e244d21e12a2e19a8e11e434d434d2e1d33e1d8633e2d33e2301d01e1002e144d244d07e43403e1488486643e04e1d41e10e02848486464411d07e433d5e1dce1662e21e631e10e8]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
theorem s30_n_6 : 19 = s30_d_6.length := by decide +kernel
def s30_d_7 := dS 6 [0x302145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 19) (nx := s30_x_6) (dH s30_P 16 37 [0xdddd1d1dd1d1dd8d5e8d2e8dd1dd1d1d2e1d0e871]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 8 := lowSearch s30_B s30_l_7 (by decide +kernel)

def stop_T : Nat := 1104875047078612480
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,9,13),(3,1,9),(4,4,20),(5,16,48)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (5787213825698693120,4,[1,4,3],false) := mkSlice (w := 36) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4278190080,4,[1,0,2],false) := mkSlice (w := 24) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (6124895494649937920,4,[1,2,5],false) := mkSlice (w := 24) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (6124988953138320640,6,[1,4,2,5],false) := mkSlice (w := 8) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (280375465082880,3,[1,0,2],false) := mkSlice (w := 40) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (855651072,4,[4,0,2],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148820867675914240,6,[1,2,5,3],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4919131752989213764,7,[3,4,2,5],false) := mkSlice (w := 2) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3689292520605548544,7,[3,5,0,2],false) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3674993371882992384,6,[4,0,5,2],false) := mkSlice (w := 8) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3689292519746568192,3,[2,0,3],true) := mkSlice (w := 48) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (5764695485306654720,3,[1,4,5],false) := mkSlice (w := 12) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (217020518514230019,4,[3,4,5,0],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (1085086035472220160,4,[3,5,1,0],false) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (18446744069414584320,8,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (6124988951712235520,3,[1,4,2],false) := mkSlice (w := 40) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (65535,4,[3,1,0,2],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (65280,3,[1,0,2],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (858993459,5,[3,4,2,0],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (4278255360,5,[1,4,0,2],false) := mkSlice (w := 8) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (14757395258967641292,9,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (13889313181676863488,4,[3,4,0],false) := mkSlice (w := 38) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (17361641477096079360,5,[1,4,3,0],false) := mkSlice (w := 36) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (1085102592318504960,4,[3,4,1,0],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (1229782938247303441,5,[4,2,5,3],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (14757170078986272768,3,[2,0,3],true) := mkSlice (w := 50) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (18446462603027742720,8,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (18374966855136706560,4,[1,0,4,2],false) := mkSlice (w := 40) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (14757395255531667456,6,[3,4,0,2],false) := mkSlice (w := 34) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (3689348814741910323,8,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
def stop_Z : List SliceD := [(5787213825698693120,4,[1,4,3],false),(4278190080,4,[1,0,2],false),(6124895494649937920,4,[1,2,5],false),(6124988953138320640,6,[1,4,2,5],false),(280375465082880,3,[1,0,2],false),(855651072,4,[4,0,2],false),(6148820867675914240,6,[1,2,5,3],false),(4919131752989213764,7,[3,4,2,5],false),(3689292520605548544,7,[3,5,0,2],false),(3674993371882992384,6,[4,0,5,2],false),(3689292519746568192,3,[2,0,3],true),(5764695485306654720,3,[1,4,5],false),(217020518514230019,4,[3,4,5,0],false),(1085086035472220160,4,[3,5,1,0],false),(18446744069414584320,8,[0,1,2,3,4],false),(6124988951712235520,3,[1,4,2],false),(65535,4,[3,1,0,2],false),(65280,3,[1,0,2],false),(858993459,5,[3,4,2,0],false),(4278255360,5,[1,4,0,2],false),(14757395258967641292,9,[0,2,3,4,5],false),(13889313181676863488,4,[3,4,0],false),(17361641477096079360,5,[1,4,3,0],false),(1085102592318504960,4,[3,4,1,0],false),(1229782938247303441,5,[4,2,5,3],false),(14757170078986272768,3,[2,0,3],true),(18446462603027742720,8,[0,1,2,3,5],false),(18374966855136706560,4,[1,0,4,2],false),(14757395255531667456,6,[3,4,0,2],false),(3689348814741910323,8,[0,2,3,4,5],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(8,[(0,0,3)]),(11,[]),(7,[(0,1,3)]),(8,[(2,0,3)]),(12,[]),(13,[]),(8,[(1,2,3)]),(7,[(0,0,2)]),(8,[(1,1,2)]),(7,[(0,1,2)]),(14,[]),(7,[(0,1,2),(0,1,3)]),(8,[(3,2,3)]),(15,[]),(6,[(2,1,2)]),(8,[(2,1,2)]),(14,[(0,2,3)]),(6,[(0,1,2)]),(8,[(1,1,3)]),(16,[]),(8,[(3,1,3)]),(7,[(0,2,3)]),(14,[(0,2,4)]),(8,[(1,2,3),(0,0,4)]),(7,[(2,1,3)]),(7,[(2,0,2)]),(17,[]),(7,[(2,1,2)]),(18,[(2,1,3)]),(14,[(3,0,4)]),(14,[(0,1,3)]),(8,[(1,1,2),(0,0,4)]),(7,[(0,1,3),(0,0,4)]),(7,[(0,1,3),(0,2,4)]),(8,[(0,0,1)]),(7,[(0,0,3)]),(7,[(0,1,3),(2,2,4)]),(7,[(0,0,1)]),(8,[(2,0,2),(3,3,4)]),(19,[]),(20,[(0,2,4)]),(20,[(3,1,4)]),(8,[(1,1,2),(3,3,4)]),(8,[(1,1,2),(0,3,4)]),(6,[(2,0,2)]),(14,[(1,0,4)]),(8,[(2,0,2)]),(7,[(1,2,3),(0,1,4)]),(7,[(0,1,3),(1,2,4)]),(14,[(0,3,4)]),(21,[]),(20,[(0,3,4),(1,1,5)]),(20,[(0,1,2)]),(22,[(0,0,2)]),(23,[]),(14,[(2,2,3)]),(24,[]),(2,[(1,0,2)]),(20,[(3,1,2),(2,3,5)]),(14,[(3,0,3)]),(14,[(0,3,4),(1,0,5)]),(20,[(0,3,4),(2,1,5)]),(20,[(3,1,2)]),(14,[(2,2,4)]),(5,[(2,0,1)]),(20,[(0,1,3),(2,2,5)]),(20,[]),(7,[(2,0,2),(0,1,3)]),(20,[(0,1,4)]),(20,[(0,1,2),(0,3,5)]),(7,[(3,2,3)]),(22,[]),(20,[(0,3,4)]),(20,[(0,1,3),(0,3,4)]),(25,[]),(20,[(3,1,2),(0,1,3)]),(18,[]),(14,[(3,0,4),(0,1,3)]),(8,[(2,0,3),(1,1,2)]),(14,[(1,0,4),(3,0,4)]),(20,[(0,1,2),(0,1,3),(0,3,4)]),(20,[(0,1,2),(0,1,3)]),(20,[(0,2,4),(1,1,5)]),(9,[(2,0,2)]),(20,[(0,1,3)]),(14,[(1,0,4),(0,2,3)]),(20,[(0,1,3),(0,3,4),(2,1,6)]),(20,[(3,1,2),(0,3,4),(2,3,5)]),(7,[(0,0,2),(0,1,3)]),(3,[(0,2,3)]),(14,[(3,3,4)]),(7,[(0,0,1),(0,2,4)]),(5,[(0,0,2)]),(14,[(3,2,3)]),(7,[(2,2,3)]),(20,[(0,1,3),(0,3,4),(1,1,6)]),(7,[(1,2,3)]),(8,[(0,0,3),(1,1,2)]),(7,[(0,1,3),(3,2,4)]),(8,[(3,1,3),(2,0,4)]),(14,[(3,0,3),(3,0,4)]),(20,[(3,1,2),(0,1,3),(0,3,4)]),(20,[(0,1,2),(2,3,5)]),(20,[(0,2,4),(2,1,5)]),(7,[(0,1,3),(0,0,3),(2,1,5)]),(20,[(3,1,3)]),(7,[(0,1,2),(0,1,3),(0,2,5)]),(20,[(0,2,3)]),(20,[(0,1,2),(3,1,3)]),(20,[(3,1,3),(2,2,5)]),(7,[(0,1,2),(2,0,4)]),(8,[(0,0,3),(1,2,3)]),(14,[(1,0,3)]),(8,[(2,0,3),(1,2,3)]),(14,[(1,0,4),(0,2,5)]),(8,[(1,2,3),(3,2,3)]),(14,[(2,3,4)]),(26,[(0,2,3)]),(9,[(1,1,3)]),(14,[(1,0,4),(0,3,5)]),(7,[(2,0,2),(0,1,2),(0,1,3)]),(8,[(0,0,3),(1,2,4)]),(20,[(0,1,2),(0,3,4)]),(20,[(3,1,2),(0,3,5)]),(20,[(3,1,2),(3,1,3)]),(26,[(3,2,3)]),(20,[(2,3,4)]),(7,[(0,1,2),(0,3,4)]),(14,[(0,1,3),(1,0,5)]),(14,[(3,0,1)]),(20,[(0,1,2),(2,3,4)]),(20,[(3,1,2),(0,3,4)]),(3,[(3,0,2)]),(26,[]),(8,[(2,1,3)]),(8,[(2,0,2),(2,0,3)]),(8,[(0,0,3),(2,0,3)]),(7,[(0,1,3),(2,0,2),(2,1,5)]),(20,[(0,2,3),(0,4,5),(1,0,6)]),(20,[(0,1,3),(0,4,5)]),(20,[(0,1,3),(2,4,5)]),(20,[(0,1,2),(0,1,3),(2,2,6)]),(20,[(0,1,3),(3,1,3)]),(2,[(1,0,1)]),(14,[(2,2,4),(2,3,5)]),(8,[(0,1,3)]),(7,[(0,0,2),(0,1,2),(0,1,3)]),(14,[(1,0,3),(1,0,4)]),(20,[(0,1,2),(3,1,2)]),(20,[(0,3,4),(2,2,5)]),(2,[(2,0,2)]),(26,[(1,0,2)]),(26,[(3,0,2)]),(14,[(1,0,4),(0,2,5),(2,3,6)]),(14,[(3,0,4),(0,2,3)]),(0,[(0,0,2)]),(7,[(2,0,2),(0,1,3),(1,4,5)]),(6,[(2,0,1)]),(7,[(2,0,2),(2,1,4)]),(14,[(1,0,3),(0,2,5)]),(14,[(0,1,3),(3,2,3)]),(20,[(3,1,2),(2,3,4)]),(7,[(0,0,1),(0,3,4)]),(26,[(3,0,3)]),(6,[(3,1,2)]),(7,[(2,0,2),(0,1,2)]),(14,[(1,0,4),(1,0,3),(0,5,6)]),(7,[(2,0,2),(2,1,4),(0,3,5)]),(8,[(3,1,3),(1,2,4)]),(7,[(0,1,3),(2,0,4)]),(8,[(1,1,2),(0,0,3),(1,2,5)]),(7,[(0,1,3),(3,2,3),(2,1,5)]),(20,[(0,1,2),(0,4,5)]),(20,[(3,2,4)]),(20,[(0,3,4),(0,2,5),(1,0,6)]),(7,[(0,1,2),(0,1,3),(3,2,5)]),(20,[(3,1,2),(1,0,5)]),(26,[(2,2,4)]),(0,[(2,0,1)]),(7,[(0,0,2),(0,1,2)]),(7,[(0,0,3),(0,1,3)]),(14,[(1,0,4),(0,3,4)]),(8,[(1,1,2),(2,0,3),(1,2,5)]),(8,[(1,1,2),(0,0,4),(3,3,4)]),(7,[(0,1,2),(3,0,1),(1,4,5),(0,3,6)]),(14,[(3,0,4),(2,1,5)]),(20,[(3,1,2),(0,3,4),(1,5,6)]),(20,[(0,1,3),(0,3,4),(1,5,6)]),(26,[(1,0,3)]),(14,[(3,0,1),(0,2,3)]),(14,[(0,1,3),(0,2,3)]),(20,[(0,1,2),(2,4,5)]),(20,[(0,1,4),(0,3,4)]),(20,[(3,1,4),(2,2,5)]),(20,[(3,1,4),(2,3,5)]),(20,[(3,1,4),(0,2,4)]),(20,[(3,1,4),(0,3,4)]),(20,[(0,2,3),(0,4,5)]),(14,[(3,3,4),(2,2,5)]),(20,[(0,2,4),(2,3,5)]),(20,[(0,2,4),(0,3,4)]),(20,[(0,3,4),(0,1,5)]),(20,[(0,3,4),(3,1,5)]),(20,[(0,3,4),(0,2,5)]),(20,[(0,3,4),(3,1,4),(2,3,6)]),(20,[(0,3,4),(0,2,4),(2,3,6)]),(27,[]),(8,[(1,0,3)]),(8,[(0,0,1),(2,3,4)]),(14,[(3,0,4),(0,3,4)]),(20,[(0,1,2),(3,1,2),(0,3,4)]),(20,[(0,3,4),(2,1,5),(0,2,6)]),(20,[(0,1,2),(0,3,4),(2,1,6)]),(9,[(0,0,3)]),(20,[(3,2,4),(1,1,5)]),(20,[(3,2,4),(2,1,5)]),(7,[(0,1,3),(0,2,3)]),(7,[(0,1,3),(3,2,3)]),(20,[(0,3,4),(2,1,5),(2,2,6)]),(20,[(0,1,3),(0,3,4),(0,2,6),(1,0,7)]),(8,[(1,1,2),(0,0,4),(1,2,5)]),(7,[(0,1,3),(0,2,4),(1,2,4)]),(28,[(0,0,1),(1,2,4)]),(14,[(3,0,3),(0,4,5)]),(20,[(1,1,2)]),(20,[(0,1,3),(1,2,5)]),(20,[(0,3,4),(3,1,2),(1,0,6)]),(6,[(1,1,2)]),(20,[(0,3,4),(1,1,5),(3,0,6)]),(8,[(1,1,3),(3,2,4)]),(26,[(1,2,4)]),(29,[(3,0,1)]),(14,[(0,2,3),(1,0,5)]),(20,[(2,1,2)]),(20,[(0,1,3),(0,2,5)]),(20,[(2,1,2),(0,3,5)]),(20,[(0,1,3),(0,2,4)]),(8,[(2,0,2),(0,3,4)]),(8,[(3,2,3),(2,0,4)]),(8,[(0,0,3),(3,2,3)]),(8,[(2,0,3),(3,2,3)]),(20,[(0,1,2),(3,1,2),(0,1,3)]),(20,[(0,1,2),(0,3,5),(2,2,6)]),(20,[(0,3,4),(0,1,2),(1,5,6)]),(20,[(0,1,2),(0,3,4),(1,1,6)]),(20,[(2,1,2),(2,4,5)]),(8,[(2,0,3),(1,2,4)]),(20,[(3,1,2),(0,3,4),(2,1,6)]),(7,[(0,1,2),(2,3,4)]),(20,[(0,1,3),(0,2,5),(0,3,4)]),(20,[(0,3,4),(0,1,3),(1,2,6)]),(20,[(2,1,2),(0,3,5),(2,4,6)]),(8,[(3,0,3)]),(20,[(0,3,4),(2,1,2),(0,3,6)]),(20,[(0,1,3),(2,2,5),(0,3,4)]),(20,[(0,2,4),(0,1,3),(2,2,6)]),(8,[(0,0,1),(2,0,3)]),(20,[(0,1,3),(0,3,4),(0,1,6)]),(20,[(0,1,3),(0,3,4),(2,4,5)]),(20,[(0,1,3),(0,2,4),(0,3,4)]),(20,[(0,1,3),(0,3,4),(0,2,6)]),(20,[(0,1,3),(0,3,4),(2,2,6)]),(8,[(2,0,1)]),(20,[(0,2,3),(0,4,5),(2,1,6)]),(20,[(0,2,4),(2,1,5),(2,3,6)]),(20,[(0,3,4),(0,2,4),(2,1,6)]),(20,[(0,3,4),(1,1,5),(0,2,6)]),(20,[(0,3,4),(0,2,5),(2,1,6)]),(14,[(1,0,3),(1,0,4),(0,3,6)]),(8,[(2,1,2),(3,2,3)]),(8,[(1,1,2),(0,0,1),(1,2,5)]),(20,[(0,1,2),(0,1,3),(2,2,6),(0,3,4)]),(20,[(0,1,2),(0,3,4),(1,1,6),(3,0,7)]),(20,[(0,3,4),(2,1,5),(3,1,2),(2,3,7)]),(20,[(0,1,3),(0,3,4),(1,1,6),(0,2,7)]),(20,[(0,1,3),(0,3,4),(2,1,6),(2,2,7)]),(20,[(0,1,3),(0,3,4),(0,2,6),(2,1,7)]),(14,[(1,0,1),(0,3,4)]),(14,[(1,0,3),(1,0,4),(0,2,6)]),(7,[(0,1,3),(3,2,4),(2,0,5)]),(14,[(1,0,4),(0,2,3),(0,5,6)]),(14,[(1,0,1),(0,3,4),(1,0,6)]),(14,[(0,3,4),(1,0,1),(0,3,6)]),(14,[(1,0,3),(1,0,4),(0,2,6),(2,3,7)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[9,10,11,14,20,22,25,26,27,28,30,41,42,43,46,48,50,52,54,56,57,58,59],[0,1,2,3,4,5,6,7,8,12,13,15,16,17,18,19,21,23,24,29,31,32,33,34,35,36,37,38,39,40,44,45,47,49,51,53,55,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [512,1024,2048,16384,1048576,4194304,33554432,67108864,134217728,268435456,1073741824,2199023255552,4398046511104,8796093022208,70368744177664,281474976710656,1125899906842624,4503599627370496,18014398509481984,72057594037927936,144115188075855872,288230376151711744,576460752303423488]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,256,4096,8192,32768,65536,131072,262144,524288,2097152,8388608,16777216,536870912,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,17592186044416,35184372088832,140737488355328,562949953421312,2251799813685248,9007199254740992,36028797018963968,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 295 295 2199023255551 23 41 2199023255552 (ofL [2199023255553,4194304,17592186044424,33554432,140737488355392,268435456,1125899906843136,2147483648,9007199254745088,17179869184,72057594037960704,137438953472,576460752303685632,1099511627776,2097152,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,8796093022207]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,4,5,3,6,10,8,7,15,16,13,12,11,14],[22,21,19,17,30,20,18,9,25,27,23,26,28,24,39,31],[33,29,34,35,43,37,40,41,50,65,47,53,44,78,42,36],[38,56,32,54,59,61,67,85,313,99]]
def stop_d_3 := dS 10 [0xd6d276d443b0885c4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 295 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 2 = stop_d_3.length := by decide +kernel
def stop_d_4 := dS 125 [0x1b276d88650f5d188d853b0884d85d6d2196d45276d884d85ec4cd21a451b276d88553b0884c8d572d01885c50f2d1885c53b0088865760d3e1d257e1d25947e1d259185760d6821857682f959591db9395815f8da1d02185b900818853b0086918500802d69185]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 2) (nx := stop_x_3) (dH stop_P 295 23 [0x73f127f128f0e9fd0ed304bf044f1044f044f33044f33075f126f000c3f]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 21 = stop_d_4.length := by decide +kernel
def stop_d_5 := dS 1145 [0x8d9118602188423d67893e1d21658760d368267ac3028f96702f9188670f961d15787d0211867022dd118691db958721691d587216b658768259558768259186587211897e67e1d211857ac02591867ac02821867c7d021186b9789011867890d911863878901186789028118691d789211867896821186760d0211867a7d0211867026dd185702f959167020dd118670d9f911867028f9118691d72f911867682f9118671c892118671c2f911865830f5d216760d3682565833cd215b939580118639580d9118691d39582118679d39582a816702188d867058d2118619d70211861b025911867bb970216b970259167014d2118670254d118670286d11867025916b63b7021186b0d7021186702ca118670240d1186702591d86eb3870118670202d1186b83870118663d021185eb7028118670281186b653d702118670d5d21186b8702811867028118d86b958008118658008d91186783008ca667858787d026387858789067858760d026787ac02f9638785871c267b702f9167b5870259678760d0256383978580578702ca6678702ca566c70230d56b8387870661b0211851b02188186a1d025969186f8d02594186b9021884602164d41860254d6941860219ed41860286d6941863b02694186008218818600825969186b9008169186008d9169186eb3806941860202d6941863800869185021884b6d60218846b6,0x1b218896d660f5d2188663b02886461b20d21886620d2164d64669d30215c6021885cd86d6d02188461b02188d8672d01884d860f2d1884d86218896d4d8634cd21a4d8620d21884d86ec0218846ec20d21a14630a4e21186a1d02188186a0e30d91463b30146b63b3014d86ec025914620d2164d4561b218896d5672d01884c8d60f2d1884c8d63b028845672d008188660f2d08188660218837e660082188d86300858d11867bb9300816b9300859163014d0811863b300811863008d91c6d6b0d300811866ab9300816b930081a163014d081663b30081663008ca1186bb0082118600824a118602a81886638bb014186300802d1186300802d166308170d87e5b830e911863084e2118630d5d146b611e3021186bb02814186ec0281418653d3008118630d5d08118653d300816619302808186193028a86600820a1186028080a11869800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 21) (nx := stop_x_4) (dH stop_P 295 282 [0x73fd13af131fec2138f0e3d133f1132f3d0e9fdd125f136f124f3d1100a4f0a4f73d133f1132f134fdd2dd10b1f1170c2f129f00a4f128f007dc2129f20a4f7100b1f1000c3f127f0e00c3f0e70e3067f71fb33123f2e03130f33d12df330e14b4b0e8f033012bf2c2c1b04bfab122330e2112cf1112ff04bf1204bf04bf2a7712ef2a8a11dd1770e1044f044f34b4b770e312a12df1d304b122f1112cf30e8f737d333e09af3309af312bf0075f77d70e6a3772a10e7f4b073f00c2f12a77307732a77307300b2f72a0c1f094f3e3172a72a1033075f075f7730a7f2e304bf33223e30e208b4b073f14b4b073f12afd129f3128f129f0b1f00d0d121f10127f00b2f00067f083f1e3d0101033]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 165 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1358 [0x658893008217583028b16583008f916b9580214187580d92141875800821186024d2150d495778302ca6472bd302164778ec021647b1e302164778302ca4572bd3021457b878300816778300816d877b30082167197830082676c30230d4576c30082167b83878306473878300866387858702678587ac026785878902177858702f917785871c2167b5870216787ac025678789021577870256d5638397870563978580216787b3d0256b8787021677870216d877b702166b8787021577b702156fad7021561978702566c70215638787026638787008560218841860259694186b9021694187eb021694187021694186b70d9216941870082169186e4d3008166302bcd16630f1d0816638026941863830086966f80218864730254d164730236e16473021a14b6d730254d1457c0df8302167f802188457eb383016473028164b6d76adf8cb214573839301663930281663902a8166f802a81660bd30216629d302164702e81886473021ed164730286d16473021a146b73021ed1457c0d302e816729d302145702e8188457b8302fa16790d302fa167302cdd1666a302ba6476a302ba457302bafa16717d302ba45790d30082167b83008e816730082ba16719302ba45790d383016473830fa16690d3028164730281646b790d302814573028fa1663028fae816730282fa167302808e8167193028e845736824ddba457,0x395830282173958368216395889301639588930217395830f91639581c3216395802118673b3d02825739585bd321679d3972a8157395802a816b0d7302167702188667e7d021667302ca167730240d1676a73021d8773021a1d8770261d1667b7021186702591186b97021186eb70211867021186b670d9211867025916670259161876a70211867021a1186b97021618770d9216187d0d7021186b87021186702118d86704c211867302ca15770259156702591185770d92118577027911861b302166b0d7302157702188562a702118665d302166707a2118670261d1566c702a815770230d15670230da8157b838730167387021186387021618773021670d73870a815670244d15663d302166783d028216b8730281677302816d8733d730216773021632d77028211867028216187b87302815733d730215770282118577b5d0281567028a815670282a81577ebd021567024a1561973028257702824a157385830081658302e916583028081658302808217588930081]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 165) (nx := stop_x_5) (dH stop_P 295 1501 [0x7106cffc11331001005e2000e207af07af0bef1e20ae2084f084f066f6e33e01e1011010e01102e31e03e10331003e33e25e12101e31eea0e10e03311ea14e01102e31e0110e00e100e102e34e00e101149f3142a148f02c2c42add117711067f6a1e307e310e0147f13df0430037ac013cf04061f7d1e2006af771a06a820013bf8b8b106a813af0e0092f083f092f083f5e20e13e00e20e013ef02145f0142f3c001e20e02200d2200e123211143f110e213e2dd3321e0233d1141fd0e10e037f3112a3310e0a1f04bf1e10e230e1d11211d0b4f04bf1e2131100e15e20e01dae20013ef00e21e3004e20d207e33e20e3223e3200e35e20013afd102370e17113e210e71101d1e133e210e71102e2007e200e36e2d22079f031f11d0092f3c5e20e02e21e3be20b1f2e1d1d3e1135f127f112ff4ab4ab11117f0e1d11d112ef004ab0e4abd12df310042a12bf10d1d1131d127f1d012cf01d442a1d1d00dd11129f101109ef09ef30e1067f6abe33e02e10e00e1004e33e00e30e1007e35e200d0e0129f100e43c11d001107e300d1012e01010e0131128f337733d0a1311e30a3a0a3a33223e01e303200e20e0335e25e320e3660e307ef07ef6a0e20e301a007ef07ef6a6a07ef07ef6a660033224e00e30e030e131127f330073d1130e131015e04e34e08b08b0220e8b0e011e02b0010e8b6e36e22e01e3003e36e2022,0xe10e231102e10221012e00e06ef156f13df30155f317d301e2b11000e14b4b2c0101a1a3217715ef0e74e27d00772a0e78a770e201720e17715df159f0d014cf4cab24e4c0eab2a7210ecd21e1dd70e01c06df06df1c0aff0aff2b0d110e08a700e2a0032207077153f14ff70c0c700d1172b2e73100e7100d7d000e70014ef2e7acac72020005af030770e0d1114cf779c2c2c1e9c0e2c2a72b2b0020e14e2771154f0e12e4cab22e1771e214cab4cab772a111e71e2100e100712a7118a712e20e10d04b4bab0e18a172a12a10ec11e21701c1c06df122072a7701e2c9c2c72a114b06df112b1e10e08a700e2a0e322077151f14bf70c0c0e700d11712e732077002100d7d0077014af2e7acac7020005af0302e174b4b2c0e18a172a12a1002106ef13cf1e2771312e4cab20e10e21710014cab772a107711e2c72a0e210e0304b4b0bff0e13311ec10e24e1ec12e2001a3110e22e134bab0e24e14b0e4f112b221e100e72a2a03222e15e0110102e104b4b0e3f0e1001100110110014b4b2c010013bf031f031f079f20ba9a213bf22e8b066f220013bf0e28b8b066f9aba151f13af0d010e0059f3c1e2d77020e072a2a0150f200e200d0059f3c1773320a7f702207cf07cf0b0f0e206e2031f031f0a9f3e32200d3223e00e303011e01e19b1b9b1b3e03e214bf1014af377dd0110d77d001106cffc222a72a73e2dd17,0x226a6a3e21e32320e3d118f323e30eea330033ea300e3ea2e32e02e33e00e30300e301e30e6a336a6a336a36a3037f36a4e3dd33d6a3301e3000e3077320e3005af05af3e30e6a336a6a336a0e30a8f36a36a0e3ba163f0a8f0a8fba1e36633d6a3e30e22e3157f1032e22e1162f0e4bab0e121]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1367 [0x54ecb214575ad33ecb21457199830282479895d368246589c300816d9d98328b169830288b169836828b165830085b1685d3028b16980d921418798024d2150d4798008211869c300816695d36824563028b7916302c5e8b16d9d328b1563028b16630085b16630288b15636828b156cfd30215a47021885a4630226e15a4730256e15a47302fdd1423d73038d1423d6b4d300815a6300815a23d6b4d383015a4738300815a6302e915a6b4d302815a47302815a423d730280815a6024a140b6730f5d215763d583021658787d302175873022dd175873e1d216587ac302827587c7d3021758702188638587893017587893028175878936821758760d30217587a7d302175873026dd6587e7d02165873020dd175873028f9175873682f9177ac302f91775d7302f91755d730f9165870261d16385871c32175871c32821758722e32165871c8932175871c32f9177b58702118758702591658702591187b9587021187eb587021187587021186b75870d921187385870211875870282118791d5872118658768211867ac02118675d70211867890211865878902118799d7021186702f9118658702f9118755d70211865871c211861b583021665d583021673e1d21567ac302825778930281577893682157760d3021577a7d30215771c893215778902118577c7d3021577368256d56733cd215638395830163958302816,0x3008230d167b1d302a8167304c2a816719302a81671930230d45730992a8167383bb01647eb38301418730202d14187b838301418730202d1647d1e3021647383008118638300816187d8d300816630081670d63830081670d73830a8166383008a8167b8383008167300821670d7b830e9166b8302e916730e916d86302e91186302e91618730244d166302e944d167b83830e9167302e91670d7a5d0214186a5d02164187300821eed61930213d463008215ed63bb02816473028165cd87ec302816473abd021647f1e3021647eb302814187302814186b753d3021418730d5d214187b830281418730281418d8753d30216473bb02814573abd02145733d300816630081632d63028081632d730280811863028081618730280811857193028086630280874d663028a81663028a81657302808a8167193028a845730280816d87300821632d73028082118730282a8167f4d302646f4d30b4e2457193024a45738302808663830280816730282e9167020a14186020a164187020a141857300820a16702820a141873028080a167193020a45736825dd4563cb64e21457c2dcb214563]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 165) (nx := stop_x_5) (dH stop_P 360 1449 [0xb1e118af11b117ef044f2e3188f17cf30317bf0e14bab1e10e231e23e1187f1121145f0178f310177f189f3323d175fd144f330174f3173f0e12e03e1172f0101e12e03e102e100201e3170f3188f116ef233116cfd143f11141f331d0e12e01e100e1186f0101e14b4b2c000e2b3002b2b110d00e100142f3059f3037f306cf111b1b0e0a1f31e18a8a3e3037f316bf037f33116af140f04bf0b4f770b4f2a4b21140f11181f0e04bfab110e2314e211171f1121140f04bfab180f4b2a0e117df1e214cab183f166f17af01c06df4b2a1212200c70c100182f13ea7ac2c4b2a165f02179f16ff00219c2c3178f0059f3c3210d3317cf2177f16ef173f1d106cffc04bf04bfdd2a70e037f164f2a1e04bf4b176f4b16df4b772a04bf04bf4b0e2a11dd14bd2a2a110e233222e1175f116cf18a711d4b11211d1d04bf0b4f1e2100e100173f12a2a118a710e21104bab0e20e1d0018a710e2a11ec21ddddd0c0cd2700d11d1172a2a73323033201116bf0c0114b06df11002b0d102211e08a700e2a0e30141fd0702010d0d0d00dacacd2a007020005af030e03233ea1116afac4b2c1102e1ea18a710e2a1100e12a2a1e10e037f32a2e1d1d12a2a3313e21e1ec21d34e10e01e1010e03e3139e044f31330e1168f1d13ff2e10011932333e23ebb0e30b9a33167f330b32213ef22e03300e3030020e03320e05e23e324e320e3,0xc1f3c33114e3be26e3114e35e20195f1a194f11bf3077014ff01195f060f197f194f14ef193f14dfd0442a10d192fd042a14cf0114bf01d060f1ad14af191f300442a15e3177dc771711077ae3007dc7060f060f190f2dd000e06cf09df206cf06cf09df13e2018df0e21e060fd1a74a05bf06cf09df12103a3a1331a1a2e3d318ff093f11af1102e311a3e31e20060f00207af07af09df207af07af09df2232e20018ff0e24a05bf07af09df3d31170018ef01a1a1e0113e04bc3300093fbc1a1a5e00e1bcbc093f1102112e218ef000b5ffc220110b5ffc011001d18df1e0d0e1040f3a3a1e43e064f40a6f43e3a4422445c20a7cccc20e13e3b44113a3a13b3b0e1aaaa1e01e11e0110100ebb03af03afbbaa330bdfaa30ebb1e03af067f067fbb1001ebb1e011010100e103af03afbbbb1e3a11313a134e1aaaa4e00e10aaaa2e1aaaa3e0310e0118cf02c2c42a0e0d110011067f6a11aa6a0114e01e11a1a3e00e101e100113a3a0e16e3b442e30e1001e33e01100e10e02e3113e02e3aa33aa337aa0e31e03af112e00e104e33e0107e1aaaa5e02e3101001e33e02e30e103af03af333e3a302e33e13318bf33119fab0e30370e3d0e06e3005e31eea003311e00e304e31e07e35e0332010e00e3004e33e07e3005e35e22e3220b5f0b5f066f30169f0e20e01e3150f0300e30300146f3000a7f185f3184f4e044f331,0x108b86a1330109a6a18ff1006a9a338b8b19a6a019df153f12bf019df0e019cf00b2f42a152f12af10151f1199f0d0e019bf000b2f40a7f0a7f72e0059f083f2059f059f083f10e0129f12e0d0200e25e05abc059f083f11d0723e300101011e06e311d771e300177dc1ebc1e007cf083f207cf07cf083f1e031e20224e05abc07cf083f30e200e13ebc3e31199f067f11cf0e010e00e104e31e00e059f094f2059f059f094f1e1150f36e0d5a062f059f094f330e02e031f094f2031f031f094f0031e05a5a062f031f094f31e0101bc1e00c1f3c2210150f20e01103c0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1090 [0x21a1473014d21647309cd2161873b3021647302ca14187bb021418630240d141873025914d8730d914d86ec0214186302164d4579bd30214573b30214573004dfc1663034d41d166c0d3021186fb302141873bbd02164702150d41863cbd0214571b021885672d02188457e8d0218845702188ded4570f2d21884573006d2118630e5d08166300816d16630234d1663ad30081663008acd166b0d300816630081ced663021aed6600821886630082188673008ca166b83008ca167b83bb00816730082ca1673bb0082167300840d166300840d16d873008240d1676a300821d87300821a1d87b830081d86b8d0d300816b8300815c6b858300816b85830082178930081663008f91667b30082118730082591187b930081186eb3008211873008d911863008d92118730082118c6d73038d082118730082591676a300821187300821a1187b93008166b93008161873008d91663008d916187b830081186b83008211873008215c1873008d91185730fc08166300841d1663004d21663008279118709d302166b1d300821187304c08211873008261d1671930fc45619300821187193027ed463099082118701e302456300824a1676a302a8167302a81a167302a816c6d7302adda8167b8302a8167302a879167b9d302a8167302bdda81676c302a816730230da81673008216c6d7b83008a81673008a816d87302a8165c7,0x3004de5d1663034d16d1663cbd0216471b021886672d02188647e8d0218864702188ded6470f2d21886471b3021886759d302ca167302164d647b859d3021679bd302164730219ed64730240d165c73021a15cd8769d30214d87021884d863021884d87320d21a14d87302ca14d876aec302147ec3021a147b0e3021463058d214187a1d3021186a1d30259118719d30214187025918841877bb9302147b930259147309cd211863014d21418730254d1418730286d1418730259146b730d9146b63b30214187a1d30259167a1d30216187b0d302141876ab9302147b93]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 165) (nx := stop_x_5) (dH stop_P 414 1053 [0x3e11e00e34e15e35e21e10e04e35e06e105e35e07e33e02e10e0be35e27e311a6f067f11ff1101a0e10e01e104e34e04e3113e0112ff2e11adfdd0e1047f047f0e3d30e10e067f0e6f1e3001a047f3086a112ff22319ef067f0e6f3e70e33e106ef06ef173311a1f147f10006ef11ef77177011a1109bf1006ef0e01001a0f1e1007e300067f11df000e11a1a1d11bc71a1a1e03e30032e01101a8e377dc1033101e3eaea331171e16e06e33eea11000e10e0101e104e35e01abf7d06a8a11aaf0192f082f3b04c8a6a12ef012ffdd1e01c0baf0baf1c1c0baf149f0012df1e02b0d074e02b001a0f00d192f007df07df71a7f001e9c075f075f9c9c075f9c075f148f2b2b12cf3e2b0e08a8a6a02d008a6a7dc300708a6a001a082f304c86a11a5f7076a8a111a4fd0c0f3b08a6a012ffdd1e01cbcbc1c1cbc4e00e20d076e01cbc1c0baf149f1a20221ad1a007df07df71a001e9c075f075f9c1e1a5e2b02e79c9c075f9c075f148f01edc77dc1e1eaea27700d7100774e0d1a1a1008a6a7dc31a1e018cf0e34e15e35e21e10e04e35e04e3114e35e203b3b331e13e3b2e3112e3b00708a6a001a0e086a11a35e233190f3016a8a335e23318a6a019ff5e23301086ad23716a9a0c0f3b019a6a0d0e0279a6a7dc30019a6a010e031312030e019a6a2206a9a30e28b9a6a0170086a7dc077061f2b0e017bc20e0119a6a7bc3,0x4e3114e35e23e10e04e36e030e1ec1138f2e11c3f0e4bd1e31e1d31b0f1c2f31124ab131128f131127f1aff1c1f3112d44ab24b073f1138f4bd1106ef030134fd10e0132f7711011c6f1c5fd1047f047fd1d127fd5e11adfdd0e4d11047f1a1bdf127f162f141bef120fd1bcfd09bf1a7dc371dd30e10117e071acf442a161f4c073f2212e200d3bec23114c4c073f137f11baf015ff160f103b15ff11d100e7f4ab1abf15ef1aaf0c2f15df135f12e1c0b6f0b6f1c1e31e01a9f2a415cf0013b7715bf133f0134f715af131f0132f082f197f71b6f159f127f007df07df770d001b8f197fdc77dc3e0d1a8f158f130f2a40124c4c073f0e124c073f4c073f11e011a6f157f203b1a5f1a4f135f21a3f2a771e01cbc1c0b6f31a2f1b7f2a43b01a1f7156f10134f2e71a0f19df195f70c0c2e70011155f0132f082f1a71b6f154f1007df07df7701a1e0d1adc71a1a3e00e7d770e0194f7acac7110005af3010d10a4f944e3114e35e23e10e04e35e04073f0e12e20113bec2113323b3100e1ec332e1340bff1e132e134bd0e30e1d13314ab1313d1331d44ab1e040b6f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 502 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1470 [0x30216408f83021a16408eb3021647302164b6d76af830214508eb3021457f83027916408c0df8302145085fd3021457f83021a14508f83008216719f83021450838f8301647aaf83028147f830281647f83028164508f80280a1457f8cb214563dbd028145771e302145739302166393021657383930145739302814573b3d0214573902a8145739f8302167f83b3d0214508f802a814573a3d0216470bd3021457aae0d302147e0d3021647e0d3021645083f2e02145767d3021457e0d020a1457f8020a14576a302e816408302e81a1640890d302164790d302e8164083021646b7302adde816408b8302e816408304c2e8164086a302e81450890d3021457302e87916408c0d302e814508dfd3021457302e81a1450830256d1457302fa166302fa165717d3021457302fae816717d302e81450889d3021647302cdd1457aa302ba147302ba1647302ba1645083024ddba1450810e302145730268d145730268dba14508302bae816408302bafa1450830268de81450830082e816730082ba1450819302e8145083830e816473830fa1457aa3028e81473028e816473028e816450852d302814573028fa14573028fae81450830e2d28e814508309928e81450830282e81640830282fa14508302808e81450830992e8145083682ba4563682bae8457f802e81647f802e84814508f8028e81457f8682e81457fb0c321457,0x1b302145773021a157702100d562a730216773006d215765d30214577307a216773031d21577b5d02156b1d73021577304c2157197302157702a815670082a815738730216738730081577302e915763d3021457aa7302821773028216773028216508297302815773028081577302808215088c7302157730992157730992821508c9d30214575830082163858302147583028214758b2d30216588930214758302f91475802141865830082157893021457fb3021495702150d4956b8783021640878302164d8087b3021647b878302145087b302145761e3021457fad30214577830082167783008216508197830245719783008245086c30214576c30082145083878302647387830084572a7870215778707a215738787025694d7870216785870216785870215752d787021573978702157aa7870216787021667870216572978702157787008215738787024576bd30214570216941866fd302145730d4e21457300821696760e30214571930269457e4d3021647e4d30081457302bcd1457aa30f1d214730f1d216472930f1d145730f1d081457c0e302145730c4e214573830269647383008694576af8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 502) (nx := stop_x_6) (dH stop_P 295 3386 [0x2b130e0ea9a2a131138f6100799a770e012df0c73e01775e0d1170e0449941e013ff5130e0301d1301000e302e33e017e34e0449940e01130d019a90d2200e21e01e20e03e21e8b94949e01e30e07a3e30d03130f02012cf12af04e9a2e6a4e9a6a6a3e9a0aee604e302e38e0333e9a3e39e09e27e31001499394430e200d03020137f000e6012bf6000e9a6a6a3e9a6a9e02136f601199a1e0031f3c223e013af200e100177020e042a2a2e0d00e23e01e22e0330e294349394be20e03e21e8b9b49b48e26e0d2e21771002133f0e01018bfc21e8b2a42a49e20d51001173a18bca8b10e0127f2e235e23e30110100449940e28e33e2943493947e23a2136f0e8bca2137f0010228bdd3a3a2e20228b8bca19a90d01010133fd00129f61e00e60e9a6a6a3e9a6a9e0d3a1001132f565518b8bca1d128f1006099a1e0130f20d010e007cf3c228e022017e0d9e38e203e210e01e20e03e24e02212cf212bfdd11002207affc3e21a2e200e3d0081fca2200227e0200e20e022d32002e3a200551e37e2d02081fca3a03b2128f2081fca112af2129f021ad0e013a651514cad0d2081f081fca29a93e8b3a040f3ad1e8b1e040f1e8b1e5ce8b3a3aca07ee51e8b1e040f1e8b4e58b3a3aca95e3a2e54e01a0007ef2a2a07ef0011e011a1a001e53e007ef07ef3a3a2e50e0a2e5040e00e41e04401e41e00dbf660a3e41e01e4,0xe1a0e00a0c0a3e0100a5e0d110e0a499400a14ff5130e0301d1301000e302e33e017e32e03499400a0a90d1300a01a1a001a000e0b6a6a0b1a1a5e0147f1a1e01a010101a60e06e0b08000e0a090a6001000fbf3c227e014af20d013e0224e0221e01a2e2010e012e026e00faffc4e201a2e2149f0e1ad06e21a00aca0e30a001a1a0e01e53e03e0b5e53a0a3a0a3a220a3e5d0a6f0a6fcc1e0b1e50acc3a3acc0a3a0a3a0a3a220a6e583a0a3a40a220022002001ee200e27e01e23e049941e01e301a0314af020149f1a0b0b2e6a6e0b04ee61e07a3e30e60b0e6a0b36148f63e33e0331e0b1e37e0302e33e00e30300d00e25e05e303203e2d0e32007e22e30e260e10e322e3220a0a9e36006499394438e20e6d360600336630a0aba001e60e301a0b6a6a0b6e01a030201a6001e0b1e061e1a147f01a0e60a0690e0a061100d062e00a2eba0a0aba004e65e00f9f3c22146f200e100177022e042a2ace0d00e20030e29e01e21e04430e9342e08e2002249b9b401a26e01a1a000f8ffc9e21771002242a2a421a00aca100110a3a12e26e301105005499403ee25e3224430e93420e1a00e51e02e1a0e05e5004e50013171ec10072a9a13ff131141f0d019a2a0d0e7135f00131f12ff70c0c73eea31773e0d117100442a2a40eea7713bf1e01101007a1e700100d7d4e012ef2e7acac75e0130e079a2a113cf00134f,0x2e2a7e616cf2e6d0e211d1d1d1e2a106ff06ffbe23e61d0e23e1331011331e106ff03e6311d11550e1d001039f2a10e911005e20e1166f1251510e01e23e6003e2661e0d205511e06c99060165f200e500d201e266d31e605e2661001d332e266039fba30e93300163f232e207e22e9b0aee23e60e12e010102e601101102e1dd1162f2e2039f039f0e2a12e22e2a03ee61d00ee23e68e13310d01003e039f12a9191ce211d15e2110e0de2661e02110e06c9906550d205500161f20221001d335e20e039f3ba9393be25d33e2662e0d024e0d201e5c3e27e54e066055110e04e15e00e10e02e17e41e0109ef5e1d8e1d5e1dddd1e115af2e1156f4e42a2a05ee4110e02e13e00e10e02e17e41e011002ee194947e05e1159f1010157f11a155f106e31e11e6a118181e311d106ee2de1499394430e203e10a0a7e23300e33e0159f105e15e0158f100e100ae44e0d9e35e02e12e0d1e13e01e12e0330e1943493947e01104e1006e11a49b47e015e02e1157f1a1a1108e100ce49e21e1001e15e00e100e10e011d8e30e1004e11e37e22e135e23e32e100449940e28e36e1943493947e21e0155f100e10e01e11e0d1013e0114e0d9e30e0112e01010e013172a0b1001a14ff0b2a0d131151f01a01001a1a0014df1a70c0c73eea311a1a3e0d110e1a42a2a4ea1a101007a031a1a00100d7d6e014cf2e7acac77e013690a10,0xa4acad34e237e23e301101004499423190f01018ef18df1e30e16a8e1b6a6a1b304ee601e118cf18bf0189f010e018af311b0e6a1b16186f600d1010e0115e03e101d103e102e42e03e1d1d04e1005e47e29e128e111ee001ee104e1d1d1e13eea1e11e07e40eea01e100e1ea101e100d101e100d107e47e01e10103e101105af9e1d77d1e1d13e42a2ade4608ee10e01e12e01e10011e37e00e14e00e100e10e04e15e00e15e07e41e0110e04e10010e00e10e08e189981e03e11e506ee10e09ef5e1030d1e19e02ef2e12e02ef17ef178f16af048f410d1d221a1046f17df0d6169f200d7103ef42e117cf171e1168fde2171a001a42a771e4110167f048f41d1d550a2e171e2166fbe23e170a000a49771e41e100e13e05e13e01e4112200e200165f26e01e200222e0499433dd177f2022046f046f17bf20e039f6a2039f039f6a661014e61d212e200e21a2179f230e6a22882110e01001206a81e2164f3e2112e20a221100079f092f033031e2d092f079f32336e2163f3e210012e2d3e211e079f1e031f33d031f079f3105ba81e0177f20d0092f3c162f9e20022116e00e60e0d021e0092f0b0f00161f9e20e13e00e60112e03ebb4e3a4e10e0039f9903663a3a557e00e100e101e1001ebb110015e064f1101ee0176f2e016df01e5c03ee5be06001e50e07e22e9b0aee23e606ff1e22e00e9b060e06ff1e20d7e2,0x11d4e132e2113e2104e30e100a00349946e130d01e18189191221e10d12e20e1201019ee12e030f09ee60e103e100d1016e00e10663e10e082a2a2e01aef300e61e11e06e11e0119118001001e13e00e16e01100d1e10e00e17e00e1001e11e049941e1000e104e103e100100d101ae012e00e15e03e298980e20165f3ae2119e0197f02e6c2e0b5e0165fce003ee60e01001100e10011e06e10e0889917e03e101e181891910011e0d12e015e00e32192f1e2164f7e214e36008899398830163f235e200aaaa00aa163fd22dd1e01a4f020196f195f0e65eba4e9a5eba08ee62e3665e30e6339a9aba9a9a31eba37e6d010e05a3c2200dd0162f2ae014af020e10d020e00e5a2e01a2f200e606e300161f22e0d32e0190f0203e20101e61e07e2983893980e21e0d33e018ff00e26e0321100d00e20035e26e01e21e04430e93403011e00e21e4a8de2115e0d0020e0dd01101dd100114afc21e4a822dd8e202e2149f1a2e21133d010011d3a14acad003009e26611000e10e0d05e30e20010e651e33e2d34e218ef5e326110192f511e4acad18df003be230e10010110501189980e2d21e3006e31e2983893983e20d31e21e32e211d14]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1444 [0x30082167b2d3021669c30216479c300814579c302814579c368214573bd302145795d30214573025b16473025b791473028b1563028b14573021dd1457307a5b14630085b145730285b145736825b14572fd30215a47302fdd15a4790e30215a47b4d30215a4730215a423d73038d215a4702100d40b63031d2140b73008215a619302140b73830215a47383008140b7302e9140b73028215a47293028140b7302808140b78c302140b730992140b7fb73021571b73021572a730279177305cd215765d730215763d730215747d7302157730e2d2157730e2d2821508c9d730215767d73028215082a7368215773687a215794d7302821794d736821638587302175873028217587368216587ac3021775d58730217587893021799d58730217587302f91755d587302175871c321658702118658730279172a58730217587307a21758730282150858736821577ac3021577893021575878930215085871c32157587021185775d730215752d7302815752d73682157730256d157383973015739730281573973028215083973682157395830216395830215773d2e0215755d730215773b3d0215767d73021573975bd3215739702a8157783d02156a730216773021a167d0d7302167b87302167730216d877304c21677021185702161866a7302157b87302157b873021650870211856702161857730279167c0d7302157,0x8c302481578c300821573ebd0214578c30280815719309924573024a1457309924a145088c309921571930282457193028214508302824a145083830282647383028084573830282164083830282484508383028081450838309921450830282e914508aa3020a1473020a16473020a164508302d5e0a1450830278d145730278d0a14508300820a14508aa302820a1408302820a164083028278d145083028080a1450830e2d20a14508309920a14508fb368214573682184d4573c2d6821457368266d145738368279457383682824572a3cb214573cb7a214576ad3cb214575ad3cb214573cb216e1457983031d214719983021473898300814798302e9147299830281479830280814798302808214088c9830214798309921479830992821408b2d30282147589830082179889302147986bd302147989c3008147989c3028147989c3682147983bd3021479895d302147589c302147983028b16983028b147983021dd1479830085b1479830285b1479836825b147583025b14785d3025b14777d305b146b898302147980214186fb983021479802150d4698c2d02146980266d14698]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 502) (nx := stop_x_6) (dH stop_P 435 4074 [0x1e033aa00aa331e032e00e3000e303302e300e3032e01106e11e081310015e010e00e100110011e06e1018810e9111acf02e32d5e36006899398832216bf3e2163f30aee24e3228830e938193f22e3ba330eba33baba33d1e30a8f3ba6e30a8f39aba3baba4e36633dba66d36000e6006e33e69aba30eba330e0101a1f9b6e1b0e12e010109e601102e11caf3e11bff12e211e234e10019ef12a2a118810168f21160116106e11c9f0d03e18182a12a0e11bef120e1610d11e2121101b2f13e232e103e1001bbf1016e04e10e08800e2a0060e0d0e01aef300e60e10011a8f1a0f5b0c0c5bea71baf7ea16af0eea00eea1a1a1100d1119ef1182a2a80eea03661a2e05b100ddd1e010019ff2e7bacac7b3e01b9f70169f0e060600cb033e02e103e15b3e18182a12a0e11b8f12b0e1610d11e2b00111a31e06160e12d2ddddd1a7f2219cf8a8a2e2a1e8a2e2a02ee61168f71dd21d121d1d77dd1d7d7d11a6f1119bf8a8a2a2a3e8a6e2a1e8a2e2a09ee62e136e20e166e100199f199118810166f211010513e019af0c5b00167f2eea2e5b1e0d11199f1189985e00e15b0c70010010e04e61205af05af0201b3f11166f71dd1aff1e05af01adf0070d010198f7e8a2e2a1e8a2e2a0eee61109e133107012e8a2a8a8a11e2a0e16e65e150e12e0303e1330e1d16e2000e11b2f12e232e137e25e107e100319180e20e10112e2,0xb173f6e060600cb03001d6f0311dd0ea00204f011fefac1edf01ecf000e11e2b30e10d00e11ebf2b102e1ea11b1b10e2a11d2b12e0d11d172f6e2ad6e1bbe037f1d5f3111e2a31e1d1d18a2a1eaf1e2a0c4f0c4f31171fd1ddddddd11d2ad3e2a11d2e2a6605af9e61d4f5e6d10e21d1ddd1ddd18a2ad5e2a105af05af60e0301e13315e21d12e236e150e100111b3f2101e12e01e102e11aff0101e10e01b2a2a2e0d300e60e10664e101e100116e012e01e10e0110e02e11adf0100331001031e6f51e5f01e2f3a3a14aca198f2e133113312a2a5e21058f11e23325e11e4f3a3a18811d1b18a8a2123e131d1e2170f3e266e1001e2f199118810166f215e2115113e0d0cd0016ff5eea1e0d11d1189983eea33111e00e10010300111e1f0c1e0f02e13311331e1330e12a2a10c4f11e037f35e1d0bdf0bdf18a2a12a2a3310e65e1333e4b2a0e105af00e6000e63611002e1d0018a2a10e2a1101e136e24e1d0018810e9111b0f212100de2000e20197f00200e29a8e20e321e311def334e20e9a0b0b20e36e04e2d28b93380016ef20e0165f303ee20016df24e01dcf0204e31a4f0300202e20e09e21dbf1e30e21e30e260e50e3196f230e01daf3361d3f2e24aca195f22baba7e21d9f1e3233221e313e28833d0b39a9a20e3d020dd6a6a22d2e6a16cfde601e3dd0d03d1e6a36d61e30e61d2f1e6a361d0f60e0cb3e3,0x6cffc222a8a2a8abe2001100227e0205e2dae30e2001e251e31be232212e23e30110500449940e28e311e38a34939413e20d31e2003e30330e033115335e01189930e02e322aa37e21e9f10e216e20110d00389935e102e12e0aa3e1005512e0300ee01191180014e00ebb16113113300330332e01e8f330011006e31e089930e1002e22e0217f00e20030e21e01e21e08830e9331a3f030011001e10011e02e11e05011e089911e036611e0110e01e18910015e011360e13a10030ae23221001011050018993194f21e321d3f264aca191f0e13a11051f051f3e3abb6e131e4b1e3a13221e13a3e1311058f11e4b18c8c14e8cbb11320e1021e01e29b8a9b8a01ee23e01a1f00202e23e8a0eee26e058f30e8a31b2058f22058f210e022176f26e01dcf0211210f0202f3c1a7f01f6f0020e01b2a2a2e0d200e60010d00110e01e22a1b2a1b9e21dbf1daf2e211213f220ff208f20cf1d1201ffc19cf21f5f002e23e1b07ee21d9f21b1b1e24e120ef1207f11b1b1d1b18a21f3f2058f058f21d11175f3e20e10020cf12a2a111b1b10171f214e231161102e1206f111f2f210e214e234e1205f111f1f2120e1d0011b1b10e2a11d211e9f20e1dd0cd174f2eead11d111b2a2a1b2eea31d8f1d7f2eea632e01011fff0c1f0fea1eff1e00e12e01e102e11eef0100d102211e01b1b00e2a00d001e8f3110010d0d00acd2a001,0xd19e63e1230f0e022af2e0110110101008ee11e02e100ee02e10aee0230f11e04e15e01e10e02e107e44e0d1e11e00e10e0a8e06e10e01e100e100119e01004e10e00e10a0a0e13e45e3b2e10a2e122ff10a8e45dbdb501e11e01e16e01e1001e10e0449941e03e100110011d447e05e1005e41e04e10022bf101105e10022af10e0ce49e0111e022ef100e103e1004e1be0d2e0d2e37e0229f2e03e03af11228f03af3d0e03af312ee0d5e10e01e1001e13e0110e033111e343493949e07e1001108e49e01e12e0de1009e113ee0d1e100e10e011000e1003e1aaaa7e01e13e0d1010e02e1001e17e03e13a6e1d14e3a2e17e49e3a5e32337335e26e300732a2a338a8a322101e321065f3e3233223f0d03e38a38a2a32a31e20e10d31e21e303303e33e06b2e3110e08a8a00e2a3e01e7221f3fb300321ff21cf70c0c73eea32773e0d117338a2a2a8a0eea2201007a1e700100d7d1e0220f30e0222f30021bf2e7acac79e02b0e3d3005e373e38a38a2a32a37e2b2e13e047f04ee11e047f9e11e030fae12e030f1e23e01e2003e293347e01e30dfbd0321ef02021affb0e07a3e32e8a2e6a8e8a6a6a8a30aee601e322fbfb2214e27e32011499338a430e22e021ef20d010e0059f3c227e021df2022103377020e08a2a2a4e0d9e39e00e2012e0d00e23e01e22e03320e38a3493949e02221af2fbdd01e2113377300110,0xa1102e1003e194945e0116e01e123bf5e23e121e10eaa1e1499bb944bb0e209ebb7e0190f11e01e1010e01e1001e12e0aaaa0e194aa49aa947e018ff15e00e100113e0110e01100e10e02ebb0e13a0e1002e11ebb5e21118ef111e0210023bf3a3a2e14ca18df1e3a3e21e12113a2e100449940e201000e3a1aa1e194aa49aa945e25e1213a1d114ca1104e1001e19b49b47e015e04e1aaaa3e01e1239f0e0235f2e01101101010114e00e1231f06e17e07e41e0112e01e1005e13e01e17e41e0112e01e13e01e1aaaa4e06e12e0239f0e13e00e100113e01004e10e00e13e00e11e43e3b1e123af3b3b8e45dbdb51e13a113b3b13a1001e13e01e10e0449942e01e12e07e10011d445e01e1005e41e0119e0d101e13e01e10e06e47e00e10101bb11aa1e0237f2e003af03af11236f03afaad0e03afaa0bee0234f2e018afbe01e1001e11e0110e0aaaa11aa1194aa49aa94ce018af1e102e11e02e1001108e47e0114e00e10e011003e1aaaa7e0235f1e10e00e12e0d101e1001e15e01e10e00e1003e1d13a3e17e47e3a110e3a13a1e13a1e10018af101e100d107e47e01e10103e10100d107e15e0110e0101e102e12e0ce107ee08e16e05e11e0115e07e41e00e13e09e1070d0e10231f13e42a2ade4210ee11e0110e02e17e41e00e10e000ee1030d05ee41dee103ee00bee103ee07e15e009ee100112e02e11b1b6a00,0x194f3e20e30e3a3e35e3a11011e3a3e311eaa331a324bf0a0fdf01e32210013a3abe21e084f0e066f9422219f32193f3e20e0a0e2313ad04a050f084f066f3e312e33e3a00e30e1a1e31133a3a31123bffb192f1a0a128f0a241f0a098f3003301e098f0a0e31098f0a2e1ca4113a3a201014cafb191f0a0a21e024af0e1a011093f0ddf9e01e10e0d01a0e04e0a7e00e10249f0e10ddf093f248f4e1d1130e10fcf0a110a45c1d0a1e32e14ca1e22e04e29b49b40e201a001e26e01e217712e2244f0e0101084ffc222a42a41e2dd0e20e1a0e201001173a1081fca0d106e31e20101e343493949e2321081fcad31001241f22551081fca10e01a1a0242f2200d1a1a2103201014cad315500510e031d2081fca1e13110a3e45e3b12e32e1db336e41e3b57e1de47e3a110e3a0e4115513a1e14e3a351e4114e3a4423ef43a3e11e8c7e1d1040f3a3a5350a5e4111e8c10e0a0e8c4e10abf0abf13a0e10a5e47e51e040f1dbdb1040f1e455093f093f0a3a3a0a113a0a3eda7e54eda5508bf1e4ae3a1e4091f223e3a4cc4d45544d3a4508bf1e43a4409cf222e45b4408bf0e40a6f0a6f41e8c440a1e8c0e41b0e408bf4cccc0e41ecc1b4414bfcc1e41b222e4d3a3a48a48a8a40b0b0e08ff0ecc3acc2e08ffcc1e0a43b3b41e0b9559cccc3a3a9a9ad9a9a43b3a41e9a953a3a593e3a9a9a0e3a0b3a0ecc3e3a0b1e3a9a3,0x1e1335e22e33e23e312e35e3a0e300330e00e3a221e3a22100123ade2499422]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1452 [0x94576c19302145083b2e0214571930082167e6d30082167e6d193024573008217ed4730082174d6730990821673099274d457300824a145083930082167302a8166302a81657302a87914508b9d302a814508302bdda8145086c302a81450830230d145730230da81450830082a816730082a8165083008230d14508b1d302a814508304c2a81450819302a81450830992a814508b838301647b838302164083830164d873830214187383021641808d8d302164730216470d73830216470d08b8383014573021470d57fb3830145738300816638300816573830a81457383008a8145083830082167302e9166302e91657302e94815730244d1457302e944d1450838302e916738302e94815083a5d021647bfd30214630214eed610d3008216710d1930245710d38302647afd30214629302113d4730082113d47fb302113d4730215ed463008216ed573021bed66300821bc67383d0282147b8302816473028164d8730282164d80833d302164730216432d73028216432d083028214187302821641808b830281457302814d85733d30214573021432d573028214185083028184d4573b5d028145730280816630280816571930280845730280874d4573028a81457302808a81450830280821672930280815730282a81450830282bc647f4d302456f4d30282457303e0214573027dd1457fb30281457302827dd14508,0x30259141850830d92145730d92141850830d921645083020ed16630fc16464ad30fc14573004dfc145730fc216474ad30214573041d16463034d41d145730241d164730234d14573027914d873027914187c0d302166fb3021647302176e4573bbd021457302184d6473021aed457302150d6473021d6e4573024d214573024d2150d45083024d279145089fd30214573074e21457b0d302145702188456302188457302186e46307cd21457b82a3021472a30214187fb2a3021472a302150d473006d21663c2d0216473c2d0279147307a2141872ad30216630266d1647302f5e14573025dd14572930fc145721e30214573021a6e457302e5e145729302196e4739d300821676a300821673008216fed7300821a167b83008166b830082167300816d863008216d87d0d3008216730082165c758300821673008211863008216187b830081657300816d857300821185730082161850842d3008216730fc081457300841d14573004d2145730215e1457300827916709d3021457302117e4572a3008216730087a21673e2e021457b1d3008216730261d1457304c0821673008261d1450842d19302457193027]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 502) (nx := stop_x_6) (dH stop_P 588 4094 [0xfa1251f1a1011a2e125df1e1a1e119ef11740def2e11a11a3e401ad01e11ace125cf1250f1a2e41e1d77019df11740fef1125bf1a11a100e2dd2225af224ff0110d77d1e2001106cffc222a42a41119cf8e20247f243f1e20101a12ef259fddd771a1774405bf06cffc19bf12246f0e10a0a0e1000e1fb19af140dff1000a10a0a3e10e0ad001e10fafa01e10e03e100115e0110a0a2e17199f140def0e1000a3e10a3e400ad0103a6e104e3a5e13a1e49e3a011e060f0a0258f10013a0a3a0a4ca1198f0245f9e100115e02200220020e0110e010e0197f23e3a2e02e1fa3fa31257f31256f331d1add15a24af249f14e4a2e05bf4e4a05bf05bf3e4a18ef12dd2e2149f32255f253f1a1a22242f224a0e05bf4a24e1fa1e310fafa0e311331e13a000e13313e313311d3254f004a05bf33d2e32e0a0ebb331a3252f0a098f1100e311d4e3110a111e35e2dd21e0220e3a2002e207af07af0bef22196f0e2332e2d010d0e24a05cf07af0bef3311ad124af249f0110fafa1a1a0e11ad1000e11e4a05bf05bf1e4a0e1a0e4a818dfd1a2129f1a1a24ef1a0244f04a05bf33003e35e02e10e0d1e013a251514ca195f0a5e024df01a1e1be0d6e02eda1140dee0d113a4eda41e01a1a1e03a110a2eda49e05e102e11e02e15e01e415e03e11e02e17e03e412e04e10e0440e01e131005e3b4e32e1000e3b3a3a3012e0110a0a04,0x155f1014af3027df27cf05a0e070f5a01d0dd04a24af249f0e10e5a020e0204e12e012e010013e3ce01e1012e0d021e02e207cf07cf0b0f001a4f22e031e20224e0d0e05a056f07cf0b0f330e20d0110024af249f0e00e5a070f070f3e5a070f9e010d04a01e100e5a2e01e10e07a3e30ddd01010248f04e5a2e062f4e5a062f062f3e5a18ff10dd221101a2f30274f273f2e05a0e062f5a06e12e015e00e1000e1000e1045f15a1e37e02e30e100e1001100e31335e200d00e23e06e21e03e031f221e031f0e0a9f94001a3f200330e0d2e05a5a045f031f0a9f330e0d011e02e5a062f062f5a5a062f7e010d0248f0110e00e5a4e05a0011e0101f3c221a2f200e10017702112e042a2a2e0dd221e00edf0edf3c0e05e10ce11a00402ee2001ee12209ee126ef109ee409ee20e102e3114e35e226cf0e1d0e1004a4a336618810e6abe200e326df2e10a0a2e2311e0116e02e100e10024df06e100ee05ef403ee2ce1224e10e01e15e0104e10e0401a2e01126cf1102e1001e1d333e11e3434100f0a0a49e20e109e3b1e1006e41e3b0ce126cf10bee409ee211d1102e10100e31e12e37e204ee106109ee408ee204e105a000e10e05a331e16a06a008081e3be01104e1001e19b1b9b1b16e01a1f1ae02e11a1a111a1e11a0f11262f40dff11fa1a1a11a1a3e10e1ad1fafad11a9e11a11001e1d12ef19ff11261f40fff1,0xf201018ba084f066f332be321e30e0b36a6a30b32e60148f31e65e30e2008836a6a0b33632d2d0e07cdd294f22293f0d028cf27df020255f24ef206e9a2e6a4e9a6a6a3e9a2e61e20148f66147f9e61e200297f296f2e0295f9e0254f06e9a6a6a9a9a6a3e034e0d10113311402ef0e3d00e14103faa0e0203d12e01408af9abaaad2217af031f031f079f1abf220ba9a32210013a3a3e217af2e24e8b0e066f94221aaf9e2d217af23a2e28b8b066f9aba1a9f00d1179f1128efdd27cf253f5e600d28cf28bf22289f000e9a6a6a1e9a0e6a2e9a0e6a9a9a660e1a0e62148f33e610010e0128df0028cf0086a9a6a63d300128af201018b8ba8b066f3d00e14097f33e033d1011004096f9aba3d11d252f5a5a04cf322100ba9a33d113a54a050f9aba33e11a8f11285f178f44102f279f1272f1e11a1a112e01114dfd0e127bf01a278f10010068f068f0102e1003e17e011e0277f100e100112e0d0e0282f2010e0059f3c22101a7f22e0156f12e0d770276f203e200e42a2a020e0270f3e014df0281fd04062f059f3c1a6f11d770275f11770226ff1e0280f101e13e07a103e10102e45e02e10ce127ff127af001e4110c5f4411d7701a5f11740c5f011027ef00c5f1271f102e15e02e1010e01e100110e0de1003e13e4117e01e15e00e1010e0111e03e10e0068f3e35a5a2e070f4e5a070f070f5a3190f10dd0177f2,0x177061f1331000e13e00e105e1000e10010013e35e04e62002a7f5e0d0258f2a5f2e02a4f2e04e8a6a6a8a8a6a231f3e01e13e0100120fb72e086a8a6a117e3114e35e21e1002aaf1a102a9f0112a8f1e3118810e6a2e20e1d3e1002a2f4e38e11e34340e2f0a0a49e200d5e13e01e101e34340e1f30e0f49e011dbe33e11e343493949e20aee101e343493949e28e1011030107a7a0e3112a6f1e35e1331331d1330e23297f02df10ef11d0e18e3b15e30333e14430e92e3b005ee193349e3b9e1aaaa5e04e10e07baa086a6a1e00e1002e104e14e00e12e03e1000e1a9e01e102e11e06e11e01e415e06e14e31d0afffb328df091f10df5e160010e31310132e14e06e13e02e40e08af4411e01acf102e12e00e101106b6b335e15b1a105e318186a16a11d2b1a328cf102a3f009cf10cfd1e00a12e08ba408af130a305e21e31e1d0a4e235e133113311310bf10af1e31002e3079f031f3328af2204cf5a2e210019e2499334435e2323e3257f31a3e315e3d17bf322328bf5a109f3e35a5a030e11e36a5a338830179f305e30e14e3108f3107f5e226cf116b6b2e14a4a3318810e6abe2332a0f2e10a0a2e229ef30e126cf0e30e11e31e1d333e11e3434106f0a0a49e27e15a101061611256f11a5e31e16a16a118181e3105f30dafbe27e314e3117e38386a34a33d223289f3029df04a104f5e3d3312e35e2d300124b,0x104e10e0401a1e09e3114e35e21e1d1a10d0112a8f310d3118810e6a2e25e12c6f0e107ff07ff3314e312b4f22329cf111f110f2e1280f01025df1a0e31016a6a11881017cf105e1d1010d11a5e31e16a16a118183e39e28e12c5f110d11ad101103cf03cf0e3102a6f33d335e18186a16a0e312b3f1610d1d0e2329bf02df10ff1e12c3f332c2f3e35b5b2e061f4e5b061f061f5b32c1f172aef7117ef11ea3ea291f35b0e061f5b77b2c4f7dd1125df1a0e161a1e71aeaea1ad21a2c3f102c4f70127bf111a004af04af71a0e5b061f061f1e5b0e1a2c0f2adf1aea134f1a1a298f5b061f00d111a3e10e086a6a801ad02c4f5b71280f00dd4e15e33e7b2e06af4e7b06af06af7b3020020177017df11030290f07b0e06af7b01a1a100ddd0e0d7010010251f0e11e04e7b06af06af3e7b06afbe011d101e12e04e35e02e107b007a308800e6a2e06e301e7b30d31a1e30e01e6b3e31338386a36a1e30e7b30c6f0c6f37b330292f332acf0eef0eef3028ff07b0c6f1e10d1d100e11e0cb3311e1b16a6a11b2e310186f15e63e1d1a10d0111e022bf3118816a6a1b11612d2dd0d0dd282f02025af24ff0e07cdd2a1f2229ff2e8a2e6a8e8a6a6a8a8a186f1e6015af02ee60e0117cf1d2d2ddd01a0dd1a0d7d702a4f281f259f1e07c7292f31e07c7d2a4f2e8a0e6a2e8a3e6a8a8a6a11186f16010113e69e313313e31331,0xe1d3e114ff213ff240e0d8f42be12a6f3e11b2f4e13004e311d4114f1e12a6f3312e38e4032e1f3e3111e32e13131101e34940e133131a1a00dbf113f0d02e3b13b3b1e031134e0449945e0302e1002d1f105e1007e4119e02d1f113e03e12e01e34349394119e01b2f334e15155e130e0301a3e40e23e1d1212e21e1002e34e1300a03343493942e25e13e21a1a00aaf0aaf00333a3a2e031134e033064f0a9494ae033011e0232f185f33013e02e19e3b12e32e16e41e3b0de19e49e20e10a0a5e1fb1b1f14112f0e1000a2e17e400ad04e10e047f11d03ee10e047f3e1ddddbe4095f095f9e45e213b3b9e1047f00a00a0e40e095f442e1047f047f1211b0f228e114ef213df2442095f095f42201ee109ee409ee29e13a3a3e10a6e1940a490a949e21e11e012e03e1006b00a02e11e040e4f0e101aff101e1002b00e2002d9f10223e1001e41e02e11e012e03e100fa00a111e01104e10e01000e50e11e009ee10061de43e10d2e12e01aef1e1040e0d7f401e10e02e11aef103e1022101e12e00e46e01e10e04e1055105ee011001107e10440e3f0e1001101adf101e13e009ee107ee01e10aee04e10e02e15e05e47e01e14e01e12e01e343493947e01e11e02e15e011240f3e49e05e15e02e102e10401a2e05e15e0ce10e0449941e0110e05e13e03e19334117e0221e01e22e04e293341e00e30e00e10e01e15e0,0x21082f17110013b3b040adf742a11b5f0e11a1a007df07df0e00a00a9e0d110e0a08af0a940a490a94ae01a00770a02abf10010e00a08af42a233f1b4f077fb0a010012e00a0a08af42a0bee12a8f103ee409ee2ce12e5f10bee409ee21e1339e23e33e1431a40e2011d0e30e15e32a2f333e11e34340e2f0a0a49e24e12aaf1a1a9e12a8f1a1a05ee4be21e1339e23e37e1449940e20de102e4f10bee408ee20e0d3e102e13e01e103310e34340e1f30e0f49e04e1002d6f107e1002a9f1005ee4de02d6f3e13e01e104e11e03310e34349394ae07a7a011009e1011001e16e07e2112e3f3e11e012a7f02e2f0440bff2e40e11b3f5e2102e0f11e20dee4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 445 [0x58383d021630e5d164630e5d216473016d164630216d16473ad302164730acd21647b0d30216473021ced647021886463021886473e7d021647b8d0d302147302ca1647b8302ca164083bb021647b83bb0216408302165cd8730240d164730240d164d8086a30214d873021a14d87b830214d87ec3021647304c214d8730261d1647b8583021475830214d87893021647302f916477b302141873025914187b930214187eb3021418730214186b730d92141873025916473025916418086a302141873021a14187b93021647b9302164180830d92164730d921641808d0d30214187b8302141873021418d87304c214187302ca1457b8302ca145083bb021457b83bb02145083bb0216450830240d1457302591457]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 502) (nx := stop_x_6) (dH stop_P 743 1500 [0xe0100d7d1e02f8f71e0265f2e7acac72e9f00701c3f71e015cf0e00e2b07d702b2b2b9f2b2b8f2e02e2bd11263f779c2c2c1e9c0e2c2a4187f2b1c2f2e2b15bf5e2b3e1065f1d8e217712b5f12ebf01a01a0e14c4c2e40eab441c1f4e25e11e2082f1082f0e721d1e244ab4cab742a1c0f1e172e177112f3f712b4f771e11bff9e21104e100712a4118a411e20e100c0f3e212e3f1e12f2f141f12b3f0d044ab0e18a442a440e11bef5e210160f11e200dd002b2f1c070e01c06df06df1c5e06b300e100100e200d110e04400e2a6e0702b1f701c06df1c06df1bdf188f1ad1122442a001a1a2b0f1a1a072eaf71e0111a1a3000e21a1d111a779c2c2c9c2a41a42a1a2a49e2b01a0772aff7700102219c2c9c2c42a1bcf187f02e11e0406df0e101bbf101e1002b02d9f2e10e08a402a2a43e02e701e72aef72adf285f262f70c0c7111bafeaea7711eaea24e72771e0d1170e42a2a4077dea1e700202201007c771e0100d7d1e0d700e700261f2e7acac7d3e0101b9f70e0110e00e10012a4f0e03e17442c0e18a442a440e11b8f2b2b1e13e2b9e10a0a109bf110a0a2e106ef06ef3e4109bf1b7f1180f117ff0d040e5f0a00a0a109bf0a0a1eaea0e025ff0c0b3f0eea5e017ff11d0e0449945e00a010ea000a000b3f0c10013e0777e1001108e47e07e213b3b2e1771082f00a00a14c4c2e40e0adf44221b6f2e25e11e2,0xf1308f1a1a4e106ef06ef3e41ccf112eef184f1183f0d040e5fd12cdf1a117109bf308f77100ea2caf00288f26bf0b3f0c0c0b3f1eea1e00eea70e0183f11d100442a2a40eea72edf7ea1a0eea772ccf10177ea0e0771004af04af770010030ef730df0e07b7b30e010026af4e7bcbc77e09e100112c9f12c7f0ae41cbf112ecf181f0d04115f1d0e71712c8f00e107ff07ff70e1774e12c6f1e1307f71caf14dc11e72e13e71103cf03cfd0e1d7e12c5f0e11a3e1306f141f1c9f0e1d1d4d004af04af771e02c4f7001abc73e00e11e0d7111e0dd2e0269f0f0facac0f0f1e02e9f70182f1e00eff0effac001100cb300700110010181f2e02a040e06b6b03e1011d02e102e1ce02e1001e2b3e12a3f0e0701a4e40e2c441c8f2b2b1e12b2b0e10e1a0e2b112c1f12c0f1e11eea1e01172e11e07e40eea0e00e100cb07e103e4116e02e100e102e12bff1a1a1004e15eea1e11e01e1008e40eea04e10022bf101105e1002bef10e0ce49e071e21772fff722bdf7722111c7fce27d00742a772a8a770e1082f0e21720e1d2d2e2772fef2f9f22bcf0d0263f4cab24e4c0eab2a4111c6f2e2115ff220e10160fd1e21e0dd72e02bbf1c01c06df06df1c188f01c5f1c1e015ef1e02b0d1c022100d110e08a400e2a3e02e700e72baf287f266f70c0c77ea1c4f2eea15dfeaea0e72771e0d1172b742a2a42edfea0e7201007c771,0x7e111ee000ee107c000ee1d10bee409ee24e12d8f1a1a9e102a8f1a1a05ee4be2de10d10bee408ee204e1002d6f108e1002d7f1005ee4be01e1002d5f105e15e06b100e100ae42e01e12d4f1a1a5e101ee49e21e12d3f1a1a11a1a4e11cff112f4f4116f1e102a6f1a1a1e101a8e401ad02e1002d1f105e1002d2f109e4117e00e1d5e1160f03ee12d0f1e130bf11ddddde40b9f0b9f9e4111b2f1d8e25e12cff130af01a01a2e40eab44111cef226e1160f124e1154f2144f24420b9f0b9f4221e10e02e11aef103e1022101e12e04402a2a4001cdf101e1000e15e02c3f10111e018e01e100305f01a3e1065f1d6e177112cef12cb]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 595 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1475 [0xc30214573025b145730215a4630248140b729302140b730082140b738302140b730282140b73682140b67302791572a73021577307a21573873021577302821577368215694d730216587302165873021571bd730215752d7302157397302157aa730216730216673021657730279145087302481572a7302145087307a21450829730215773008215738730214508730282145085830214658302145730279149572a30214957307a21495738302149573028214957aa78302147783021647783021645082a783021450878307a21450829783021450878300821450838783024577870215678702145785d30214571bd3021457aa302169473021696473021f6e4573021e6e457293021694508300821694508e4d302145730f1d214573830269457aaf8302147f83021647f8302164508f83027914508f83024814508f8300821450838f8301457f830281457f83028214508f8368214573c2e02145777d30214573dbd02145739302145739f8302145083a3d021457e0d3021457e0df830214508aa302e8147302e81647302e8164508302e87914508302e84814508a9d302145730206e145752d3021457302fa1457302fae81450889d3021457302ba1457302bae81450830082e8145083830e814573028e8145730282e8145083682e81457f802e814570c327914572a0c3214570c37a21457380c3214570c32821457,0x3830248145083829301457383008145738300821450830235e145730e3021457302e9145738302e9145087c30214573a5d021457aa10d30214710d302164710d293021450810d300821450810d38302457302113d46302113d45730216ed457aa3021bc473021bc647302127e4573021bed457300821bc4508aa30282147302821647302821645083028279145083028248145082a302821450830287a2145082930281457293028214508302808145730280821450830282bc45747d302145747d302821450830e2d2145730e2d282145088c30214578c30282145083099214573099282145083830282457383028214508e0d30282145083020a1457302820a1450836827914572a368214573687a21457383682145736828214573cb2145698302481472998302147983008214738983021479830282147983682146b2d30214698b2d3021475898302147987bd30214785d98302147989c302147a9d98302147983025b14777d9830214798302164798302791472a9830214798307a21479830082145089830282145089836821457b2d30214577bd30214579]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 595) (nx := stop_x_7) (dH stop_P 295 7328 [0xe0816ee02e62e01e6be0136f06e6c2e9a17ee0600d0e053e080e092e01e600dd66200aa1e61aa1e01aa0e0dbb1e2143faa2e02e613af020135f130f1e6aeba6e9a1eba5e9a12ee60e0d064e061e020140f3e0d5513ff0e60e0134f61e00eba5e9a0eba9a9a03ee0d05e55e01e55e5c3e515ee0d0e080e0501e580e092e052d00dd5e513a1e01dd3a1e2dd5e02013df06e59eca2e512df5beca12ee500d2e020d0e054e03a66d000e50e0be512cf52eca99a99a03ee0d064e02e6010d060e012ff65e0d5512ef2e6ba5e9a0eba9a9a03ee0d05e57e0d0552e055e5c3e516ee0505500ee050e2d00dd5e50fa0fa00d020dd1e50e3a00d3a22d001e55eca2e56ecade5129fae500d2e010d1e52e020d0e055e03a66d004e55eca99a99a2e05129f07e53e9a5e51040fdb040fdb040f1040f5e9a5e5d5d51e040f1e9a6e55e9a5be9ade5128f55128f9e51e0d2e0565d05ee055d0ae955d903ee08e908cf08cf1e45508e502df0e484e40e08cf001e02df1e500d400e40bee509eeda5da500be412ee06e42e057f1e0034f034f1e0091f0e081e40e05be080e092e00e057f2e01e09cf03ee0808057f057f0e0505057f057f1e014ee8c1e057f0a1e092e08004ff04ff02e5a05e53e02e5a052e008ee55eda3e51e05da6e05a0e080e0509e580e090e03e4a5e500e0c8f003e4a03e5057f3a1e0057f0a4e4a0a0011ee509eeda5da5,0xe053e03a660a001e55eca3e0129f4e015ff0a6e0100a0e09e505eca0da003e0b5e53a0a3a0a1e0b3e55e0b53e0b02ee5128f4e5d0b0e513adb0adb3a10a4e0b0a8e52e0b0a80a5128f5de10009ee11e09e10e058e080e0911ee000ee11e007ee10dee001ee13e090e081e02e62e01e6be0d06e6c1e0b6c9e0600d0e058e080e090e016ee600dd66200aa1e62e02e6d020d0a6eba1e0b2eba0aee601aa1e010a0e0dbb1e2161f0a0e60e0b6eba6d600d060e00aba0a00ee061e0200a4eba5e0d550a0e60f2f0a0a2ebad00a0e61e0d05e5be05e5c3e59e0d0e080e057e080e0914ee00e2d00dd5e52e0200a055006eca2e52eca08ee5013a1e010ad3a1e2d0a001e55eca5d51a1a0e01e5ce0200a0e050e03eca3e03a660a000e51ecad3a3a0e58e60e010e0148f6e0ec05e9b3e9a2e0802ee0ae60eee02e2d2d3e68014ff614cf610ddd01d14af02210147f141f0e6013ef60d0d13bf020138f131f6603e9a2e2a00ee9ace6012bf6012bfae6002e600200154f5d5151f1007a007a0010e0880014ef61e0d71e0110010146f8e0137f004e9a3e2a9a9a00802ee0d501e5d66151f001007a7a1e010aa1e50e0d0d9f1e0110e0551e01e599a99a033f00da8e02e54e200d5566103cf03cf11e61e50200e2110143f213ff5502012ef0e55e9a85e512af512af2e5de10009ee10dee09e10e053e080e091e011ee102ee0500ee192,0x8bf1186f8e12e2a442e18ae47e6d160e1611de613ee10e07bf3e100d100e10deeda10ee5016ee11e602e1187f10deeda04ee500ee61e04e65e018af11e0110e6c11818110e011018e060d11e0551e01550e0da9903e6d3e11e60e066018ef1010189f10a185f103e100dbbbb3e1187f10adbbbb2e1660eba11818119dabb0eba9da0e611618e61e0d05e57e0d0beda3e517ee0d0e060e02e53e080e098e01d00d15e500e0aaf00d010d0a04e5111e011d3a1e1d0a0015eeda12ee52e0d05e57e0d0552e06eda3e51e0ae505ee05ce01e65e0177f02e9b2e0b01ee0de60e010e0165f1e00e0b0e080e0660eee02e2d2d0e6017af601a01a178f020176f1a3e0b2e2a6e0b01ee6012bfce680170f616af610d1ad011a167f02210164f1a6605e0b612bf66002e60020017ef5d517bf8e0175f4e0b3e2a0bde01007a007a0010e0880016ff61e0d71e0110010163f000b0b080e0d501e5d6617bf1e0551e05590b90bbe01007a7a1e010aa1e50e0d0d9f1e0111e0033f0da004e200d5566550200a52e0b7e512af0e5103cf03cf11e61e50200e2110161f20a550e0b8512af00d06060e00a3e0d550a66ba1e0b2eba9e0168f0a8e02e60100a62e08805eba083e0d05e55e5c3e511ee016ef05504ee057e03e2d00dd5e53a000a3a220a0e05eca2e52eca01ee500d5e500fa0fa00172f02016df0a08e56eca5129f01a1a2e0200a0,0xbee05a00e10e052e080e098e02e4a15e500e060f003e4a01e500e11e0115e4a001e55eca2e5aeca1e5004a08ee505e60be22e9b19cf15ee21e0165f21e9b1e288221166046f1e12e010101e69e046f6e166111acf61dd11a6f2e23e039f2a2a412e21e2a419bfde61104ee611d0e213e214af0e2164f21e2a1e288221e1046f00ee1046f046f111abf0d0101e411da1da9190e10e6119af4e61e10e60e17a01e26e15d12515111e200163f2a2a4228823e12e00e1001a4f102e14e05e13e04034f43a1e46e1550e0da992e0d3a1e0553e12e04e10e0500e101e1001001a3f102e14e05e13e05053e00e11e8c1e4116613e01e200199f62e016e06e22e00e6c22882111e0602550e0da992e0d21e0551e066dd601101a5f2022100100d2d5e21e039f0eba9da66198f1e61016e610016e200e20a225dd0e25161f0a20eba22882111e0d8e0d02e5c22da7e01a2f197f0cee52e06e508ee09e5d06ff06ffdd2e51e92e52e96d06ff6dd62e56d6d1e901ee561e561d06ff0e61dd618e51106ff06ff1d1e61d6d2e58e962e52e97e655ae62e566103ee50e13e500ee10e046f3e105ee408ee508e10e0d10e00e180e190e15152e615e50e10eaf0eaf11e61e50e030f11e62e52e030f09ee51100e216e200e2161f0e290e28205ee100e10018cf102e14e9b2e18183e19b9b00463e1611ce6005ee10660eee14e6192f2e118ff2e11,0xe88e600dd660019afde617a03e610e0be60016ff2e60e1cbcb110d11505e5d116116111d9f2e1cb010aa03011e02df0e1891551e17e517a021e1004e1d12616112200aa2033f2da4e210101d166110dcf0dcf11e50221011c1f20e81500ee800ee5d104ee67e5de61152e0d5e14e0aaaa11aa11001e10014e01e1001e11e04034f034f41100d11e061000e1550e08992e0daa1e0666e0d3e1ae0611e01d0f3e1001e8c0e1001001e10018e01e1001e11e00e13e00e10e8c4119e01c5f02e6c2e87e0199f0cee62e04e66e0d0e050e01e80e095e0d001e61e0551e0200aa1e01cbf0201c4f1c3fdaa1e0daadbb1e21c1faa0e62ebaae81eba1e81e600198fbe600ddae6001bef1b7f5e602e60e0ce62e0d021e54e0d2050e01e5c55000e5a100197f59e01bdf023e52e016ef025c5c2da111e0d21e0611e050e08992e0d21e0661e02d020dd21e50a5f0a5fd2020d2d05501001d23a3e2d2d00551eca559898550e4a19e51fa0201bcf15e2136f02016df0a0e26d3a0e26161f0a2caca2da113e611d6d11d2e2a1e1b1e2a404ee6d2e1d1d11b0e2a416d61cbcb04ee11ecb3e10d109ee40aee60be1d10e00e1881e1991e1611ee10e7c5e11e500d108e1500ee02df1e50e17e500d1ae50de1000cee15e00e1de09e10e053e080e095e000ee13e00cee100de11e011e0112e00e107ee02e5a05e53e02e5a053e05e5c3e57e05a0,0x4f11e561daa221faf1200aa2aa2aa1151e0d9e03e051f11213f051f7e01a4f02ee0203fbbbb11aa1e00e051faa111e0d0e053e080e098e0d0e0606ee050e0217f1e03e8c11212f8c1e092e084e01a3f0aee0202fbbbb11aa1e062e01eff01e8c118e057e03e57e01a2f506ee020ff01e51e01f6f05c5c20e5a6e052e080e098e0d0e060e01e500e0a5f0e01e500d3a1e0dd001e51eca2e5aeca0eee522211f0020ef201f2e21f9f001f5f1f4f22d3a221edfdcaca20e4a2e5d058f058fd1e51e853e804ee522210f058f220df200f2e21f8f21f3f3e85020d9b9b22d2e9b1a1f0dee68ecb01eaf6cb66cb6d22d2a2a22d2e2a1a0f06ee61f2f5e6d22dddddd2e2a1e3f6d6cbcb62cbcb020d1d1ecb0d0010d7e2a11d2e2a4e6019ffde6cbcb08e6001f1f7e61d151511faf1dd1e01eff188d4e2a811def6d60e00e5aaaa33aa1e50e030faa2e51e030f039f1fee200e2d3e200e21edf0e290e2821d8f221e59e0d03e6c22d9a7e019ef0cee61e04e66e0d0e053e080e090e01d2f006600200aa1e0d020dd3eba22d2eba1e60019df03ee600dd5e608e6daa1e0daadbb1e2daa0e688d4eba0b0b1cef6d61e0201c8f9b6e819cf0dee6cb222e00e800e60d6cb0e6cb2e602d2ddddd1ccf221c7f882e2a6e81e6dd0e619bfde67abe6170f4e62e2cbcb0201dcf151d1511d9f11d7f1ecb01d4f0e0dd001d0f10101c6f9e86e2a6,0x10238f3e1507ee107ee08e1be08e10e051e00e40e095e0d7e050fee1009e11e011e01103ee0d8e02e16e0234f6e059e061100d3e12e05e13e00e1004e1000e194aa0eba940e6b0de61001b7f3e123ef0e0233f2e00e10e00e10010102e11e501efa000e103e13e04e1000e1001551eca0efaae03e11e523df0e0232f2e00e10e00e100101005ee11edb4e106ee41edb107ee58e15e523cf0e1231f5e40e1515662e0d7e101e62e09e11e0ae11e010ee6ae10e057e01100117e03e10552e02e51e001ee13e51e00cee58e10e060e056e0110011ce0d6e19e0d2e0d06e069f411d40fee057e0d0e060e0d0e053e080e09ce0d2e0d2e14e052e0661e0dd1e050e0d3e0d4e0d2e0d1e06e06bf411d492e0818ee07a7a62e2d2d1e6228f6dddd226f22223f3e8a2e2a1e8a2e2a0fee62e5661e54e03cf2550e651e03cf1e61e502210121ff21e8a1e6500ee8a101ee5d102ee62e01e63e067e0222f06e6c1e8a6c14ee0600d0e053e06c0e090e08e600d6b62e6b1e62e6b001e600225f020221ffb5e6b0e0d31e221ff30e66ebaae8a5eba6b0eee62e0d05e57e0d053e05e5c3e516ee0d0e060e052e05c0e098e0fafa00dfa5e51efa00d020dfb01e5005efad3a1e2dfb001e55eca2e5aecafa0eee502e8a3edb2e51edb1e8a1e55e8a53e8adb07ee504e50e021cf0ecb001e500d300217f110012e57e02ef0002df0cee50cbcb002,0x5d08bf08bfd1e81e5d08bf08bfcc1e83e5dccdcc01ee5173f2e585500ee11e502e125cf2e15de1b40bee509ee154e17e0260f02e6c2e1b1e00aee600ee06600d0e053e040e0900ee03e1000e100262f01025ff25ef0e0dbb1e125cfaa0e12ebaae1b5eba10ee6101bef6259f2e1256f0024df1e011001101016b6b01e51e0d053e05c1143e50fee01bdf01ee0d00e10e05001e40e0902ee01e5d010dd01e500d3a1e1dd001e5ca1142e58eca440cee5025af1101bcf11e5255f0024cf1e01100110101fafa05e1b1e51b11452e1b401ee54e1b11e5254f124bf1e41dbdb55e6010d2e9b1e1b2e9b04ee61bbf1e12e010101e60005ee107ee01e10e057e01100117e0111e01bbf7e17e0110011009e10d101ee402ee601bbfde1251f11024af5e40e16ae1d10e00e11b41e1991e1246f604ee13e509ee02e10e056e01100117e03e10500ee0ae101ee402ee50ce10249f3e157e10e0d10e01e40e190e1244f56e11e0d2e0d02e069f411d409ee0d00e10e0d0e050e01e40e09ce0d05ee005ee107ee08e1ae08e10e051e00e40e090e0243f06e100611e0dd1e050e0d2e0d2e0d1e02e06bf411d492e0416ee0d2e0d5e0248f7e005ee107ee02e16e0d5e000ee12e01100110242f006ee10241f100d104e14e1b4419ce465e100d100ee60240f1002ee68e123ff110239f5e40e1604ee11e500d1008ee4ae500d1ae503e10ae54e,0xe4a15e3a24a0e071f4a21103a0aa114a287f0e4a1e103a1e4a1e15e4a221bff3ad3a224a4a3a3a1a3a4a4ad4a2e3a11a3a10e4a1287f4a3e3a2e4a9e3a10010a0a4a5501e4a4e14caca1e3a02e4a7e13314a110a27ef110a1100a0aa114a287f4a5adbb0e16e050fae4a1e050f90a80a25cf1221ff311c1f0e4a3e20a212ef2161f0a22dd224a0e050f1e4a334a0a0a110a1331d4a0a4a4a10a27ef0a0e10013a0add0a3e1050f2e0acada0a4ca0aca425bffb1c0f4a0a132f0a2270f0a0a0d0a0a050f1e0d8e0d2e03a0a3a0a5502e09ff1a1a3e0a3a3ada15ee02e58e0d1e051a5d0e0d555e03a11d0e509ffdada5526af2eda403ee0d1103eda2e01a1a0a3a3a0a2e3a000a3a220a0e01e51eca5e50160f3a1e510013a110a0e00e53eca43a3a2d00dd5e513a1e01d1bff3a1e2dd5e52e020d06e59eca2e5aeca00ee50160f5515ff7e50dd10013a11d1e50f3f3a3ad05e51e3a00d3a22d0e04e55eca3e50a5174f0a0e5160f0a4e50fee10edb3e126bf4e1d1d0bee413ee5de1dbdb6e102ee410edb11213f1e16e3a0e4269f4402ee1db4e40e150e1d01ee12edb0bee1db07ee41e10edb11212f6e10a040f040f8c1151d3e4268f442e5a11e5d52e5a110e0abf3a13e5a2e526af01eeda0dee511db3adb040f114e5a3a526af9eda5e52e4a7e10e0c9f3a13e4a26af2e50e1db0adb3a114e4a0a5d0aeeda4415ee53e85e,0xf027af04085fce1fafa13a1105500290f10ad101e17a7a03a2e15e07a13ace4de501ee1280f0e502e104a1e128ef13a2e15280f0106e4a8eda8de51e1001e1013e05e1005e49e04e1550fa00042f3a1e41e00e10fafa001106e10e050e0fafa01e11e02e100115053e0ae4de02e4a7e10013e4a0e06e077f6e4a260f00222f001c5f0e4a13e3a03a3a004a0e077f4a00fa0fa004a297f4a4a1e100e10e4a00136f0d004a4a0e01100297f4a1e013e01e4a2e3a5e4a801ee04a04a5501e104caca2e00e4a11dd4a7e1fa0afa314a297f4ad3115d14a133128bf4e4a5a282f27ff114e4a6e05cf4e4a05cf05cf3e4a25ff12221f311c4f0e4a3e216df0a2dd0a0a22272f224a0e05cf1e4adfb4a1331d4a0110282f27ff0110100100286f285f0a0e50a4a0e100128df4a3a2e4a001e156e4a05cf5e4a4ca0a2e4a825effb1c3f4a0a212ff0a0a0d0a0a0276f04a05cf1e0d07ee03a110ad0d08eeda40fee0de10efa6e105ee410efa00218f5e12e040e0caf40ce11e055110e01e180e190e100e1d4e1fa13a1e10110fa03a5e1005e49e3a4e15002efa015001e41e3ade12efa04ee10e0042f03ee4118191e10efa00217f5e12e01100d1e40e0b7f400e1fafa13a1103e1fafa03a1e1005e10e0d0a1007e411fa216f10a133f0a0271f010d440b7f2e4a2e14a4a11d111a3a14a4a11d4a3a117e071f6e4a25df12220f311c2f0,0x59e01c9f0e010e050e018e080e090e0ae59e01e0bbf5c3e06e10ce11a00402ee205e10e04a11881e19b9b6e200ee10223e17a100d03ee12b9f3e12b7f08ee409ee25e12b2f2e1d5e14a11881e12a46e23e12e01e15e02e100e10e0401a2e02b5f11004e1004a018810e6c111e04a00e1d1101e103e100d10a5e10a0a40a40f4f0a0a49e22b4f116b6b0e12b1f11660e1004a4a14a4a1e1661e18810eba2e22e0d6e02eda1141aee02e50e03e104e513e0294f050d0e12b2f6e1d11d1d042f104eeda409ee517ee11e042f4e10e042f1014ee412ee505e17a2e1d0fee1d102e14a10eeeda411ee5be14e03e102e19b09b2e08084e111ee0109ee05e1061e102b0f08ee102aff3e15a3e1295f8e12a441e108ae412ee2011ee1de0de11e06e115ee00e100d0fee12e02e100e100610ceeda00410ee50e0d9e101005a000e14e05a05a3e1ba0ba008080e34340ebf30ebf401ee07e4a000e1005e4a0e00e12e08df00ee4a1c8f0e4a0e2110177f00ec00165f1a0027cf275f004a0e08df0e4a09eefa0d1efa6e10e4a1129ef4a298f4a1d1add1283f281f0e1295f15e4a11d1add115a283f281f0e13e4a2e085fce4a441c7f0e4a221bcf12dd2e2176f1a2138f131f2164f1a2227bf274f224a0e085f4a41fa00ee13efa0e129df1fb0d10ad10103e13efa7e1d10ad13a0e1002e411da44ca5e481fafa11c6f110d0175f137f163,0x4ee1280f02e1027ef15a5a0eda114be51e12c1f12bdf3e1280f4a127ef3e10102eda81e52e5a6e16e087f2e5a0dee05a1e00e102ee00e10e04abe07e5a00dd5a7e11e01005a5a0e1336e056f4e5a056f056f5a5a262f00225f001cbf0e5a101a5f20185f1016ef30dd05a0e056f5a2e05a1e104a282f27ff0e10e5a060e060e0d05a4e0100100282f27ff4e05a1127ef11056f5e5a0e056f5a403ee05a1104a01e108baba2e011ee105ee05001e10e0ae11e01116ee019ee10dee09e10e04e48e00e5a00dd5a2e15a5a11d0e11e011000e5a1e14aaa2e02e5a01027df003e5a8e045f6e5a1e045f5e5a261f00224f001caf0e5a0e21101c9faa00dd3e05a0e045f5a0e0d05a5ad3e05a1127ef2e05a5a13e01e5a00e045f1e5a0e045f5a404ee010e027df0110e00e5a2e02e5a6e19e06e086f2e5a15ee05a004a2e080e09ce0d05e59e05e5c3e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 693 [0x383d0214639d30216476a3021647302164fed73021a1647d0d3021647b83021647302164d87304c21647583021647302141863021641876a3021457b83021457b830216450830214d857302164d85083021418573021641850842d30216473020ed145730fc145630fc214573041d145630241d1457302791647c0d3021457fb3021457fb3027914508302184d45730279184d4508302150d45730279150d4508302166e457306cd2145730225e1457efd30214573021a14577c3024814508ab302145730219b457309924814508302100d4572a30216472a302791473006d21457305cd214573c2d021457307a216472a307a21472ad302145740e302145730266d145742d293021450829302791450830205e1457d0d30214573031d21457293031d214508293021b6e45083b5d0214573008216630082165742d30082145083008279145082a300821450830087a214508b1d3021457b1d3008214508304c21457304c082145082930082157193021457193008214508e6d300821450830082174d4508309908214508393008214508302a8145730082a814508aa3830214738302164738302164508383027914508]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 595) (nx := stop_x_7) (dH stop_P 713 3694 [0x331e5a04cf04cf35abbbb335a1a9f322322d5f25a04cf10015a1100a0a1e5a4e18ba5a31e5a01a7f3011d113a6e13a3ad10a4e10a0a40a40f6f0a0a49e2d116b6b0e12b1f1e14a4a14a4a18810eba2e20e1dde13a0e15a10106161129bf10a1e13a3a5a15a1e12e5f10a11ba1ba118180e3430ecf0ecf30daf401ee24a4adaa4a0a0e4a34a0eaa14a0a28af30a1d10a0e100128df4a0a5a0a1e10e32e4a050f0a2e4a8ba0a4aaaaa3aa4a20a0a22d4f0a0a0d04a0f5f66daa6066030aaa000a00e3220a66ba0e0b0a2eba5e6016bf0a1e6100100e3110a0e60e080a0a1eba860a0e600dd66200d1e61d1e01d006e61a8fd1e2dd2e02e62c6f02029af296f2e6ceba6e9a9eba1e6001cef8e6016bf66168fce6dd610010e02e61a7f11d06602c5f299f5e6d00d0e0d22d2e6ba1e9a0eba2e9a2eba661cdf1e60e0a1e616bf0a4e66e5a013e02e0acf2e5a09ee00e5a00e10e04a2e02e5a8e05a11ee06e10e5a102c8f5a2c4f5a0ddd0112b7f110283f281f3e5a2e08ef3e5a0041ccf0e5a101bdf10dd01a6f20186f10178f0013bf005a0e08ef5a02c3f5a2bef5e5a011d0dd104a283f281f1103e5a406014af02bcf06010de101e068f2e02c7f100d11e0110e010011da445c440e1de01007a007a001002c2f104e11e0d101e102e42e0be10e0068f068f000e11e0d11e00e126bf2e41be01007a7a003e10111e07a105e42e0,0xf2daf680e054f80e612fef1e6b02f9f2e12f6f1e6b02f5f0e0dfbd0012c7f01029dffb2f3f4e6b02f1f1002e6b3e3ae82e054f8e8054f054f88241f1e6b0601b7f10dd01abf11006006016ff302e1f2d9f080e054f8011d3e106e1002eff333e11e34340b8f30b8f49e23e100d0a10d011d0a1e1d31e18810eba2e20e1dce1302e100a01e17a7a331002eef335e1d10ad335e18ba13434033f3033f413311330e2302e0f002df0f7f00d1e12e02e11e01e1005e1aa4aa4034faa034f49e00e100e102e10e00f1faa08baba4e0d112e02e10e00e104e101e14e06e13e01e13e0a40a48c0a0a4de0de16b6b5e105ee410e6b001d1f5e12e040e097f4002ee1610e05e40e100e1d2e1d1e10a102e16b00a1e1002e11e343097f097f3091f413310afffb302d7f0091f097f0e1611003e160010e08baba1013de10e6b07ee10bcf03ee41184419441e10e6b001d0f5e12e01100d1e40e096f4011d110a0a05e16b6b00a005e103e10bcf0a100110a0a40a096f096f0a0a41818ba1ba113312b0a0a02d6f010d0a0a096f9e0297f02e33a3a0a6602e099f8e8099f099f8815ee02e69e02e5a1d0e1d12e5a113312e5a2b8f11286f285f6e04cf6e5a263f12227f311cff0e5a221aaf21190f22179f213cf25a0e04cf5a2110303115e5a4a28af31e5a1e12e04cf4e5a221a8fdd3225a5ad4e31e5a0a29cf30a3e32e9f10a128af30a1,0xb0e1008e1604ee11e06ce1fb00492e14110e6b001d6f5e12e01d5f2e100091f0e0cdf091f009ee1009ee11e0509ee4110efa0021bf5e12e01aef2e10440e0ccf42e0d2e0d2e1be06e051f41126df46e052e01d5f00e10e01aef00e18e040e090e0243f0dee000ee102f5f3e103e1318fce16ae17a0aee40e11d4f4e10d2e12e01060317f1e40e0cbf4006ee1009e111ee019e0501ee0d8e18e002ee10fee06de17e01100117e000ee100ee0ce10fee000ee16e0110011ce0d6e12e054e010e0d0e010e0d02ee0ae8c41126cf492e042e0242f10ee04e10e01e15e02e100e10e040b8f0b8f2e03e100d012e08810e6c113e01e1d0de11e010e0110e01e1331ae07a002e103e11e0d13e04033f033f2e00fee105ee001ee11e01116ee0de18e002ee10dee08e13e0841e0949e02e4a2e12e4a11e01e4a001004a111e0115e4a0e0113e4a6e078f00ee4a264f00229f001d3f0e4a0e2112e01adf3a00d3a004a0e078f3e4a14e04a1e01e4a0e02e4a0e3a1e4a8de04a1e010e01e100e4a2e0112e0d8e14e04a4a11e0116c16c11818119e02e104a1015e0401a2e02e62e01e6be029ff06e6c2e0b9e061e0511e01adf0e010e00e65e040e096e01d2f60bee0dddd307fdddd2f1f2c8f2c4f2b9f2aff29ef298fd6b6b7ad2f1f2ebf2eaf2e7f2e6f2e82e054f8e8054f054f881befd6dd61acf6192f617af6613ef66170f2e3f62e2,0xef0e042f0100100a2c9f010290f0a6e072f41126ff0a0a004245f0e042f0021ef301b5f13b3b112e0127f1e072f0512b3f2e042f011d31e12f8f0a7a3111e02e490a90a440017cf0ad3b0000ee132e1005e417e3b0e17a7a334e12e02e41e3b2e0d8e010e0d06e12e07a01ee02a0f000ee05df41126ef415ee00e1007a7a0002ee1042f01e10e02e11e09e41be007bf07bf00d15e50111daf31e1d301ee531df0e07bf0e01030017cf300dd1e57e02ef4493442e502ef02ef004244f16e5101b4f1510100ee50114e53e104e53e1001e13030d0307e40e11e57e14e513ee10e065f5e1d1010ee411ee52e4a7e10e0d1f3a13e4a3e51100a03a115e4a5e50e12e4a1145ce4a4413ee52e5a6e15e04e5a04e54e02e5a0beda1143e592e0418ee007ee105ee407ee24402ee1d0e105e45e20cee10e03cf9e1d1002ee1844196e410e03cf111d9f8e15101d1d0e117bf2151f240e0d0f4402ee10312e5a7e21e12c1f334a334a33110e5a40e251aee12e0a09ee2d2e17a04ee14a1140e195e221ee10e0ce192e044e115ee0ce37e128ef335a330330e15e4a4030f34a4be2be13e50eee102e1dae192e143e12e030f1e122af15111d8f154e101ee5de102f6f0e1d0cee41d7f4e10d2e12e040e0cff4031cf1e1066e1069e107a4e4110611031bf09ee1d06ee421cf8e10d12e040e0cef4000ee1050e107a5e1031af2e100dae16b6,0x4247f0e04af001e0f0e5b101b0f112e05b0e048f2e5b2e04af0117a1a111e0dd1e12a3f0a2e490a90a440017ff0add00104af02ee1772e1302f1fb11002e13e5b1048f048f441e17711dff117744048f0e17a01a7a774e14e07e407d3e08e7b0012e07a07a2e0334f112e0d01e18e03e7b3e02a4f000ee03ef1e7b415ee01007a007a001e104e1007a00e10bcf0de11e013e0301f12e02e17e7b103ef03ef440e1de0ce67c7c03e610e05e627c7c020333f0e11aff711dd1e131ff1e7c0319f0e017ff700dd6610300f60102a1f9e8aae2a1e8a2a2a004246f15e61e11def6e60e104ee61e17c1e10e03e6111e0ce17c7c1070d12fff0705e40e2a1e8a12a2a442e10e62e11ddf662e102e16602ee12fef10bee407ee24433efce165e133df33af1e1338f336f1e1841e12a46e25e1d00ee160eee102e12fbf108eeda411ee5fafa11d6e10efa1d11d04eeda409ee5fafa00d6e12efa010314f00e102fdf0a5e5111e011d3a1e12fbf0a16eeda4414ee50068f068f00d12e52e12e010d02eeda00408ee52e0d02e52e17e010e0d04e58e010e02fcf011eeda2e0416ee0ce1332fce159e12f9f1e1d5e1331f132ef0eee41dcf5e1d5e16132cf0e117ef2154f240e0d3f442e1dde10e065f02ee15e02df410e065f111dbf6e117df2153f202df0e0d2f02df411604ee100e12f8f0e190e140e11daf0e101042f042f00d7e131,0x2e130df6e12a442e1806ee40fee244be1332fae130cf1e1364f5e1d1d04ee184412a6e41e8f5e1352f5e16161d1d0e1183f215df240e0d6f44de10307f1136df0cee41e7f4e1034df2e12e040e0d5f4031cfae107b10840e102a40e106110d11004af04af6e10e5b1130bf5b30af5b1d1363f7112d3f2d2f112adf1a3e5b2e048f5e5b41e6f2e5b35ff1734cf711b3f11ea1aea158f1a5b0e048f4e5b0e10e04af5b7b363f7dd1e12aaf1a0e13e5b44eaea182f1add61a7b7b117a0107ad7b7b363f5b7000e12cef010dd2e1d11d0e100e7b10309f7b308f7b10d71361f12d1f0102acf2abfbe7b2e03ef3e7b004d06015af0601e5f0e7b1035ef1034bf701b2f112e07b0e03ef7b0ce12f1f3e1d2e1318fbe15b05ee41184412a440e11e4f5e134af3e11a2b157f1a1161d1e40e0d4f44cb02ee1305f0e1d1d4e14e1b10e2ace45e611b8f101ee6240fbe1d0e1d0e18411e2a41e161667c3e62d2d1e6dddd1e6304f62d0f222a7f8a8a6e2a1e8a2e2a1b8f661e3f8e6195f9e6117c7c8e60e7c0e11b1f711dd2e21d121d1dd182f715af7dd6611303f6d1d7d7d12cff112a6f1e8a1e2a9e8a6e2a1e8a1e2a40e11e2f5e61b8f15e60e19e604ee10e07ff3e105ee410e07ff111e1f6e1180f2156f240e0a0f44606ee100e12a3f0e1941e1841e11aff0e1012e5b7e1320f0e04af0102e5b0a2cbf0102a5f0a6e048f1e5b0a0a,0x5e60102aef2e9b6e1b6d2e61e12e010101eaf04ee607a6001ee130ff10bee407ee24433ef6e1dd1e1dd1e1841e12a46e206ee130ef1e1365f09ee41e9f5e1353f3e1184f215ef240e0a0f44de12cef0e12aaf0e12a41e1841e11b1f0e160eee1d2e1d]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 264 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 208 [0xaa30214630216463021645742d302145730279145749d30214573024814572a3021457307a2145729302145730082145738302145710d30214573021bc4573028214573682145698302146983021457302140b673021567302145730214956783021457302169457f83021457302e814570c321456]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 264) (nx := stop_x_8) (dH stop_P 295 1550 [0x5d5dd1efadddd1e080fdd049fdd0e57e03ff551a6f8e03ffdada1a0f190f5185ffa517ff16df5166f080f2e5149f148f512ff12ef5140fd55dd55127f1e03ff53e85db5d1e8ddbdbd1e8d55d5e893e819ff18ff9184fdb917ef1e81e59147f912df9889d85565dd66dd55d5e9d08ee9dd6616cfdd55ddddd1e97a7a960e7a66d7a50e7a55d2e1d2e7ad0066d055dde9d2e92e7a0aee9d01e616bfebd01e515bfebd0ec0d0145f05e93e7a6d2e7a565d1e7ad66dd55d9e9d2e97a04ee955cb5ddcbcbdd55d5e9d8e915dfbe966dcb6dd655d6d6d0e93e8dcb1e8dd885cb5d50e855d8dcbcbdd2e8d8d55dae91e88e92e81e915cf00ee67a7a1e6dd4e61e515af0e6137f0e6143f600ee857c5d1e8d7c7cd3e8d55d6e91e88e98de90aefd046f0aefdd5e5d046f046fdd0aef0aefdd2e55e92e58e9dd09ee57a0e5d0e580e5d3e5134f0e5140f55e9891e59ebd07bf0c7fdeb557a0e5d0e580e5d6e599ebeb07bf07bfebd0c7f0c7fdd2e5d5d2e5de98593e52e9de5de90a3fd00dd505d50a3f5d2e00a3f0dd055dd9e9d07ee912cf6e9d07a07a0d0d00a3f0a3f80ddd01e5dd9e912cf90a2fd052f052fdd5052f052fd50a2f5dd052f7a052f7a052fd052fd052f0a2f0a2f8052fddd052f55da052fdd2e052f0a2f052fdd052f5052fddce9d0cee912cf99d9e93e8da08cfdad1e8d08cf08cfd1e8ddadad0cee91e82e90e04df,0x513af580e076f857a7a00d0e7a00d2e11e7a01fdf00101edf0eb01bef7e034febeb1a9f2e034f193f0e7a00182f172f0169f10162febeb2e012af1e034f07a1fdf0d180811f6f0deb505eb1d5f07a7a03e034f8090ec0d0907a7a00d6e11fdf2e7a00101ecf0eb01bdf7ad0d08eb801e9febd05eb501b5feb7a7a07e04ffebeb1a8f2e04ff9eb80908eb192f0e7a00181f171f0168f10161febeb2e0145f090d090129f1e04ff03e8d00d1e81e02e81e7f81d9f01cef01bcf1bbf6e074f6e81a3f06188f06170f2e8160f6155f006006680e074f88d07a07a0d081e7f8dd505d1d2f08e866137f0d0662e8dd88d6b6bd1e8d6b6bd1e7f3e81d8f1d7f1cdf1c4f1baf1b9fdd1e6bdd8d8dd5d5d1b1fd0e86e05ffae81e05ff1e81a2f191f6187f6b616ff2e815ff6154f614bf66131f66143fd66dd6680e05ff88088fd00dd505d5088f5d00e068f00d0088f0dd51ccf0e51aff1aef6e049fda551a7f049f049f00da1a1f05186f05180f16ef5167f088f515ef55151f5514af05130f05128f1e049f5d07a07a0d0dd1e088fd003ff1aff1aef0e53e049fdada55134f0d055ebd11deb5e5eb042f042febd11d5d06eeda09ee5dd1e57a7a1e5d0e583e503ff55881e5997e59ebebd00deb557a0e5d0e580e5d9e52e010d5049f3e51b8f6eda9592e58aeda13ee5080fdfafadd5fa5d5080f5dd1efaddd080f080fdd1aff1aef0e,0x5e81def1d0f1c8f1c3f2e089f6e8177f2e8165f6159f6150f613ef680e089f0e800ee7ad1e7a2e8dddd1e81f1f8dddd1ddf1cff1c7f1c2f3e82e053f6e8176f2e816cfd6dd6164f6158f614ff613df680e053f0e80e7a4e80e7a821bf2e7a215f7a1e851d151209f1203f2e7a1fef7a1e81f0f81f6f1dddd1e9f11dcf111c1fde86e053f6e8195f2e7a67a175f2e816bf166dd66163f11614ef613cf680e053f881e7ad7a7a7e51e7a1f9f111eff05eeda09ee57a55d0e583e5dd1e5dd1e5881e5999e51e7ad7a51e7a52e10e5d18181209f10e7a202f2e7a1f8f111eef1dbf551c0f1d5f1dddd1b5f16e033fda551aaf9e033fda194f1e7a5183f174f516af12e515bf155dd5514df513bf512bf1e033f53e81e582e511065f065f11e81e55e856e809ee5d0e57a0e582e5d0e5d0e5881e5999e52e82e151e855d17a17a1d1550e81103cf03cf11e81daf551bff1d2fdd1d11b1fd6e076f00ee81a4f15189f03cf5173f1e82e515af255d15514cf]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 27 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x3021456]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 27) (nx := stop_x_9) (dH stop_P 295 57 [0x90fd7a090fddd7a7add090f090fdd7a7add090f090fddddd8e04df9d2e04dfdd9d7a9dd9d090f9d9d9d9d9d0e04df99]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17341869026630939135
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [4, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [8, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 48) (p2 := 49) (p3 := 57) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129102__k13

theorem PEqualNP.Outside.V_meta_129102__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17341869026630939135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17341869026630939135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129102__k13.upper, PEqualNP.Outside.V_meta_129102__k13.lower⟩
