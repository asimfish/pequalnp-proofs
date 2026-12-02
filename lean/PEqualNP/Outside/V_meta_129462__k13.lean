import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

-- Adapted from open-goat/pequalnp-proofs PR 142829 by davidmacro (Apache-2.0).
namespace PEqualNP.Outside.V_meta_129462__k13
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
def WT : Nat := 0xffffffffff000f00fffffffffcfcfcfcfffffffff0f00000fffffffff000f000ffffffff33330000ffffffff33003300ffffffff30303030ffffffff0f0f0000ffffffff00f000f0ffffffff00505050ffffffff0000ff00ffffffff0000f0f0ffffffccffccffccffffffccccccccccffffff00ffffcc00ffffff00cccccc00fffffcfc0c0c0c0cfffffaaafaaafaaafffff0f0f0fff0f0fffff0f0c0c0f0f0fffff0f000fff0f0fffff0f000ff00f0ffffeeeeffffeeeeffffeeeaeeeaeeeaffffccccff00cc00ffffccccfcccccccffffcccccccfccccffffcccc00ff00ccffffc0c0c0ffc0c0ffffbbaabbaabbaaffffafaaafaaafaaffffaeaeaeaeaeaeffffaaaafaaaaaaaffffaaaaeeeeeeeeffffaaaaeeeeaaaaffffaaaaeeaaaaaaffffaaaaeaeaaaaaffffaaaabbbbaaaaffffaaaaafaaaaaaffff505000505050ffff3333cccc0000ffff0f0fff000f00ffff0f0f00000000ffff0c0c0cff0c0cffff00ffcccc00ccffff00f0ffff00f0ffff00f000f000f0ffff00cc00cc00ccffff0000ffffff00ffff0000ffffccccffff0000ffcc0000ffff0000ff00ff00ffff0000f0000000ffff0000ccff0000ffff0000cc000000ffff0000c0c00000ffff0000bbbb0000ffff00000f000000ffff00000c0c0000ffff000000f00000ffff000000cc0000ffff000000550000ffff000000330000ffff0000000f0000fffcfffcccccccccfffafffaffaaffaafffafafafafafafafff0fff000000000ffeeeeeeffaaaaaaffeeeeeeeeeeeeeeffeeeeeeccccccccffcfccccccccccccffccffffccccccccffccffccffcc0000ffccffccccccffccffccff00cccc0000ffcceecceecceeccffccccccffccffccffccccccff000000ffccccccfcccccccffcc00ccffcc00ccffcc0000ffccffccffcc0000cccc0000ffc0ffc0c0c0c0c0ffbbeeaaeeaaeeaaffafafafffaaaaaaffafaaaaaaaaaaaaffaeaeaeffaeaeaeffaaffffffaaaaaaffaaaaaaffeeeeeeffaaaaaafaaaaaaaffaaaaaaafaaaaaaffaaaaaa00000000ff33ff33ff00ff00ff33ff3300000000ff33cc00cc00cc00ff333333ff000000ff0fff0f00000000ff0fcc0ccc0ccc0cff0f0f0fff000000ff0f000000000000ff0c0c0c0c0c0c0cff00ffffff000000ff00ffff00000000ff00fff0ff00fff0ff00ff44ff44ff44ff00ff00f000f000ff00ff00f0000000ff00ff00ccccccccff00ff00cc00ff00ff00ff00cc000000ff00ff00c000c000ff00ff0033000000ff00ff000f000000ff00ff000c000c00ff00fc00fc00fc00ff00eeaaeeaaeeaaff00cf00cf00cf00ff00af00ff00af00ff004444ff444444ff000000ffff0000ff000000ff550000ff000000f0000000ff000000bb000000ff0000000f000000fcfcececececececfcfcccccfcccccccfbfbfafaaaaaaaaafbaaaaaafbaaaaaafafafafafffafafafafafafafafafafafafaaaaafaaaaaaafaaaaaaaffaaaaaaf3f3f3f300000000f3f3f2f2f2f2f2f2f3f3f0f0f0f0f0f0f3f3f0f0c0c0f0f0f3f3f0f0c0c0c0c0f3f3f0f000000000f3e2e2e2f3e2e2e2f3c0c0c0f3c0c0c0f3000000f3000000f0fffaaaf0fffaaaf0fff0fff0f0f0f0f0fff0f000ff0000f0ffc0ccc0ccc0ccf0ff000000ff0000f0f0fffff0f0f0f0f0f0fff0f0f0fff0f0f0f0f0fffff0f0f0f0f0f0f3f0f3f0f0f0f0f0c0c0f0f0f0f0f0f000f000f0f0f0b0b0f0f0b0b0f0f0a0a0a0a0a0a0f0f05000f0f05000f0f000f0f0f000f0f0f00000ffff0000f0f00000f0000000f000ff00f000ff00f000f300f300f300f000f050f050f050f000f000ff00ff00f0000000ff00ff00f0000000ff000000efefaaaaefefaaaaeeeeaaaaeeeeaaaaeeaaeeaaffaaeeaaeeaaaaaaffaaaaaaeeaaaaaaeeaaaaaacfcfcfcfcccccccccfcfcfcf00000000cfcfcccccccccccccfcf8a8acfcf8a8acfcccfcccfcccfcccf00cf00cf00cf00ccffccff00000000ccff0000ccff0000ccccffff00000000ccccffccffccffccccccddccccccddccccccdcdcccccdcdcccccccccffffccccccccccccfffcfffcccccccccffeeeeeeccccccccff00ff00cccccccc00cc00cccccc8c8ccccc8c8ccccc88cccccc88cccccc888888888888cccc0000ffccff00cccc0000ffcc0000ccc0ccc0fff0fff0cc888888cccccccccc00ff00ff00ff00cc00cc00ff00cc00cc00cc00cccccccccc000000ff00ff00cc000000ff000000c8c88888c8c88888c0f3f0f0c0f3f0f0c0f0f0f0c0c0f0f0c0c0f0f0f3f3f0f0c0c0f0f0c0f0f0f0c0c0d0d0d0d0d0d0c0c0c0c0ffc0ffc0c000c000ff00ff00bfaaaaaabfaaaaaabbbbaaaabbbbaaaabbaaaaaaffaaaaaaafafaaaaaaaaaaaaafaaaaaaffaaaaaaaaff0000aaff0000aaaaffaaaaaaffaaaaaafafaaaaafafaaaaaaaaaffaaeeaaaa88aa88aa88aa88aa00ff00aa00ff00a0a0f0f0a0a0f0f0a0a0a0a0a0a0a0a05500440044004400550000005500000050500000505000003f3f2a2a2a2a2a2a3f3f0c0c0c0c0c0c3f333f330f000f003f0000003f00000033ff33ff00cc00cc33ff333300ff000033ff000000ff00003333ffff000000003333cccc3333cccc33333333cccccccc333333333300000033333333303030303333333303000300333333330033000033333322332233223333303033333030333322222222222233330000ffff000033330000003300003330333000000000330033003300000033000000ff00ff0033000000ff00000033000000330033003030f0f03030f0f022222222222222220fff0fff000000000fff0ccc0ccc0ccc0ff0f0f00ff0f0f00f0fffff000000000f0f0f0fff00ff000f0f0f0ff0f0f0f00f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f000f0f0f000f0f0a0a0a0a0a0a0f0f0000000000000f0c0f0c0f0c0f0c0f0c0c0c0c0c0c0c0f0a0a0affaaaaaa0f003f003f003f000f000f00000000000f000000ff00ff000f000000ff0000000cffffff0c0c0c0c0c0f0c0f0c0c0c0c0c0c4c4c4c4c4c4c0c0c0f0f0c0c0c0c0c0c0c0cff0cff0c0c000c00ff00ff000a0aaaaa0a0aaaaa0500050055005500030300000303000000ffffffff00000000ffffff000c0c0c00fff00000fff00000ffcccc00cccccc00ff00ffff00ff0000ff00fff0f0f0f000ff0000f0fff0f000ff0000f0ff000000f000f0f0f0f0f000cc00cccccccccc00aa22aa22aa22aa00555555005050500055505000555050004444444444444400330000333300000000ffffffff00000000ffffff00ff000000ffff0000ff000000ffff0000aaaa0000fff0fff0fff00000ffccffccffcc0000ff003300ff000000f0f0ff00fff00000f0f0f3f3f0f00000f0f0f000f0f00000f0f0c0f0f0f00000f000ff00ff000000ccccff00ffcc0000cccccc00cccc0000aaaaaaaaaaaa0000550055005500000033303330333000003300ff00ff000000330000003300000011001100110000000c0ccccccccc00000000ffffff0000000000ffffcccc00000000ffeeeeee00000000ff0f000000000000ff00cc0000000000ff000f0000000000f3f3f0f00000000033303330000000000f0f0000000000000f000f00ffffffffffeeeeeefffffffff0a0a0a0ffffffffcccc0000ffffffffcc888888ffffffffaaaaaaaaffffffff33222222ffffffff0f0a0a0affffffff00f0f0f0ffffffff00444444ffffffff0000ccccffffffaaffaaffaaffffff00ffffff00ffffff0000000000fffff0f0f3f3f0f0fffff0f0ccccc0c0fffff0f000f0f0f0ffffeeeeffeeeeeeffffcccc00000000ffffccc0ccc0ccc0ffff5500ffff5500ffff5000ffff5000ffff3030ffff3030ffff0f0f0c0c0c0cfffaeeeaeeeaeeeafff0fff0f0f0f0f0fff0fff0ccc0ccc0fff0f0f0ff000000ffccffccffccccccffccffcc00000000ffbbbbbbffaaaaaaffaaffaaffaaffaaffaafeaaeeaaeeaaffaaaaaafffafafaffaaaaaabbaaaaaaff0cff0c0c0c0c0cff00fa00fa00fa00ff00ee00ff00ee00ff00ee00ee00ee00ff00cccccc00ccccff00cc00ff33cc00ff00af00af00af00ff000000ff00ff00ff000000ff003300ff00000033000000fcfcececfcecececfcecececfcecececfcccccccfcccccccf555f000f555f000f3f2f2f2f3e2e2e2f3f0f3f0f3f0f3f0f0fff0ffc0ccc0ccf0fff0faf0faf0faf0fff0f0f0fff0f0f0ff0000f0ff0000f0f0ffff00000000f0f0f0f0fff0fff0f0f0f0f0f3f3f0f0f0f0a0a0f0a0a0a0f0f03030f0f03030f0005050f0005050cfcfcccccfcfccccccffcceecceecceeccccffffcccccccccccc0000ffff0000cc00ff00cc00ff00cc00cc44cc44cc44c0d0d0d0c0d0d0d0c0d0d0d0c0c0c0c0c0c0d0d0c0d0d0d0bbbbaaaabbaaaaaaafaaaaaaafaaaaaa3f3f3f3f000000003f2a2a2a3f2a2a2a33ff33ff0000000033ff22aa22aa22aa33cccccc33cccccc33333333333300003333333333222222333333003333330033333300330033003333222233222222333300003300000033222222333232323300ff003300ff0033003300ff00ff0033000000333300000f0f0c0c0f0f0c0c0f0f0000ffff00000ccccccc0ccccccc0c4c4c4c0c4c4c4c0c0d0d0d0c0c0c0c0c0ccccc0c0ccccc0303030300000000030003000300030000fff0f000fff0f000ff00cc00ff00cc00ff00cc00cc00cc00f0f0f0f0f0f0f000cccccccccccccc0055555500444444005555550000000000330000003300000000faaa0000faaa0000cc00ff00ff0000005050005050500000444400004444000030303030303000000000fffff0f000000000fffafafa00000000ffccffcc00000000555500000000000033003300ffffffff00ff0000ffffffff00cc00ccffffc0c0c0c0c0c0ffff0000f0f00000ffff0000ccccccccffff00000f0f0000fff0f0f0f0f0f0f0fff0ccc0ccc0ccc0fff00000fff00000ff332222ff332222ff330000ff330000ff00ff00ff00aa00ff00ff00ff000000ff00ff000000ff00ff00aa00bb00aa00ff003300ff003300fafaeaeaeaeaeaeaf3f3f3f3f0f0f0f0f3f3f3f3c0c0c0c0f3f30000f3f30000f0f0c0c0c0c0c0c0f0a0a0a0f0a0a0a0ddccddccddccddccccccffccccccffccccccccccffccccccccc8c8c8ccc8c8c8cc000000cc0000003f3f00003f3f000033ff000033ff00003333333333003300333232323332323230307070303070700f000f00ff00ff0000ffffff00f0f0f000ff00ff00aa00aa00aaaaaa00aaaaaa005050500050505000444444004444440000aaaaffaaaaaa00000000fff0fff0ffffffffffff0000ffffffffffaaeeaafffffefeeeeeeeeefffffcfcfcfcfcfcffffeaeaeaeaeaeaffffccffccccccccffffccccccffccccffffaaaabbaaaaaaffff00ff00000000ffff0000ffaa0000fffafafaffaaaaaaffaaaaaaeeaaaaaaff00ff0033003300ff00ccccffccccccff00aa00aa00aa00ff000000cc000000faaaaaaafaaaaaaaf3f2f2f2f3f2f2f2f0fff0ff00000000f0f0a0f0f0f0a0f0cfcf0000cfcf0000ccccccccffccffcccc888888cc888888c0f0f0f0c0f0f0f0bbbbaaaaaaaaaaaaa0f0a0f0a0f0a0f088cc88cc88cc88cc333300000000000033003300000000000f0a0a0a0f0a0a0a0f0000000f0000000c0c0c0ccccccccc0000ffffffaaaaaa0000f0f000f0f0f00000505050505050000050500000505000000000ffcccccc00000000ffaaaaaaffff0f000f000f00ffcc8888ffcc8888ffc0c0c0ffc0c0c0ff00ffffcc00ccccff000000fff0f0f0ff000000ffccccccff000000ff330000fcfffcffcccccccccccccccc00000000afffaaaaafffaaaaaaaaaaaaffaaaaaa5555444444444444500050005000500044444444444444440f00ff000f00ff00000044444444444400000f00ff00ff00ffffffffffccccccffffffff00ccccccfffffafafafafafaffffeeaaeeaaeeaaffffccccffccccccffff330033003300ffff000033000000fffafafafffafafaffeaeaeaffeaeaeaffcc0000ffcc0000ff00fc00cc00cc00ff00bb00bb00bb00f3f0f0f0f3f0f0f0f000a000f000a000eeeeeeeeeeeeeeee0f0f0c0c0c0c0c0c00ff00aa00aa00aa00000000fff0f0f000000000ff0000000000000033330000ffff333300000000ff0c0c0cff0c0c0cff00f000ff00f000faaafaaafaaafaaaf0000000f0000000ccffccccccffcccc0f005f000f005f0000f000f000f000f0ffffffffff00cc00ffff0c0c0c0c0c0cff00330033003300fafaaaaafafaaaaaccddddddccccccccccc0ccc0ccc0ccc0cc00cc00ff00ff0000ffaaaa00ffaaaa00ff00ff0000000000ff000033ff0000fffff0f0c0c0c0c0ffeeeeeeffeeeeeeff00000000000000f300f300f300f3003f003f003f003f00333033303330333000cc00cc00cc00cc0000f0000000f0000000cccc0000cccc0000550000005500ffffffffcc00cc00ffffcc00cc00cc00ffccccccccccccccffaaaaaaaaaaaaaaff0f0000ff0f0000ff00ff000f000f00ff000f00ff000f00ccffccffcccccccc555500005555000050505050505050500fff0aaa0fff0aaa0f0f0f0f0000000000ff0000ffff0000ffffffffc0c0c0c0ffccffccccccccccfcfcfcfcccccccccfafafafaaaaaaaaa33222222332222220000ffff0000ccccf0f0f0f000000000eeaaeeaaeeaaeeaaccffffffccccccccbbaaaaaabbaaaaaa0fff00000fff000000ff33ff00cc00ccfff0fff0fff0fff055005500550055000000aaaa0000aaaaffffffff0c0c0c0ccccc0000cccc000000f0f0f000f0f0f00000f0f00000f0f0ffffff00ff00ff00fffffafaaaaaaaaaffff000033330000ff00aa00ff00aa0033000000330000000f0f00000f0f00000000330033003300ffffffffff000000ffffffff0f000f00ffaaeeaaeeaaeeaaeaeaeaeaeaeaeaeaff000f000f000f00fffff0f0fffff0f0fffff000fffff000ffccffccffccffcc00ffffff00ccccccffffffffff00ff00fffffffff0f0f0f0fffffcfcccccccccfff0f0f0fff0f0f0f0f0a0a0f0f0a0a000ff00ff00cc00ccffffeeeeeeeeeeeeffffffffffaaaaaac0c0f0f0c0c0f0f03333222233332222ffff000000ff0000f3f3f0f0f3f3f0f0303030303030303000000000cccccccc0000ff000000ff0000ffffff00000000ffff0000cccc00000000ffff0000000000cccccc00ccccccffffccccffffcccc333333330000000000ff000000ff0000f0f00000f0f00000ffffaaaaffaaaaaac0c0c0c0c0c0c0c0fffff0f0000000000000ccccccccccccfcfcfcfcfcfcfcfcffff0000ff000000ff00ff0000000000cccc8888cccc8888ffaaeeaaffaaeeaa33330000333300000000ff00ff00ff0000000000ffff00000f0f0f0f0c0c0c0c00000000f0f0f0f000000000ff00ff000f000f000f000f00ff00cc00cc00cc000c0c0c0c0c0c0c0cff00ff00cc00cc00fffff0f0f0f0f0f00000f0f0f0f0f0f0cc00cc00cc00cc00ffccccccffccccccff00cc00ff00cc00f0f0f0f0c0c0c0c03300330033003300f000f000f000f000ffffaaaaffffaaaaffffccccccccccccffffaaaaaaaaaaaaffffffffccccccccffaaaaaaffaaaaaaff000000ff000000ffff000000000000aaaaaaaaaaaaaaaaffffffff00000000ccccccccccccccccffff0000ffff0000f0f0f0f0f0f0f0f0ff00ff00ff00ff00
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
def s0_d_1 := dS 3 [0x532]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 2 := lowSearch s0_B s0_l_1 (by decide +kernel)

def s1_T : Nat := 2893606913523066920
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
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
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,32]
def s1_QM : List Nat := [1,2,4,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 63 2 6 64 (ofL [65]) (ofL [4095]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 := dS 4 [0x5313]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 1 2 [0x1e0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 7668058320836127338
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (14757395258967641292,2,[0,2],false) := mkSlice (w := 2) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (17361641481138401520,2,[0,1],false) := mkSlice (w := 4) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(14757395258967641292,2,[0,2],false),(17361641481138401520,2,[0,1],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_1
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,32,64]
def s2_QM : List Nat := [1,4,16,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 2 2 15 4 4 16 (ofL [4369]) (ofL [65535]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1]]
def s2_d_2 := dS 3 [0x5e92]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 2 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 1 = s2_d_2.length := by decide +kernel
def s2_d_3 := dS 4 [0x5313]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 1) (nx := s2_x_2) (dH s2_P 2 5 [0xd10]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3182967604875373612
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (12297829382473034410,2,[1,2],false) := mkSlice (w := 1) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(12297829382473034410,2,[1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32]
def s3_QM : List Nat := [1,2,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 31 3 5 32 (ofL [1057]) (ofL [32767]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_2 := dS 8 [0xc7e313f5e313]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 1 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := by decide +kernel
def s3_d_3 := dS 4 [0x5313]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (dH s3_P 1 4 [0xdd0]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 := dS 4 [0x5313]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 4485090715960753726
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,2,[1,2],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,2,[1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32]
def s5_QM : List Nat := [1,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 7 5 3 8 (ofL [4681]) (ofL [32767]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_2 := dS 8 [0x315de3383d13]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 1 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := by decide +kernel
def s5_d_3 := dS 4 [0x5313]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (dH s5_P 1 4 [0xd0d]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 1880844493789993498
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (3689348814741910323,2,[0,2],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(3689348814741910323,2,[0,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,16]
def s6_QM : List Nat := [1,4,32,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 31 3 5 32 (ofL [1057]) (ofL [32767]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_2 := dS 8 [0xaa513583d13]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 1 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := by decide +kernel
def s6_d_3 := dS 4 [0x5313]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (dH s6_P 1 4 [0xd00d]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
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
def s7_d_2 := dS 4 [0x5313]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 0 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 3233633873789201632
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (4919131752989213764,2,[2,3],false) := mkSlice (w := 2) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceD := [(4919131752989213764,2,[2,3],false),(18374966859414961920,4,[0,1,2],false),(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,1,3],false),(17361641481138401520,3,[0,1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_4
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,1,2)]),(4,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [32,64,128,1024,2048,8192]
def s8_QM : List Nat := [1,2,4,8,16,256,512,4096,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 6 6 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,4,1,3,2,5,6]]
def s8_d_3 := dS 5 [0x5e9a814]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 6 2 [0x1]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := by decide +kernel
def s8_d_4 := dS 11 [0x5a83145e93105]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 1) (nx := s8_x_3) (dH s8_P 6 15 [0x62210e010e01d043]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 2 = s8_d_4.length := by decide +kernel
def s8_d_5 := dS 5 [0x53104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 2) (nx := s8_x_4) (dH s8_P 6 17 [0x4e20d2050d2e34e43300]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 3092331279373970154
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,32,64,128,512,2048,8192]
def s9_QM : List Nat := [1,4,16,256,1024,4096,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 := dS 5 [0x53104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 1 1 [0x0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 182398568089780872
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (723401728380766730,2,[1,3],false) := mkSlice (w := 1) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(723401728380766730,2,[1,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,128,512]
def s10_QM : List Nat := [1,2,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 2 2 8191 3 13 8192 (ofL [67117057]) (ofL [549755813887]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1]]
def s10_d_4 := dS 5 [0x53104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 2 4 [0x1e13e0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 3380566053639302890
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,3,[0,1,3],false),(18374966859414961920,3,[0,1,2],false)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192]
def s11_QM : List Nat := [1,4,16,256,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 4 4 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[2,0,1,3]]
def s11_d_4 := dS 6 [0x5358105]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 4 1 [0x0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 1 = s11_d_4.length := by decide +kernel
def s11_d_5 := dS 5 [0x53104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 1) (nx := s11_x_4) (dH s11_P 4 8 [0x30d9e29e1]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 4534631067787607790
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192]
def s12_QM : List Nat := [1,16,256,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 := dS 5 [0x53104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 1 2 [0x4e0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 16918030148870662856
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s13_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 := dS 5 [0x53104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 0 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 772379121664133816
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (2459565876494606882,2,[2,3],false) := mkSlice (w := 1) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(12297829382473034410,4,[1,2,3],false),(2459565876494606882,2,[2,3],false),(71777214294589695,3,[0,2,1],false)]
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
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,16,32,128,512,2048]
def s14_QM : List Nat := [1,2,4,64,256,1024,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 5 5 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[3,0,2,4,1,6]]
def s14_d_3 := dS 10 [0xb2d518b4f7e108b4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 5 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := by decide +kernel
def s14_d_4 := dS 17 [0xb2d531055310dc55108b4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (dH s14_P 5 9 [0x511d03d30]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 3 = s14_d_4.length := by decide +kernel
def s14_d_5 := dS 5 [0x53104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 3) (nx := s14_x_4) (dH s14_P 5 15 [0xdd0112d2e125e41e2]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 1079191527864536826
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (4919131752989213764,2,[2,3],false) := mkSlice (w := 2) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(4919131752989213764,2,[2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s15_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1]]
def s15_d_4 := dS 5 [0x53104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 2 4 [0x3e011]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 12948046500200494
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32]
def s16_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 4095 4 12 4096 (ofL [68736258049]) (ofL [281474976710655]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 := dS 5 [0x53104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 0 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 1152376138517843966
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (1229782938247303441,2,[2,3],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(1229782938247303441,2,[2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048]
def s17_QM : List Nat := [1,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 2 2 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1]]
def s17_d_4 := dS 5 [0x53104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 2 4 [0x8e011]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 12316407014408104684
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s18_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 := dS 5 [0x53104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 0 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 862452488622050296
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1229782938247303441,2,[2,3],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s19_B s5_B s5_L (by decide +kernel)
def s19_Z : List SliceD := [(1229782938247303441,2,[2,3],false),(6148914691236517205,4,[2,1,3],false),(14757395258967641292,3,[0,2,3],false),(1085102592571150095,3,[0,3,1],false),(12297829382473034410,4,[1,2,3],false)]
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
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,4,5,6,7,8,9,11],[0,1,2,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,16,32,64,128,256,512,2048]
def s19_QM : List Nat := [1,2,4,1024,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 5 5 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,2,3,1,4]]
def s19_d_4 := dS 22 [0x9531055310dc5e8510451b904]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 5 11 [0x220012e01122]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 4 = s19_d_4.length := by decide +kernel
def s19_d_5 := dS 5 [0x53104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 4) (nx := s19_x_4) (dH s19_P 5 21 [0xd2d210101d0d103e32e41e30]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 792082670686178046
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,16,32,64,128,512,2048]
def s20_QM : List Nat := [1,256,1024,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 := dS 5 [0x53104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 0 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 283168147373949934
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s21_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(3689348814741910323,3,[0,3,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,32,64,128,256,512]
def s21_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 2 2 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1]]
def s21_d_4 := dS 5 [0x53104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 2 4 [0x3e011]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 786453085251308266
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,32,64,128,512,2048]
def s22_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 := dS 5 [0x53104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 0 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 12460524401540771052
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s23_QM : List Nat := [1,2,16,256,512,4096,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3 := dS 5 [0x53104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 0 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 12609145457021333244
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768]
def s24_QM : List Nat := [1,2,256,4096,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 2 2 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1]]
def s24_d_3 := dS 10 [0x51b904cc3104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 2 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 2 = s24_d_3.length := by decide +kernel
def s24_d_4 := dS 5 [0x53104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 2) (nx := s24_x_3) (dH s24_P 2 4 [0x1dd0]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 1080317444951510782
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s25_B s4_B s4_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s25_QM : List Nat := [1,256,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_3 := dS 5 [0x53104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 1 1 [0x0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 211109453807616750
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,32,64,128,512]
def s26_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_3 := dS 5 [0x53104]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s26_P 0 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 1138522884710127752
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12297641735351828480,3,[1,3,2],false) := mkSlice (w := 17) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (1229782938247303441,4,[3,2,4],false) := mkSlice (w := 0) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (12249977906276641280,3,[1,4,2],false) := mkSlice (w := 9) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (264913582878960,3,[1,3,0],false) := mkSlice (w := 4) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (4919131752989213764,4,[4,2,3],false) := mkSlice (w := 2) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (3674993371882992384,4,[4,0,2],false) := mkSlice (w := 8) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (280375465148160,3,[1,2,0],false) := mkSlice (w := 8) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (18374966859414961920,6,[1,0,4,2],false) := mkSlice (w := 8) s27_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (1224997790627664128,2,[2,4],false) := mkSlice (w := 8) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (6148914691236517205,6,[1,3,4,2],false) := mkSlice (w := 0) s27_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SliceProp true s27_R s27_T (1085102592571150095,4,[1,4,3,0],false) := mkSlice (w := 0) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SliceProp true s27_R s27_T (17361641481138401520,6,[1,0,3,4],false) := mkSlice (w := 4) s27_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_15 : SliceProp true s27_R s27_T (4899991162510656512,2,[2,4],false) := mkSlice (w := 10) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_16 : SliceProp true s27_R s27_T (6148820867675914240,3,[1,3,2],false) := mkSlice (w := 16) s27_B s4_B s4_L (by decide +kernel)
def s27_Z : List SliceD := [(12297641735351828480,3,[1,3,2],false),(1229782938247303441,4,[3,2,4],false),(12249977906276641280,3,[1,4,2],false),(264913582878960,3,[1,3,0],false),(13889313184910721216,4,[0,3,4],false),(14699973487531969536,4,[0,2,4],false),(5787213827046133840,4,[1,3,4],false),(4919131752989213764,4,[4,2,3],false),(3674993371882992384,4,[4,0,2],false),(280375465148160,3,[1,2,0],false),(18374966859414961920,6,[1,0,4,2],false),(1224997790627664128,2,[2,4],false),(6148914691236517205,6,[1,3,4,2],false),(1085102592571150095,4,[1,4,3,0],false),(17361641481138401520,6,[1,0,3,4],false),(4899991162510656512,2,[2,4],false),(6148820867675914240,3,[1,3,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_16
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(5,[(1,0,2)]),(10,[(1,1,2)]),(11,[]),(8,[(1,0,1)]),(12,[]),(10,[]),(13,[]),(7,[(0,1,2)]),(4,[(1,0,2)]),(14,[]),(14,[(1,1,3)]),(12,[(0,1,3)]),(12,[(0,1,2)]),(12,[(0,1,2),(0,1,3)]),(14,[(1,1,3),(0,0,4)]),(10,[(1,2,3)]),(10,[(3,2,3)]),(10,[(2,1,2)]),(5,[(2,0,2)]),(12,[(2,1,2)]),(15,[]),(6,[(0,0,2)]),(7,[(3,1,2)]),(14,[(1,2,3)]),(6,[(2,0,1)]),(14,[(1,1,3),(2,2,3)]),(16,[]),(14,[(2,2,3)]),(6,[(3,0,2)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,7,11,12,14,15,18,19,22,23,24,25,26,27],[0,1,2,4,5,6,8,9,10,13,16,17,20,21,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,128,2048,4096,16384,32768,262144,524288,4194304,8388608,16777216,33554432,67108864,134217728]
def s27_QM : List Nat := [1,2,4,16,32,64,256,512,1024,8192,65536,131072,1048576,2097152,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 39 39 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,3,4,6,5,7,8,9,10,13,11,12,16,15],[14,20,17,19,22,18,21,23,24,25,26,27,28,49,29,40],[43,45,47,30,39,41,42,44,48,55,74,78,46,57,60,73],[79,109,126,155,50,58,61,62,64,67]]
def s27_d_3 := dS 65 [0x39ce74844a5803d48491d5898484587c9d484c0dda587489a6d17471d1765d4c2d8917458765d4845865d24848993d587489582b74c2d895824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s27_P 39 3 [0x9b2e3a]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 13 = s27_d_3.length := by decide +kernel
def s27_d_4 := dS 427 [0x4a55803d2535803d082558089824558089825e4d3587491d558982514e53589b54a55879b55587989b528d35879b53587089b55589829b5fcb4d53755358710e5fc53f2d75fadfc530568e4d3582568358d6d2553586ed75bc35879b53a6d1748571d32d31753add7048571d4a1748571d17984853add02485c2d31748532d35848432d3587485358703d4854a5874845879848432d358248558982484c0d3583c25c0d3587485393d58748591d35874853587489b532d35814853582b7485c2d3582485170c9d48510c9d2485da587484da5872485c0dda58025da5817485c0dda102589a6d10258a8913c471d8917417065d4851065d24858a892b105892b1705c2d89102589583c24895874848958724858993d58025895813c2589581748589582b0258993d102568d892b0258996d104854a5587485558798485c0d5358754acc17485cc179848546d317485]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 13) (nx := s27_x_3) (dH s27_P 39 128 [0xac0a3e30e23b2c1ada3a9b1a17b73adb0e22e3a2b3a3a9bdad0a1aac3a33deb1a0e0a6b9b30a33b32b3a28a8a30acb0a33b38bbbd05bab3aeb22b8b220a0ad2b0ad02c1a7b3a0d00a0d3a6b7cb5bdbdab220a23a3a2bb21a1ad3a3addab25b0dd0888a218873a]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 73 = s27_d_4.length := by decide +kernel
def s27_d_5 := dS 958 [0xfc6853582691d6853582668535829b66853e2d582694d5a83126a83172d02632be1025e0d53587553586ed026bc358725bc91d358026bc358029b6bc7c3580263a6d102486b9e1024853ae1024858a313c48571d31748532d31048532d31704864a170485170984858a31748532d31024864a10248510982485c9e1024852ae1024858a32b1048632b170486c2d31024863583c2485358748435872485c0d35802486393d580248691d3580248635802489b635813c2486358174853582b024867c35802486c0d3102486393d1024868ada10485da170485da1702486da2b102486da0a10248609da02485da5802485da58102486cad32b10263ebe10248671d8910258913c0258a891048589170485891702486a5d891025892b1025892b102486890a102486098902485895802485895810248668d89102486a5d89310268932b1026da891025da8910248668d310248669891024863bdd102486da9c102486683582485aa891024863aae102486396d1048531000e4854a5170486517098486c2d53102653583c2553587485535872486c0d5358026535813c26535817486c0d531026da102485da52b10265890a1026891024855892b10264acc51726cc5179826cc31748553cbe02531020e48546d53172646d310248636d50a102636d102485f8d10248594dd0d53026d0d5358726fcd0d53026d0d891025a4d32b1026,0x309d1008264a100825100898254a510082651008982609e3172d026abd3172d0265358703d264a55872555898245587982528d35872535870825535870826fc535875e4d35802591d5358726535803d29b6535879b55358729b6358d6d025b4d5358726fcb4d5302653580210e65358f2d726fad5358026fc53f2d02653e2df2d026535801d2594d53582535872d025e4d31025e4d35810265358179b631d6d02507e51025]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 73) (nx := s27_x_4) (dH s27_P 39 974 [0xfdc111e21e01e200172200cc01a2e005af004c01a058f057f00aaaa0d6e2054f2048f223315e3ad90053f2b3a3a9baa0d30a1ad93a990e3051f90e3045f1a0e0a03bfd99b30a990e3050f90e30300330e2032e06c2b3a211d3711990e399044f0e10e7bc7992e31c93111e21e01e200173c047f055f2038fd046ffb2dada1e22a3204df230e2036f21a0a2d1bd04cf2204bf30cd3fc0a22035f1a3d1ad0a30a1a0a1ada1b1bd1e30c5c37a7a042f034f31a0a0e3d30add041f23d046f033fd327ad330acd3322047f1e3003322ec3b330a331add0eb332203ff28b1e200a0e200e22b0022fc2ec21e0ad002b042f7dea026f020f020f0e20a0a22ba8a8a1e2dd2d2baba20e0adbad0ea004c00e20220d00a0cc00e214e2036f2ac28b1a27200d2203c220a0a1e020d1e23a3a002038f22035f23b21e1ad3a0e03a034f1d2200220220ea0ba0dd0eaeaeb11d8b002cea7ea0001ff3a3a1e20a0aea22ea3a3a22d1e2dd22deaea21a1a2dd2dea0dd077b04e0a00110ababa7001300e100e73a3a0a1a1a0a1a0a0e31a2277b00e719979937d12e0a00dbbb91886b5b974a0e31e4da0e2da21a1a3a3acb228828dd0e2da232da2da20a21a3a688a2da3d242408232da0e20111e2110010111e2eaea2201001bb15b73a3a08808dd3e0aaaa1ab2e055004a03a3a2e01101002200abd3a10111e200e11e20e075423122002200201e1,0x1e90a2e37c9306cffafa0e306ff4052f506ef0e3068f3d33051f3db3381e62e43306af064f34e8a1c7e8a2e633067f406af40e3050f36b38a38a7c306cf1e3066f553a0e38a38a332a3da30eda332a30e2da33065f3d1a0e3d30a22d22da3e3063f061f0efa3833206bf2322d323305ff252e23d0c1efa3d0b3388dd22dd0b3d05cf5c33523305ef2063f8a23062f5586d525d4a4a50e2061f8a2060f230e5dd55334a4a1e4334a4a993e433520eba2e21e03300e266003ad34844884843ad4841e21e03e3205df822a22d0e305cf553a0e38a38a2a3da2a30eda9335d91e305b]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 146 = s27_d_5.length := by decide +kernel
def s27_d_6 := dS 927 [0xd02653172d026530a172d0275358725fc535802691d53580265358029b653e2d58026b4d53580265358f2d026535817267c535802653580a026fc531026fc5358102791d531026531029b653581029b753e2d1026531f2d02653581f2d02778e3102581d530a102781d695102653bdd102659c1023a606e53102631be1025685358257c5a8310275a830a10275396d10265310200e68ae0d53106e0d53170609e0d53026e0d5358026e0d53581027e7e531026d7e531026bc8a31026bc317026bc7c31026bc30a1026bc093025bc358025bc3581026310248571d3102486313c024868a3104858a3102486317048531702486a5d310248632b1024867c310248630a1024860930248535802485358102486da102485da3102486cad3102486310248992f68910248589310248669310248681d31024863102483a69c3102486683102486a83102486aa3102486e931024865313c0268a531048653170486531702487532b1026532b102487530a1024870953024865358024865358102487da51025da51024865891025589102486e0d3102486cc531726cc530a1027cc3102486538e3102671d5310265310220e6a7e53102646d53102636d51025cc36d510265f8d1025cc5f8d1026d0d5317027d0d530a026d0d5358026d0d3102486a5d53102697e531026b4d531026a4d530a1027a4d3102486a4dd0d31026383d102486,0x53bbe1026528e310268a5317268c5310264a510254a51702651098255170982628d3170263100825317008265310082653170082753101d026518e3102694d5310267c530a026abd530a102764e30a10263172d02530a172]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 146) (nx := s27_x_5) (dH s27_P 39 3129 [0x4b1000e22e01006000e3a0022ec24c28828dd22033f202a2a1e2aaaa2232232aa2aa2aa1e03a03ff68172aa30e01010554a4114d664a00414157a0e5001e7a01ab50043c036f50e01010554038f50e0100e53e2424848280e21e53e2521e5424e560e26d1e2dd2d224a55624848288a1e2caca593e2ca2ca2ca2ca6dd4244a5d004a48527a2ca01011e61e42e64771d0e010104ee40e13e2404d220e072e07070707112e73e801ff00d3e8ce1d1182e15bae13e201ff00d224010e012e01010104e11e2001e11e23355017711e8dd00033f0aaaa001883e0aaaa1eb0e06610e0303a02c40e061e0d00e20880166e03b0e0118b5507b100db7011e3a001662e314411e0610162e022022004b02204a4401100e44e06161010e03a40404d04a3a3a4141614e0d02e3a220e022334401100e4012a003ad3a3a5d0e3a53003144100144116611e8022f00d3e80e1d09ee10088001160e11e00e3a03a06e61e42e64be71d710e616e410066000e61661e00e3a4400e166cb44a14210e0505044d4a0051e05000e50e0551442dd4a1e45251e25525253e2510e6228448441122041e02201d0146e050e050500e1770e022005005522660501100e43e2005226605014417a3e0222e051e00e501100e42e0107170e11e20d2270e1771171171177117171717110e02205500e10e4171440e11e40e11e2717711771177177171717172e1,0x2074f2a7c2a1e3067f0a2205bf1a1e0a3d1ad0a30a331aaa3002d02a2a021bd32204e3073f2a2e3066f05af31a0a37d31d3710022051e02200059f0051f0e501e207a0d100d70155dd500507a7a06cf0e5003d22069f00065f060f058f057f050f71710e03002e306bf0031e010e3220301771599300500599551e922300064f056fbaba71710e56e2a3063f0a22055f1a31a0a31e0a7a221e352a7a2a1a0a0a50eca2a0e2d2e2a2dd2a2ad22d9dd90e7a062f0a22054f1a0a1a0a1a5c0e2a0e0a1a0a1a552ad2a2ad32a7a22d7ad7a97a7a5225d00d30035522061f053fbaba0a1a0a1a71717702e2d00ddba00dba00ddba22ddfb6c1c0c000a0a221eba7111e0a0106c1c77000c1e0a1eba0e1000a0a22baba55700111e20d2200e10e701e21d551fb6e13e21eba22bc770e01e12d00d22d00ddead00ddea00ddea22ddbc6c1c04cf001a1a221deaea0e11e1add1a1add100104cf001a1a221048feaea10e7001a1a221d552e10a0e30a0a7d0102e10a0a223355700111a1aba01a1a0e02e1a2e01a1a221d55112e01e13e0a3eba0a0a772e00a0a7111a0e31a1ad11002e71a1a2233552e11e0ad0aba73e1a00730070e1a550e7112e0a12e0a00130010e0a552e11e0a7d5771d007d370d00e0a22710e7111e1aba12eba0013001a1a22170e10061161e2041f2cc4244a4141aa1e2000e2a1e2aa3e2088083e204b04b04b0,0xe34a934a364644205d1e00b4a1e030901445e02004040e0fa04006060e04afafa40013e064d4240e4a021f34a4a4e90e341314340e34a30131d3014e011400220101606400100e203e505424612ca051e61e42e69e41e12ace71104660010e61000e1095f40e0881e41e86e104bf5e166d011e6113e38811331e41e87e12e82e33e80e12a0bee1dddd3e83e8a3a5c2e8a3a2e84e4886e41661d661611d66445e644015e7046f31e71d3015e63e4662e44e0045f00220e802a0e24e02208df20e30034e210e61822a1e2522552e284422a0e21e50e2d32558a9922552e24a2d284422a22354a444a4a0024f02a2e920010010e2444a144110013354a3303e3224a00144110013e903e955017712a6e011e93300e308bf92e33a3713173712a3aaaa92a3aaaa355005088f0e303050177007e50554e9300717332e57a350e9333a020f2e3a1e5ca3e52a01ee51b0e9d99dd90e593a8a98a3a98a3a3a8a3a8a3a2aaeca1e3a5335d590e5953300355990e8a553a71712a7e51e16e2a31e7a1e33e2abc700fb170017221717100221e0083f00e20005ef01a003b0220d550d100d701aaaa1e2084f03e21122a2a32e2075f206ef522069f2205df21a72212a200d2023f00078f3e2a068f0a0005cf1a2e0a1a0a1a6a0e0102a8c990901a0a0a3e0208c0e90092a2a000a001a0e012e955017712d2a2a22d1bd2a8c2a322077f0e2a2,0xe31e616363660aef64e307ff3fc034f637370b6f30b4f5e90e30adf92e33a331317370e32a3aaaa92a3aaaa30102a0020031e22e300d3e2a30030a001a2e0a331a332a3220020022aaaa300e30acf92e31a33d31ad30a31e01e24004a2240011e03e2030aa00a01a220010abfdd220e0aa300200602e309cf0b343e34140e30e010100220e011e21e514010055003e99c94a9090f996b025f4e9449409144110010e95e30440e04110b2f433554e90e37170e3557a3520030102a001e22e7a52209af4a5004a3003ba2208ffba00d4a554a33500599000e9223551e3dba31e03e21e540011e01e202e505050010e0550e60aaf30a8f0a6f0a5f3430a8f9ad368868366d8dd663686808df308bfda074f073fec03ff33ddadd30a3fda0a0fda866899d0e94a9933094f0e90a2f09ef0e96232443fa98448ca592d2950bd94a4a90b4a093f0b08af070ffa4a09cf0b4a9984485220e4afafa2429ad0efaddfa0e94a94a021f021f4848092ffa2525089f06ff2e94a33999c94a4a9091f948986940e94a09df2ca95d9252dd4a558a2ca24a1e2ca92d21e528826642e2d2d291e2dd550e8a24248ca3e21eca23e344e300097f404340e80e34366368337c34c33cb33da000e34a4a31e4088f06bf44d0b36624a4a93660e4a844852253344d4e9004a41e4a69690e4840e92ca95d9250090e31e933bb0e3420462e321440e130d00,0x8e9433004140e90e010100220e011e20404a140100e2003300e3008c0030e013030e00e34a4e344033144110018862e33e80e107cf09ee1332e80e30b0f84e3080f3044f035f831310b7f30b5f18be600ee40aff6440e707bf735e61e460]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 133 = s27_d_6.length := by decide +kernel
def s27_d_7 := dS 157 [0x8a53102653170267c531026530a102609530255358025535810266953102681d531026531023a659c31026685310265a831026aa5310265e931026e0d531026bc31025310248553102486cc531026d0d531026a4d5310265383d1026]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 133) (nx := s27_x_6) (dH s27_P 39 1097 [0xca1e5adcadca86680e5a6d5a9a4d9a9a4d9a9a5a440e644ddd4addd4a0e40e6484846640e64846480e4884488072f069f505bffc55a6658b1e9a4ca56b4a55dd5584481e61e42e64080fde71054fce7114e6be46a11e4d744113e8404d3e8d7e86e1053fbe140e810e60e1d10e4de1ae69e42e63e4118c1e601ee71052f710e610e41e13e82e33e81e1d3e12e40e810e60e1d10e46e1051f01ee16a0e1d2e11e66e4d643e69e71050f710e610e412e844880e414e48e74e64d4d05ee61166112e610e46e16c04ee12e61e42e67e45e711c2e710e42e1d0e4d5e60e417e74111e81e42e800ee41144114411440e175e104df05ee12d00d2e3d525dd7171717175516a11dc7e6a5e1d26062fb0d31e5db0111e711068f6adc6a1bd1bd5d5dd51b5dd717171717551d04ee6a2ad2ad2add2add7ad7ad7ad7add7a2a7addddddddddddd2a2add7a7ad0e1623c060d22d00dd557b055dd505dd525dddd771177dd11717171717551dc6a6ad3e6a1103bf6a0e2a6a6a12c6a0e7a6a6a1bb6a6a1ab6a6a10e5a6d5a505d3e5a61612e61616a6a1d0e6a1663e6a181e6a1d0d0d0d00e1d3a1e56b0d1d166d4d611662200d0e54d1e54d5414141410e416a6a1d2e6a1410e4115b3e50d550d5526062d02e11e4110e41e8404d3e8ce1d1182e1dae71177117710e6117710e43e14e61e42e644114411440e15a11440e19a04ee1dbe13e6a,0x5a1e60a9f990093e5a6886882e6868076f006ff0065f064f04bf001e5a04b04b86681e5a0a9f5ad94049088f0881e688103c0d010660a9f5e5ad5a1e30e5a66094f5a08df5a43d343085f36886883e6dd88dd66886868075f306efaa063f062f0c5c3cc2e5afb36adaaaadddd133b33aa866830039a1e49c1e9a408cf9a404340b407af1e407c505ff0e0502e504450e4d36063088f09a9c9a131e410557b0d0550e93449c4e9a408bf9a0e4d96369085f39ad9a4081f43494079f3e41d4413306cf505ef046f54c995eb0e9a55db36ad55dddd55cb4451e5a48481e6074f06bf505df045f55a66584480e9a45a9a5a0e41e540e5a6d5adddd9a9a5a686807bf0e5a0e6868073f06afca05cf044f]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_x_7 := toC16 s27_d_7
theorem s27_n_7 : 23 = s27_d_7.length := by decide +kernel
def s27_d_8 := dS 6 [0x531025]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := levelStep_fast (nl := 23) (nx := s27_x_7) (dH s27_P 39 44 [0x5ad5ad9ad9add9a5a9addddddd5a5add9a9addd6add6ad5a5a6ad9a9a6ad6ad6a]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 9 := lowSearch s27_B s27_l_8 (by decide +kernel)

def s28_T : Nat := 1148130563344759466
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (1229782938247303441,4,[3,2,4],false) := mkSlice (w := 0) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (14757395258967641292,5,[0,4,2,3],false) := mkSlice (w := 2) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s28_B s15_B s15_L (by decide +kernel)
def s28_Z : List SliceD := [(1229782938247303441,4,[3,2,4],false),(3674993371882992384,4,[0,2,4],false),(14757395258967641292,5,[0,4,2,3],false),(17361641481138401520,5,[0,1,3,4],false)]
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
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,5,7,9,11,12,13,14,15,17,18,19,21,22,23,24,25,26,27],[0,2,4,6,8,10,16,20,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,32,128,512,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,16777216,33554432,67108864,134217728]
def s28_QM : List Nat := [1,4,16,64,256,1024,65536,1048576,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 4 4 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[2,0,1,3]]
def s28_d_6 := dS 6 [0x531025]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s28_P 4 16 [0x1e21e32e2304e10002ee12e0]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 1092749811908229674
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,4,12),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s29_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (6148914691236517205,5,[3,4,1,2],false) := mkSlice (w := 0) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (1229782938247303441,4,[3,2,4],false) := mkSlice (w := 0) s29_B s1_B s1_L (by decide +kernel)
def s29_Z : List SliceD := [(3689348814741910323,6,[0,3,2,4],false),(6148914691236517205,5,[3,4,1,2],false),(1229782938247303441,4,[3,2,4],false)]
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
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,5,9,11,12,13,17,19,21,24,25,26,27],[0,2,4,6,7,8,10,14,15,16,18,20,22,23,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,32,512,2048,4096,8192,131072,524288,2097152,16777216,33554432,67108864,134217728]
def s29_QM : List Nat := [1,4,16,64,128,256,1024,16384,32768,65536,262144,1048576,4194304,8388608,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 3 3 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2]]
def s29_d_6 := dS 6 [0x531025]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s29_P 3 6 [0x6ee02e2de1]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 18445313518887168746
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,16,24),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,5,6,7,9,11,13,14,15,17,19,20,21,22,23,24,25,26,27,28,29,30,31],[0,2,4,8,10,12,16,18])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,32,64,128,512,2048,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_QM : List Nat := [1,4,16,256,1024,4096,65536,262144]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 255 24 8 256 (ofL [72340172838076673,4521260802379792,72340172838076673,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := []
def s30_d_4 := dS 6 [0x531025]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s30_P 0 0 []) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 68385096368059362
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (6148914691236517205,6,[2,1,3,4],false) := mkSlice (w := 0) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s31_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s31_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (71777214294589695,4,[2,0,4,1],false) := mkSlice (w := 0) s31_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s31_B s3_B s3_L (by decide +kernel)
def s31_Z : List SliceD := [(6148914691236517205,6,[2,1,3,4],false),(3689348814741910323,5,[0,2,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(71777214294589695,4,[2,0,4,1],false),(1229782938247303441,4,[2,3,4],false)]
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
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,5,6,7,8,9,12,13,14,15,17,20,21,22,23],[0,2,3,4,10,11,16,18,19,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,32,64,128,256,512,4096,8192,16384,32768,131072,1048576,2097152,4194304,8388608]
def s31_QM : List Nat := [1,4,8,16,1024,2048,65536,262144,524288,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 5 5 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,1,2,3,4]]
def s31_d_6 := dS 6 [0x531025]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s31_P 5 8 [0xfee0431e23e1]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 72044305425888234
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (6148914691236517205,6,[2,1,4,3],false) := mkSlice (w := 0) s32_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (4919131752989213764,3,[2,4,3],false) := mkSlice (w := 2) s32_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (1085102592571150095,5,[0,4,1,3],false) := mkSlice (w := 0) s32_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (361700864190383365,4,[4,1,3],false) := mkSlice (w := 0) s32_B s6_B s6_L (by decide +kernel)
def s32_Z : List SliceD := [(6148914691236517205,6,[2,1,4,3],false),(4919131752989213764,3,[2,4,3],false),(1085102592571150095,5,[0,4,1,3],false),(361700864190383365,4,[4,1,3],false)]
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
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,3,5,6,7,8,9,12,13,14,15,16,17,18,19,20,21,22,23],[0,2,4,10,11,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,8,32,64,128,256,512,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608]
def s32_QM : List Nat := [1,4,16,1024,2048,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 4 4 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[1,0,2,3]]
def s32_d_6 := dS 6 [0x531025]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s32_P 4 8 [0x17ee1300e22e0]) s32_cfg (LevelN_nil true s32_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 72043274633736954
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (1085102592571150095,4,[0,4,1,3],false) := mkSlice (w := 0) s33_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (3689348814741910323,4,[0,2,4,3],false) := mkSlice (w := 0) s33_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (14757395258967641292,4,[2,0,4,3],false) := mkSlice (w := 2) s33_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (1229782938247303441,3,[2,4,3],false) := mkSlice (w := 0) s33_B s4_B s4_L (by decide +kernel)
def s33_Z : List SliceD := [(1085102592571150095,4,[0,4,1,3],false),(3689348814741910323,4,[0,2,4,3],false),(14757395258967641292,4,[2,0,4,3],false),(1229782938247303441,3,[2,4,3],false)]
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
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,3,4,5,6,7,9,12,13,14,15,16,17,18,19,20,21,22,23],[0,2,8,10,11,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,8,16,32,64,128,512,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608]
def s33_QM : List Nat := [1,4,256,1024,2048,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 4 4 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,1,2,3]]
def s33_d_4 := dS 12 [0x5302ab53102485]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s33_P 4 0 []) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 2 = s33_d_4.length := by decide +kernel
def s33_d_5 := dS 6 [0x531025]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 2) (nx := s33_x_4) (dH s33_P 4 14 [0xd1221003d0021]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def stop_T : Nat := 72043278709220074
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11),(4,8,24),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3458817291183992832,4,[0,4,5],false) := mkSlice (w := 12) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (217017207094444032,4,[0,3,5],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (4294901760,5,[2,0,3,1],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (65280,3,[2,0,1],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (217020518514230019,6,[0,4,3,5],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1224997790627664128,4,[2,4,5],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (361695345157406720,4,[5,1,3],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (3472275313511104512,4,[0,3,5],false) := mkSlice (w := 20) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (1229782938247303441,6,[2,4,5,3],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (18446744069414584320,6,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (14757395255531667456,4,[2,0,4,3],false) := mkSlice (w := 34) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1426085120,3,[2,4,1],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (18374966859414961920,7,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (71777214294589695,5,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (18446462603027742720,7,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (23925738098196565,4,[2,5,4,1],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (252645135,4,[0,4,3,1],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (17361376567555522560,5,[0,1,3,5],false) := mkSlice (w := 20) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (14757170082422194176,4,[2,0,5,3],false) := mkSlice (w := 18) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (3689348813882916864,4,[0,2,4,3],false) := mkSlice (w := 32) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (6148914691236517205,9,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1080880403494997760,4,[0,4,5,1],false) := mkSlice (w := 8) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (3689348814741910323,7,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (252641280,3,[0,3,1],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (216176080698999552,3,[0,4,5],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (4919131752989213764,4,[2,4,5,3],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (3674993371882992384,5,[0,2,4,5],false) := mkSlice (w := 8) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1085102592571150095,7,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (5787125522518507520,4,[1,3,5],false) := mkSlice (w := 20) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (1085102592318504960,4,[0,4,1,3],false) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (5787213827046133840,5,[1,5,3,4],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (17294086455919964160,5,[0,1,4,5],false) := mkSlice (w := 12) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (1431633920,3,[2,3,1],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (1085086035472220160,5,[0,5,1,3],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (5764695485306654720,4,[1,4,5],false) := mkSlice (w := 12) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (65535,4,[2,0,1,3],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
def stop_Z : List SliceD := [(3458817291183992832,4,[0,4,5],false),(217017207094444032,4,[0,3,5],false),(4294901760,5,[2,0,3,1],false),(65280,3,[2,0,1],false),(217020518514230019,6,[0,4,3,5],false),(1224997790627664128,4,[2,4,5],false),(361695345157406720,4,[5,1,3],false),(3472275313511104512,4,[0,3,5],false),(1229782938247303441,6,[2,4,5,3],false),(18446744069414584320,6,[0,1,2,3,4],false),(14757395255531667456,4,[2,0,4,3],false),(1426085120,3,[2,4,1],false),(18374966859414961920,7,[0,1,2,4,5],false),(71777214294589695,5,[0,1,2,4,5],false),(18446462603027742720,7,[0,1,2,3,5],false),(23925738098196565,4,[2,5,4,1],false),(252645135,4,[0,4,3,1],false),(17361376567555522560,5,[0,1,3,5],false),(14757170082422194176,4,[2,0,5,3],false),(3689348813882916864,4,[0,2,4,3],false),(6148914691236517205,9,[1,2,3,4,5],false),(1080880403494997760,4,[0,4,5,1],false),(3689348814741910323,7,[0,2,3,4,5],false),(252641280,3,[0,3,1],false),(216176080698999552,3,[0,4,5],false),(4919131752989213764,4,[2,4,5,3],false),(3674993371882992384,5,[0,2,4,5],false),(1085102592571150095,7,[0,1,3,4,5],false),(5787125522518507520,4,[1,3,5],false),(1085102592318504960,4,[0,4,1,3],false),(5787213827046133840,5,[1,5,3,4],false),(17294086455919964160,5,[0,1,4,5],false),(1431633920,3,[2,3,1],false),(1085086035472220160,5,[0,5,1,3],false),(5764695485306654720,4,[1,4,5],false),(65535,4,[2,0,1,3],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(8,[(0,1,2)]),(0,[(1,0,1)]),(7,[(1,0,2)]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(8,[(0,1,3)]),(1,[(1,0,1)]),(1,[(1,0,2)]),(20,[(0,3,4),(1,0,5)]),(2,[(1,1,2)]),(14,[(1,0,3)]),(21,[]),(4,[(0,2,3)]),(20,[(0,3,4),(1,1,5)]),(8,[(3,0,2)]),(8,[(1,0,1)]),(22,[]),(12,[(1,0,3)]),(8,[(2,1,2)]),(6,[(1,0,1)]),(2,[(3,0,3)]),(23,[]),(20,[(0,2,3)]),(24,[]),(20,[(1,0,4),(3,1,5)]),(20,[(1,0,4),(0,3,4)]),(20,[(0,2,3),(0,3,4)]),(20,[(0,2,3),(1,4,5)]),(20,[(0,2,3),(1,0,5)]),(9,[(1,0,4)]),(20,[(2,2,4),(2,3,5)]),(20,[(0,2,3),(2,4,5)]),(20,[(0,3,4)]),(20,[(0,2,4),(1,0,5)]),(20,[(3,0,3),(1,1,5)]),(20,[(1,1,3),(0,4,5)]),(8,[(1,0,1),(0,2,4)]),(0,[(1,0,2)]),(20,[(1,0,4),(0,2,5)]),(4,[(2,2,3)]),(20,[(3,0,2)]),(20,[(0,3,4),(2,2,5)]),(20,[(1,0,4),(0,1,5)]),(20,[(1,2,4),(0,3,5)]),(20,[(1,0,4),(0,3,5)]),(20,[(1,0,3),(0,2,5)]),(20,[(0,3,4),(2,1,5)]),(17,[(1,0,2)]),(20,[(0,2,4)]),(25,[]),(20,[(2,2,4)]),(20,[(3,0,2),(0,3,5)]),(20,[(2,3,4)]),(26,[]),(20,[(1,0,4)]),(20,[(0,2,3),(3,4,5)]),(20,[(2,1,3),(2,2,5)]),(20,[(0,2,3),(0,4,5),(1,0,6)]),(20,[(3,1,2),(2,4,5)]),(20,[(2,2,3),(2,4,5)]),(20,[(3,3,4),(2,2,5)]),(20,[(1,0,4),(0,2,3),(0,3,4)]),(20,[(1,0,1)]),(20,[(3,0,4),(2,2,5)]),(20,[(1,1,4)]),(27,[]),(20,[(3,0,3)]),(20,[(3,1,2)]),(20,[(1,3,4),(0,2,5)]),(20,[(2,3,4),(2,2,5)]),(20,[(3,1,4)]),(20,[(1,1,3),(3,4,5)]),(20,[(3,0,4)]),(20,[(3,2,3)]),(20,[(2,0,1)]),(20,[(1,0,2)]),(20,[(1,0,3)]),(20,[(1,2,4)]),(20,[(1,1,2)]),(20,[(1,3,4)]),(20,[(0,2,3),(0,4,5)]),(20,[(1,1,3)]),(20,[(1,2,3)]),(20,[(0,2,3),(3,3,4)]),(20,[(0,2,3),(1,1,5)]),(20,[(3,1,3)]),(20,[(2,2,4),(1,0,5)]),(20,[(2,2,3)]),(20,[(0,2,4),(2,3,5)]),(20,[(3,3,4)]),(20,[(3,1,4),(1,0,5)]),(20,[(1,0,4),(0,2,3)]),(20,[(0,2,3),(0,3,4),(1,1,6)]),(20,[(0,0,3)]),(20,[(0,0,4)]),(20,[(1,0,1),(2,2,5)]),(20,[(3,0,3),(2,2,5)]),(20,[(1,0,4),(2,3,4)]),(20,[(3,2,4)]),(20,[]),(20,[(0,2,3),(0,3,4),(1,4,5)]),(20,[(2,0,4)]),(20,[(3,0,3),(0,3,4)]),(20,[(0,1,2)]),(20,[(3,0,3),(2,1,5)]),(28,[(1,0,2)]),(20,[(3,1,2),(1,4,5)]),(20,[(3,1,2),(0,2,3)]),(20,[(2,2,3),(0,3,4)]),(29,[]),(20,[(0,0,2)]),(20,[(0,1,3)]),(20,[(1,0,4),(1,0,3),(0,2,6)]),(20,[(3,0,1),(2,2,5)]),(20,[(3,0,1),(2,4,5)]),(20,[(1,0,3),(1,0,4)]),(20,[(3,0,3),(2,4,5)]),(20,[(3,0,4),(2,3,5)]),(20,[(3,1,2),(1,0,5)]),(20,[(2,1,3),(1,4,5)]),(20,[(2,2,3),(1,0,5)]),(20,[(3,2,3),(1,1,5)]),(20,[(3,2,4),(1,1,5)]),(20,[(3,3,4),(1,0,5)]),(20,[(3,0,2),(0,3,4)]),(20,[(1,1,2),(0,2,3)]),(20,[(1,0,2),(3,4,5)]),(20,[(1,1,3),(0,2,3)]),(20,[(0,0,1)]),(8,[(0,1,2),(0,1,3)]),(20,[(3,1,3),(0,2,3)]),(20,[(1,0,3),(0,4,5)]),(20,[(1,0,4),(3,0,4)]),(20,[(2,1,3),(2,4,5)]),(20,[(1,1,4),(0,3,5)]),(20,[(2,1,4),(2,2,5)]),(20,[(2,2,3),(1,4,5)]),(20,[(0,2,4),(1,1,5)]),(20,[(0,3,4),(1,0,3),(0,2,6)]),(20,[(3,0,2),(3,4,5)]),(20,[(1,2,4),(3,1,5)]),(20,[(3,0,1)]),(20,[(1,0,1),(0,2,3)]),(20,[(2,0,3)]),(20,[(2,1,3)]),(20,[(3,0,3),(3,4,5)]),(20,[(2,1,4)]),(20,[(3,0,3),(1,4,5)]),(20,[(0,1,3),(1,4,5)]),(20,[(3,1,4),(2,2,5)]),(20,[(3,1,4),(2,3,5)]),(20,[(0,2,4),(2,2,4)]),(20,[(2,3,4),(1,0,5)]),(20,[(1,0,4),(0,2,3),(2,5,6)]),(20,[(3,0,2),(1,0,4)]),(20,[(0,1,4)]),(20,[(1,0,1),(0,3,4)]),(20,[(1,0,1),(1,0,4)]),(20,[(1,0,2),(0,3,5)]),(20,[(1,0,2),(0,4,5)]),(20,[(1,1,2),(0,4,5)]),(20,[(2,1,2),(2,4,5)]),(20,[(1,1,3),(0,2,5)]),(20,[(3,2,3),(2,4,5)]),(20,[(3,2,4),(2,3,5)]),(20,[(1,1,4),(0,2,3)]),(20,[(0,1,3),(2,4,5)]),(20,[(2,0,2)]),(20,[(2,1,2)]),(20,[(3,1,2),(0,3,4)]),(5,[(0,0,2)]),(20,[(1,0,3),(3,4,5)]),(20,[(3,0,4),(1,1,5)]),(20,[(3,1,2),(2,3,5)]),(20,[(2,1,3),(1,1,4)]),(20,[(0,1,4),(1,1,4)]),(20,[(1,1,4),(0,2,5)]),(20,[(2,2,4),(1,1,5)]),(20,[(3,2,4),(1,0,5)]),(20,[(2,3,4),(1,1,5)]),(20,[(0,2,3),(1,1,3),(0,4,6)]),(20,[(1,0,4),(0,2,4)]),(20,[(1,0,1),(0,2,4)]),(20,[(1,0,3),(0,3,4)]),(20,[(3,1,2),(0,2,4)]),(20,[(1,3,4),(3,0,5)]),(9,[(1,2,4)]),(20,[(3,0,3),(0,4,5)]),(30,[]),(20,[(1,0,4),(0,3,4),(1,0,3),(0,2,7)]),(20,[(1,1,2),(0,3,5)]),(20,[(0,1,4),(1,0,5)]),(20,[(1,2,3),(0,4,5)]),(20,[(3,0,2),(1,0,4),(0,1,6)]),(20,[(1,0,4),(3,1,2)]),(31,[]),(5,[(2,0,1)]),(20,[(1,0,4),(3,1,5),(0,3,4)]),(20,[(3,0,2),(2,3,4)]),(20,[(3,0,4),(2,3,4)]),(20,[(2,1,2),(1,4,5)]),(20,[(3,1,2),(3,2,3)]),(20,[(3,1,2),(2,2,4)]),(20,[(3,1,2),(2,3,4)]),(20,[(0,1,3),(0,2,4)]),(20,[(1,1,4),(0,2,4)]),(20,[(2,1,4),(3,1,4)]),(20,[(3,2,3),(1,4,5)]),(20,[(0,3,4),(2,3,4)]),(32,[]),(9,[(2,0,4)]),(20,[(1,1,3),(0,4,5),(1,0,6)]),(20,[(1,0,2),(3,1,5)]),(20,[(3,0,3),(0,2,4)]),(20,[(1,0,4),(3,1,4)]),(20,[(1,0,4),(2,2,3)]),(20,[(1,0,4),(3,3,4)]),(20,[(1,0,4),(3,3,5)]),(20,[(3,0,4),(0,3,4)]),(20,[(0,1,3),(2,2,5)]),(20,[(2,1,3),(2,2,4)]),(20,[(0,1,4),(2,2,5)]),(20,[(1,1,4),(0,3,4)]),(20,[(2,1,4),(0,2,4)]),(20,[(0,2,4),(2,1,5)]),(20,[(0,3,4),(2,0,5)]),(20,[(0,2,3),(1,0,4),(3,1,6)]),(33,[]),(6,[(3,1,2)]),(20,[(1,0,2),(0,3,4)]),(20,[(3,0,2),(3,3,4)]),(20,[(3,0,3),(3,3,4)]),(20,[(0,1,3),(1,2,4)]),(20,[(3,1,3),(2,2,4)]),(20,[(1,0,4),(0,1,5),(0,3,4)]),(20,[(3,1,2),(0,2,3),(0,3,4)]),(4,[(3,0,2)]),(20,[(0,2,3),(1,0,4),(0,3,6)]),(20,[(3,0,2),(1,0,4),(0,3,4)]),(20,[(1,0,3),(0,2,5),(1,4,6)]),(20,[(1,0,4),(0,3,4),(1,0,6)]),(20,[(1,1,4),(0,2,3),(2,5,6)]),(20,[(2,2,3),(2,4,5),(1,0,6)]),(20,[(1,0,1),(2,2,4)]),(20,[(1,0,2),(2,3,4)]),(20,[(1,0,2),(3,3,4)]),(20,[(1,0,3),(2,2,4)]),(20,[(3,0,4),(3,1,2)]),(20,[(1,1,2),(3,4,5)]),(20,[(1,1,2),(2,3,4)]),(20,[(0,1,3),(3,2,4)]),(20,[(1,1,3),(2,2,4)]),(20,[(2,1,4),(3,2,4)]),(20,[(3,2,3),(0,3,4)]),(20,[(1,0,3),(1,0,4),(0,3,4)]),(20,[(3,1,2),(0,3,5)]),(20,[(3,0,2),(0,3,4),(1,0,6)]),(20,[(3,1,2),(0,3,4),(1,0,6)]),(20,[(0,3,4),(0,2,3),(1,0,6)]),(34,[]),(20,[(1,0,1),(2,4,5)]),(20,[(3,0,1),(0,2,4)]),(20,[(1,0,2),(1,3,4)]),(20,[(3,0,2),(0,4,5)]),(20,[(1,0,4),(1,1,3)]),(20,[(0,1,2),(2,4,5)]),(20,[(0,1,2),(0,2,4)]),(20,[(0,1,2),(2,2,4)]),(20,[(1,1,2),(3,0,5)]),(20,[(1,1,2),(0,3,4)]),(20,[(3,1,2),(0,4,5)]),(20,[(3,1,2),(3,4,5)]),(20,[(0,1,3),(2,2,4)]),(20,[(3,1,3),(3,4,5)]),(20,[(3,1,3),(0,2,4)]),(20,[(3,2,3),(2,3,4)]),(20,[(2,2,4),(2,1,5)]),(20,[(1,0,1),(1,0,4),(0,3,4)]),(20,[(0,2,4),(3,0,3),(1,1,6)]),(20,[(0,2,4),(3,0,3),(2,1,6)]),(20,[(1,0,4),(0,1,5),(0,2,5)]),(20,[(0,2,4),(1,0,4),(0,1,6)]),(20,[(1,0,4),(3,1,5),(0,2,5)]),(20,[(0,2,4),(1,0,4),(3,1,6)]),(20,[(0,3,4),(3,1,2),(1,4,6)]),(20,[(0,2,3),(1,1,3),(3,5,6)]),(20,[(2,2,4),(2,3,5),(1,0,6)]),(20,[(1,2,4),(0,3,5),(3,4,6)]),(20,[(3,0,4),(0,2,3)]),(20,[(3,1,4),(0,2,3)]),(20,[(1,0,4),(0,3,4),(1,1,6)]),(20,[(1,0,1),(2,3,4)]),(20,[(3,0,1),(2,2,4)]),(20,[(3,0,2),(1,3,4)]),(20,[(2,1,3),(1,2,4)]),(20,[(1,2,4),(3,3,4)]),(20,[(3,0,3),(1,1,5),(3,4,6)]),(20,[(1,0,4),(0,3,4),(2,1,6)]),(20,[(2,1,3),(1,2,4),(0,3,6)]),(20,[(1,2,4),(0,3,5),(2,1,6)]),(9,[(1,1,2)]),(25,[(0,1,2)]),(20,[(0,3,4),(1,0,5),(2,3,6)]),(20,[(1,0,1),(2,3,5)]),(20,[(1,0,3),(3,2,5)]),(20,[(3,0,3),(2,2,4)]),(20,[(1,0,4),(3,1,3)]),(20,[(3,0,4),(3,1,3)]),(20,[(2,1,2),(1,3,5)]),(20,[(2,1,2),(2,3,5)]),(20,[(1,1,3),(3,0,5)]),(20,[(2,1,3),(1,2,5)]),(20,[(1,1,4),(3,0,5)]),(20,[(0,2,3),(2,3,4)]),(20,[(2,2,4),(1,3,5)]),(20,[(2,2,4),(3,3,4)]),(20,[(1,0,3),(2,2,4),(2,3,6)]),(20,[(3,0,3),(1,1,5),(3,4,5)]),(20,[(3,0,3),(1,1,5),(0,4,6)]),(20,[(0,3,4),(3,0,3),(1,1,6)]),(20,[(3,0,3),(2,1,5),(3,4,5)]),(20,[(0,2,4),(1,0,5),(2,3,6)]),(20,[(3,0,3),(0,3,4),(2,1,6)]),(20,[(1,0,4),(3,1,2),(2,5,6)]),(20,[(1,0,4),(0,1,5),(0,3,5)]),(20,[(1,0,4),(3,1,5),(0,3,5)]),(20,[(1,0,4),(2,2,3),(2,4,6)]),(20,[(1,0,4),(2,2,3),(0,3,4)]),(20,[(1,0,4),(0,2,5),(2,3,6)]),(20,[(2,3,4),(1,1,2),(3,0,6)]),(20,[(0,1,3),(1,2,4),(0,3,6)]),(20,[(0,1,3),(3,2,4),(1,0,6)]),(20,[(1,1,4),(0,2,4),(2,5,6)]),(20,[(2,1,4),(3,2,4),(1,0,6)]),(27,[(2,2,4)]),(20,[(0,2,3),(2,4,5),(1,0,6)]),(20,[(1,0,1),(0,2,3),(1,0,6)]),(20,[(1,0,1),(0,3,4),(1,0,6)]),(20,[(0,3,4),(3,0,2),(0,3,6)]),(20,[(3,1,2),(0,3,4),(1,5,6)]),(20,[(3,3,4),(0,2,3),(1,0,6)]),(20,[(0,1,4),(1,2,4)]),(20,[(1,2,4),(0,3,4)]),(20,[(0,3,4),(3,0,3),(2,2,6)]),(20,[(3,0,3),(2,2,4),(2,3,6)]),(20,[(3,0,3),(0,3,4),(1,0,6)]),(20,[(3,0,3),(0,3,4),(1,1,6)]),(20,[(3,0,4),(3,1,2),(1,5,6)]),(20,[(0,2,3),(3,3,4),(1,5,6)]),(20,[(0,3,4),(1,0,3),(0,2,6),(1,4,7)]),(35,[]),(20,[(3,0,3),(0,2,5)]),(20,[(3,0,3),(0,2,3)]),(20,[(3,0,2),(0,3,5),(1,1,6)]),(20,[(1,0,1),(1,4,5)]),(20,[(3,0,1),(1,4,5)]),(20,[(3,0,1),(3,0,2)]),(8,[(1,1,2)]),(20,[(0,1,2),(1,4,5)]),(20,[(3,1,3),(0,4,5)]),(20,[(0,1,4),(2,2,4)]),(20,[(2,2,4),(0,3,4)]),(20,[(0,3,4),(1,3,4)]),(20,[(1,0,1),(1,0,4),(3,1,6)]),(20,[(1,0,4),(1,0,1),(2,2,6)]),(20,[(1,0,1),(1,0,4),(2,3,4)]),(20,[(1,0,1),(0,2,4),(1,0,6)]),(20,[(1,0,4),(3,2,3)]),(20,[(0,2,3),(3,0,5)]),(20,[(3,3,4),(3,0,2),(0,3,6)]),(20,[(3,0,2),(1,0,4),(3,1,6)]),(20,[(3,0,2),(1,0,4),(0,2,6)]),(20,[(3,0,2),(1,0,4),(2,3,4)]),(20,[(3,0,2),(0,3,4),(1,1,6)]),(20,[(3,0,2),(0,3,4),(2,1,6)]),(20,[(1,0,3),(1,0,4),(3,1,6)]),(20,[(1,0,4),(1,0,3),(0,5,6)]),(20,[(3,0,3),(1,1,5),(0,2,5)]),(20,[(3,0,3),(1,1,5),(0,4,5)]),(20,[(0,2,3),(3,0,3),(1,1,6)]),(20,[(3,0,3),(2,1,5),(0,2,5)]),(20,[(3,0,3),(2,1,5),(0,4,5)]),(20,[(1,0,4),(1,1,3),(0,4,6)]),(20,[(1,0,4),(1,1,3),(0,5,6)]),(20,[(0,0,1),(1,0,4),(0,1,6),(0,2,6)]),(20,[(1,0,4),(3,1,5),(3,0,6)]),(20,[(1,0,4),(0,2,3),(1,0,6)]),(20,[(0,2,3),(1,0,5),(1,4,6)]),(20,[(3,1,2),(1,4,5),(0,3,6)]),(20,[(1,2,4),(2,1,3),(2,2,6)]),(20,[(2,1,3),(2,2,5),(1,4,6)]),(20,[(2,1,3),(1,2,4),(3,5,6)]),(20,[(0,2,3),(1,1,4),(0,3,6)]),(20,[(0,2,3),(1,0,5),(3,4,6)]),(20,[(0,2,3),(3,4,5),(1,0,6)]),(20,[(0,2,3),(0,3,4),(1,0,6)]),(20,[(1,2,4),(0,3,5),(0,1,6)]),(20,[(1,0,4),(0,2,3),(3,0,6)]),(20,[(0,2,3),(3,0,5),(2,4,5)]),(20,[(0,2,3),(3,0,5),(0,3,4)]),(20,[(1,0,4),(0,2,3),(3,0,6),(0,3,4)]),(20,[(0,2,3),(3,0,5),(0,3,4),(2,4,5)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,6,7,9,13,14,15,17,19,21,22,23,24,25,28,29,30,31,33,35,36,37,38,39,41,44,45,46,47,48,49,50,51,52,53,54,55],[0,2,4,8,10,11,12,16,18,20,26,27,32,34,40,42,43,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,32,64,128,512,8192,16384,32768,131072,524288,2097152,4194304,8388608,16777216,33554432,268435456,536870912,1073741824,2147483648,8589934592,34359738368,68719476736,137438953472,274877906944,549755813888,2199023255552,17592186044416,35184372088832,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968]
def stop_QM : List Nat := [1,4,16,256,1024,2048,4096,65536,262144,1048576,67108864,134217728,4294967296,17179869184,1099511627776,4398046511104,8796093022208,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 420 420 33554431 39 25 33554432 (ofL [1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,3,2,4,6,10,9,5,7,13,11,8,19,12,15],[14,17,18,16,22,20,21,28,24,27,29,23,25,35,30,47],[38,26,71,32,34,65,69,37,79,40,39,43,57,41,36,44],[46,67,127,33,42,118,45,58,442,31]]
def stop_d_3 := dS 20 [0x78f808645ed00864ec39796478f87964]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 420 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 4 = stop_d_3.length := by decide +kernel
def stop_d_4 := dS 192 [0x3bb08c845bbd62d008652dd62d00865d5d38d310853cd1008655787c3dd95b8098281851f8086185c6d00861855953702d55787f8655937872853008602d578008638550d78008655ed0082451b3780865378d80865188db6185ec17961851f8796185ec39588653988796185ec3979245578f88865788879618578f87924557888d865ec317965687800865a810d108657ba810865]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 4) (nx := stop_x_3) (dH stop_P 420 13 [0x31a7f01a7fd1a6fd1a5f1a4f0ed0ed]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 32 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1251 [0x63787062863787028463780086537800864650d78008246378700866537815d06612d53780661b537876653787d866378027d2463780086a4637800861861b37808246378d8082463179d6284631887947d463188796c7d63188796a2d63188a9f946310796c7d6318879a946310796a2d651eed06186ec5188618651f8886186188db24186188796a4186188796185ec179241861f879241861b518861865188d861861880796186395886185ec39588246398879241863958806186578d8063a6578886185578f88824678887924186578880618657888d8246578f80246ec53188663188796a463188796186ec3179246310796a4631079618663d68120b46b868022818610214d28186681008618668506202d6687806228657806214d6687802284668578706668780082463179d04d67d463179d267d4610b52f23846a817280b46bcd31745a8172838465a810d1766a8179828467aa8310866a810d108246517651d186a817628186a8172841867b5a817665a817664d6a8170861867ba8108246a81008618631008661d61023834d46317034d4631013d2846e802d95cb7d6e8025cb7d4610292d28186e81008618651013d61861022838ac6317028ac6310086ac61b900861861cce008246dcd31064631008690d6c1d3172846cb1f80246cb10277d46317097d46310e3d64650d10e3d2466810297d460ccb10246,0x310085fd663cd10082463135d0086631711d28463111d086463100837d66170d0086531037d653101da9f946106fd2d94b6578c3d02d96106fd24b46578c3d0246517c3dd94b657870d94b674d3175c5b5d09372846b80937284609172838468c093728460953760e467a09310866b850238eb61022838eb6310086eb610e9defd24610efd2384610230e892f4652d172845310088fd663125d02846182d022818659537c81865107d06186517f861865931728186b837028186c917028186317d82846b85098618650986c81861098628186310081ad46b83008618630086c8186c91008618610086381862bd310086631008651e640d1b3108461b310861865a31d8084631d80864640d31d8084631d8086a4631d808618650d10086186c6d0082418676d100861867b310086631008664d610089861863937028463930086463900898246302ffd28186393027d2463930086a463930086186393d80824659530202d6578f8062659378022865953787665378766c65370602d657870638]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 32) (nx := stop_x_4) (dH stop_P 420 232 [0x1bffd522551e2ea522551e2ea51bef1bef1ad22037f037f55227a7aec0e11b9f1a1bcf1b8f2b2b1bdf7a11bdf33d51b7feaead1b6f251b3f1b2f1b5f21bbfdea1a4f5fa6b5ec01b9f1b8fec1b8f11d111b7fd1b6fd5b2b2b0e4f5b0e5d0eead1b5fea1a6fea55ddea1b3f111b2f51b3f1b2fdd0e3f811aef1b0f1abf1affdb1b1fdfaea0efa1b0f1affdbdb1adf1aaffafad1acfd1a9f1a8f111aef607bf66b6b07bf1adf116b6bd1acfdd1a8f1161abf92e0cdb1aaf11d1a9fdd61a8fd1a7f31a7f5d531a6f001a6f1d0e1a882e1a131a5f1a1a3f1a5fd111a2b2b1a7a32b1a1a4f11a4fea1a2ffadea13ff3036f036f3a51557a9a]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 613 [0x1f87fd20b460c159d0246159df8024613ee023846b80db238460db238c84610db23846b830db24630db2c846c910db24631cdeb3d28461b3d2283846311eea9f94619ed0a9f9461dd30a9f946311fda9f94619ed02f9461dd302f94610db287d46537bbc84657f838c846537f8c84632ed728454dd172845317f6df946317ded28463172fd2846317b3d2846310ee028463170fd284663d3170b46b837bb2846317bb2846c9107d0284617f8283846317f8284653d317028631702854d6b830982846c910982846b83bb0864631bb08646f7d3008c846b83008c8461f8086384631f808646c9100838461f8082384662d100865bbd62d0082462dd62d008246362d100866d5d31008fa6d5d3100866b830086fa630086c8fa6c910086fa61008638fa6d5d310084638d31086fa631a9d0847d4631a9d086fa68cd310086606d3106fa6310086f0e631008882f469ad3100866310f3d6fa678d1008646c8d100864631008641e6cbd100864618ed00864631008601e63dd30086463c6d008646310086d0e631008621e6310d10086653d310086631008654d62959537c862957038c8629593172862937028c8629170283862930086c862910086386]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 32) (nx := stop_x_4) (dH stop_P 448 44 [0x1c3f1a5227a7a221e7a31a87a31bdf31c3f1c3ffa22d1bcf1bcf1e2fa1e21c2f1c1fdd51c0f5bd221bbf51a5f]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 268 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1396 [0x2482f47e831702847e8510d10247c4e5310247e851041d247e831031d24753102fe247e85109864751bce098247e831008647e81008f1d24731008852f247e8100898247531013d64731013d08247e8502d94b6e8302d95c65302d9f92f6e85024b46e83025c46e81062281875106292d187e8102284187510292d4187e8517061877be8510247e810082418751013d24187e850270e465139dd8024739539d02465106238ac7310228ac63106228ac7531706ac724e53102477a53102ac73100824ac75302d9ac63129d0284651d1d02384731d1d022847317de02464951d1d0218751d1d06218751d1dd8241871b902280b471b90228384731b970284731b9031d24731b90086471b9008f1d2471b9008982471b9062281871b90228418751b97061877b51b902471b9008241875e91f8024777e5102384787e31024631022897d475e910277d4753102392f47531703ad47e931702847531055d64731055de3d247e93100864750de91008247dcd31024631008e3d2473100855d2475e902d94b65302d902d6e9302d95c6e93025c466851023ad4768e910228470c5e9102473102b82f46595310290d753170690d7310082490d7530202d46685106290d7c1d51023847c1d31022847c1d531764788e310246593cb10247310297d46cb10238463cb10ca2473cb170647310e3d2463170e3d2474968cb1024768cb106247,0x685780624768578990247685787024768578d824668578d802475f0d780246a2e53004d4651004d24d4631004d67d46310267d465a3d0982465a00d3104600d31064600d66d3024600d3a3d02465108fe23847a1d31728463102284ad6310b9d2846310d3d28463188798b247310251d34d47510251d3847a8102280b47bcd31024631022834d47a810228384731022851d475a817638475317651d47a83172846a8317628477a5a8317675a810d172475a83176fb75a8179864795d5a817247a8317086477aa831082475317051d47a8317028475a810d102475a81098647a8310086475106251d187a8106228187510251d4187a81022841875a8176a41875a81761865a817641877b5a8172475a8172464d7a81708241875a817061877b5a810247a81008241873102c82f46510623861d7310622861d7a0d5310261d753170661d7310082461d7310234d463106234d4720d102384620d10623847320d10ca247a0d320d10247320d1706477a320d10247aa51f80247aa31702847aa31008647aa50d1008247aa681022847e8102280b47310228092f47e8102283847510292d3847310292d28475310]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 268) (nx := stop_x_5) (dH stop_P 420 581 [0x1e4b063a001e3a001e203c3c0e0663e2822d1e2881e2822d1e2991e260e2660e263e21ad220e1a221e7a6e1a337a7a8ec1aec1caf0e1a1c9f7a0e1a5a2e1a1c8f1aec5a5a39931c8f1a91c3f15887a1c1f7ad7a1c6f7a7ad1a7a7a1a332e2b7a1c2f7ad1a7a331c5f1a1c7fd131c4f0e3f1bff3bc1bff0d81c5f9a1bef1a1fdad1a0fd1b9f1a1a1b9f11a61bcf21bbf164fda111c3f111a1c2f2b2b1a35a181c1f2b1a1130fff111c0f1bff92e19211d10e30e10e093fd093f1befeb11a1e103d1ad1bdfd1ddea19fffa131bcf1ad2ea7c22112b5a61bbf52d0a7a1b9f82b7a5aec1195ad00dda7a7a2529a9a7a7a31b2f2310e2b31b5f0e31b1f7a7a21b8f10331610ea1b4f21b0f9a1aef25101b3fd51e100036fca6b6b3a06b6b00557a7a1e037f7ad2e6b0e7a553e06b1e01e6b036f036f1e1036f66050e7a1e037f6b6b7ad5e2b31b5f0e19d533111b4f11b3f1d5d2e100036fca5e91b2f7a1b1f7a1e2b7a5ad006d1b0f52d20a9a2e02e6b1e230e20e14b3e2bea21aff520e2b3111affd221aaf2e1a1a9f011a8f7a1a1a8f1abf21a7f5521acf1adf1a7f1a6f9ad5d8a8a0e581a6f0e83e0ca2e3a3e13e03a1e03a0e01e3a1e51e037f3a3a037f7a1e3a7a2e52e037f1e7a51a5f1a5f1a4f220e11acf52d51e12e00e3a003a3a1101abf0d221a4f051a8f1a5f5a551a4fd0e100d00d1a7f15d55d0e8551b1b108dd0,0x6107cd60d7cd1caca4b4b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1377 [0x463ba8de024653ece024653fce02465d8e302465ba02384656d3ba02465f8e302465ba09824600d3ba024651d80223d1873950223d1865169dd824187310a9f93a4708e3188246531886a2d600d318824631887964631887924c7d731887924a2d7318879f1d2473188799824753188ca4653188a9465318806a2d7310796463107924c7d731079f1d2473188079647318879246b73107924a2d731079982479a188792469a1880792471b51063a18751eed02418751d802384751d8063a18751886a418651886185ec51882418751f888241871887924186518806a41875188061861b5188241875188d82418751f802418718807924187395023846395063a186395882418639588024187578023846578063a186578d8023a47578882418657888024187531886a46531886186ec53188247318879241875318806a4753188061873107924187310228d82f47b86850238476850238c84763d6831228476831f6d2284784d68102284768102280b4712e31022847310228292f47b86830228476830228c847c9681022847681022838470cb85302470c5302c8470cc95102470c31022847510214d3847310214d28478a68310284768317028475a68310084768310086479a681022847b8685062187685062c8187681062281875106214d1876810228418768517061877b68510247681008241874968578026685780626,0x5a31008418749310082187310086186310086418731008621872bd31008247310082451e71b31082418731d80824631d8082418750d10082418776d10082418731700861877b31008247310082464d74a100824187100898241875939530247393022846395370647395098246395709824739300824639370082473930622818753062ffd18712d395302473953706a47395370618739537d82477b395302473953e6d024739300824187595378062753780626c75306202d657806238637806228659537802473780228465d2d7802465378706653787064737800824637870082475306202d187378062281871b53780627537815d02475378d8062712d5378024716d578d802471a5378d82475378045d2475378706a4753787061871b5378724753787d82477b537802475378e6d02473780082418731008b62f24768e310246b869302846310628a82f475104c38463104c28460dd310246693106281875302c92f46ea30228465eaf0d02465ea30a946ea30082465ea02384656dea302465ead2d024600dea30246c2e5302463ba0228463ba0082465ba024b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 268) (nx := stop_x_5) (dH stop_P 465 823 [0xe1dd770e1d2e1d1cff3e10e5d1e5208f205f5117001d207f55dd2e5dea1cefea55d5ea0ccf10c05b7a0c2b202f204f113ad201f203f1e4fca1daaaa00611011fff202f201f7161fefd1fdf1d111fcf65d5dddd9a25222b2b2230e25a140f8d7e1361e25a5a1e22b2b5a316e255000e28c220e7a1e2ea1e1660e7a3a111e01e3a00220011224b0e9bca0e4b21f7f1e65560e31133663316ff63316ff1f8f1e681efa1f9f0efa1f8f0e52efa1eeffa1dbffafa5dd0e3f51f5fd80e360e360a0a1e38d81f5f1f4f0efa1f6ffafa5da51efa1d8ffafa58d858fafa1f4f1e9f5d58d1efa88fa0e1b81ebf1f3f1d11eaf1e4f3e10e30e7c1eff0e11f2f661f1f1e31e8f9191e3f12e3191910cff66db1e31e0cffdb1eef0cffdb1991d1e7f1edfd1e2f1ecf1bd1bfafadfafadfafadd1b1b1e6f1e1f3111ebf661eaf3e3111e5f1e0f339191332e0cff1e9fd0d1dff1def8d811aaaa991e8f91e5f07bf66b6b116b6b1e699d69d1e7cd11d09b1e161def5e1aaaa61e4f111e3f11e0f94e0c11d1dff1def2e60e1d616d9dbdbd11d6dddb1e317c7c1dcf111ddf691e14e316161e1093f093f633093f1dbf1661d1daf35ddd0abb51b1d9f1616161d8f5dd80a9a5301d7f5a5a100f2d2325a1d6f323300e21d5f7a7a1d4f1d6f13c11d3f301d2fd31d5f11d1f3c08d1d0f31cff1d4f011d1cef24e10e611cff0e1d0e0f6fd110ecad1e1,0x2224fbb5deb58ebeaea228f227f0e4f5b225f220febeb213f5208f1fef5dd22dd21ff21df1d4f1bcf1b4f1affea2223f218f207f255fa8d52252d259a5d2d9a1fdf0add8a0addd2212f1fcfd206f2ddea21cf21bf205f1bef21afd1bdf5252d259a520a9ad0a0afa217f7a219f7a7a0e6d218f0669907c217fbbd9abb9b9ad6b7a5216f116b1d66214f796213f166212f0069bdbbdd9ad520ef211f20ff17ca11720dfca13a1e13a120cfd0e3a1e103a01d3f13a3a513a3a60e166cad120bf3e3adb13a3a115b1e53a520afd4e3a2b53a3a1d2f2b551601e55b3a5209f551d0f2b557]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1374 [0x8c0953764709317086477a09310824709317028470931008647b4e505d024657805d02463102982f46b853062eb7510238eb65106238eb73106228eb7a0d53102eb7531706eb73100824eb75105fe2384751021d862f4631021d952f4651021d384631021d2846510e9d246510e9d23847e7d31022865102592f46310d9d2846317dc2846b1d102284642e510246510230e4652d1022846552d1764652d1708246d5e51023847358022844d47310228e92f47358170284735810086475102692f463102f82f462a3100866310088fd2473fae102469a51f80247310228e82f479a317028479a310086479a50d100824731008efe2479a10089824753125d06473125d0082473104fd4c46510984c46310084c465117d0238473117d0228473104fd246595302c8187c95951021875182d06218751f806218759310228187b830228186c9102281861b531bed24740d53115d04753115d0618731d802284740d12d53104712d5310618749531045d27531045d627531701ad475953176187531766c187b85370618753706c8187c95170618751706381873170628187317028418740d1b5317471b531761875a5317d8475317d864740d5317d8475317d86a475317d86187497b5310277b53106277b531706753170664d731027d24631027d241874a51706187510986186517098618740d310084187310086a46310086a4187,0x2930228c862910228386295953176729531766c72953706c872951706387293170628729317028472953703b672931008662931008647310085fd24729317008672930083b247531735d0673135d008247310080ad465111d0238473111d022847531711d6473111d08246310cfe24631702845b7510062f246310dfe246310082ad4631008645b783e3100824748d310082478c3008245b75310bfd66330d10086615e3102463100837d24748e310246e5d10082465170d0a9465170d7066170d0082463160d0a9463160d706631037d2467c310a9f94753101da94651c3d02d94b773d502d94b657802d94b674d31025c63102d95cb7d751c3d024b4773d5024b46578024b4631025cb7d471931025c674d5317d965170d94b63170d95c631705c4653170b92f47d4d3170ab47317008d9673e317008477bd31700847295370d962937008ab47516ce023847b8095023847b5d093022847310228192f47b809302284709102283847510275d3847310275d2847b809537647095176384709317284609317628475317675d477a095317670953176fb7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 268) (nx := stop_x_5) (dH stop_P 558 716 [0x2eaea53e23c0b5e35522250f253311333e122d0e2eaea524ff1e115fd24af24df1ad1e90007bfca6b6b106b6b1e00ecad1249f02e3a111a1a33248f30e037f551e3036f7a51b7f24bf1ad1e97c63e16d00e1036f7a7a51b6f1a1a1e037f553e21e30033248f1a1a2200111e0550e0d30110d3002e1a221e1ad4e22e37a2331e037f3e1a1e2333e037f4e2da2251e29a9a250e21e9a53e3003355220110e023241f247f246f245f3240f933246f99245f89ad7a244f7a1a1a331e7ad7a7ad7a9242fdd9a242f9adad2223ff993c66063a1100e3a22241f0d07bf07bf240f7ad023ff52d5113352113350e21ad1ad5e1a1e27a7a2223bf7a7a3e211a1ad2223bf225a5a1e2001e1020e10e211a1a22d1a1a22110e21b220e829a9a1e1b7a2e2fa4e223af52eb2d2522837a7a2239feb22df9a2e1b200d1b1b221b1b2288221e11e21b1b22882231e20a211f237f311010238f235f1210f1a234f20ff35a3233f0e1a2b2b1e31d6f2b216f0e2b3232f7a2b0e1a5a5a3d5a204f3231f203f301622df20ef237f234f120df13c1230f233f22cf120cfd9922ff22bf010232f22af1d1d620bf229fd5b20afdd1c2f22ef2231f219f209f1c1f226f202f6225f11224f010d223f1222f01221f1201f16220f1c0f21cf11bff21bf215f200f1611aa0e61336366dd13ffd313ff21af226f222fbb52eb220fff0fff225eb2221f214f1fff,0x325bf0e325af1e325ef25cf0d0e025df525bf259f6d25af258fd5bdd254f20e4f5b0e5deadbb55257f3eea2bb253f2d55d9a9a55255f20a255fd50e255229254f00d253f5d550e2bb50e20e52523e31e11e2250f2522553e2250f252f550e2ea522251feaea22d0e51e255230066225e31e1331e1335522251f2522d0e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1388 [0x946310086f947b83008646b83100864730086c846310086c847c91008646c9310086471008638463100863847b8300824630082c846c9100824610082384631008238471bd310086669e100824662d1008246362d100824785d5a310084785d3100864731008272f463f9e100824713e310084fa73100847d4fa75a310084fa749310082fa7310086fa63100864fa73100862fa738d310824fa731a9d0824fa78cd3100824731008962f2473100880d24706d3100864706d31024fa73100824f0e718d3100864731008246a2f731008f3d6479ad3100824785d310f3d247310f3d24fa778d1008246c8d1008246309d1008647310082441e7cbd100824618ed0082465a50d310084750d31008647310082401e73dd30082463c6d00824608d310086473100824d0e75a31008f1d4731008f1d647d1e31008247311fd08f1d24776d31008647310082421e7317008ffe4737008c8463170086fa77a3100866310d100824731008ca463d8d1008247310086fb64bd30082463008f9d2463bd1008246100841d2463100841d24778d17008247c8d170082478c310086473100824e0e7310083b64753d31008247dbd100824617ed00824666d30082463a3d0082464a31008647310082454d75a310089847310089864795d310082473188089824731008a52f247313de024629595302c87295102386c72950238c8629593102287,0x3102f924d475a310f94688d310228471a51f82384751fed0238471a531f8247531fed02473102285ad63d2d10228478a310280b4751f80287d47b8530a946b8537bb6475317bb64759537c846595317c847b85370c847c95107d064753107d0647517f863847510a9384657038c846517038c8475317f8647537038c847c95170384763d3172846317f6d2846317028f947b5d3170284731702844d4784d317028473170280b47593172846310a92846b83702846b83170284737028c846317028c847c91702846c9317028471702838463170283847517f82384704e51023847310228f9475310d17067d4d316de024725e51041d24731031dd62f24763e31031d24731031da62f24734e5310268c317028475317060e4731703b284753d531706753d7a531027d4d3103b24753103b6fb751041d3b24731031d3b247c5e5302464a317028474a510d102474a51041d2474a31031d24753170654d77a5310254d7b853098647530986c847c9510986473109862847310982284731709828477a5310986795d7a53102731031d98247acd510246acd51098247f7d310646f7d310086473106f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 268) (nx := stop_x_5) (dH stop_P 607 769 [0xbf7a0e1a220e7a23232f7a7a2d232f7a7a288f37a22d1a1a223325af3245f22d1c8fdbdb280f2823211c7f6261f6aa0a2244f32110243f28bf30e7a00d260f17a328af230e01d25ff1230f289f322ff0010288f63d22efd23231c6f3631220e4f1e20e4f0e20e4f2131f20e4f131ffa285fbcbc25b22131f22fa225b1e25b0e2bc25b131f22fafa0e2279f0e2fa222cf22522284fd252284f52d2259f0e2284f22278f2d2e2fa222bf2252259f2d0e2277f0e2faea1e222af2281f222af281f2eb2229f22281f22276f0e2d2fa258f1e2eb2d2229fd224e50e29a21a1e2fa221b1b8821efa22d2fa220afa0e2fa2e2bcbc0e250e227ff27cf0e21b1b22d0e2faddd9a5275fbc8228a8a228a8a1a52bc5bc2273f22580ebc8add220e4f5b274f272fbcbc55dd270f26cf271f227fddd220efa8a1a2d55dd2d20a0a270f226ffd52d25522dda25226df226cf2da26bf26afd25d2bbd9abb9a9aead1b1b882269f268f267f52d5d0e59a5d2e5bb21ff2266f265f264f52d5d1e5bbd8a8a9a21ef8a8a9a9a2263fda252d252227f2da28221df2262f52d20a50e9a206ef06ef229a21a0e29a9a1a2e2fa22242f1e21c5f0e2bc522261fd59a9a51c4f228a8a20a0e2bc22bcbc51e221bf1e22e51e20a0e20a0e20a20a0a27c859a522da52260f2d250e255225522550e20a225ff52d25221bfda21af2552252225ef06125df3125cf,0x22fa5b1e2fa2287e1ad3c3c220e0b290f287f29cf0b29cf28ff286f25ef0e23237f1a1a223e055325ef001284f0d001028ef236f1236f235f6329bf28df1a283f0e60e225df3922d331a1a22325df926129af235f28cf5282f0d9900281f0e21a291f0e1a2e2d7a2d7a3e1a297f330e7a1a232d82247fd2522d7a7a3ebd22d2dd1caf1a1a1e225cf33234f25331e7a223e1a220e3233f2b2b2289fd2246fd225bf37a0e1a221e7a37a25]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 938 [0x82384751f82386c470cb85023847b85f8023847b85023811e6b8c4d5023847b8502380b47b8e0d503846b850292d3847b85bb023847b873d5023847b850238a7d4751bb0238470c50238c8475f80238c847c4d50238c847502380bc847310db246310db2384751f8023847310db6247531f826c47b853f80247b853023811e7b8c4d530247b853020b47b8e0d5303847b8583d02384753f802c847c4d5302c84753020bc847583d0238c847c951f802475182d02384731ede0284636be02284632ed0228464dd10228468dd102284638dd102284731047d2846a6e31022847310362f2284731ded022847312fd022847a4e10228461ade022846b8e302284631de022846310772f284631b3d2284631b3d02284731eee22846310fd02284763d31020b4731020bb0e476cd31022847b83bb022847b83022844d4731bb02284731b3d622847b8302280b47302280bc847c9104c2846c9182d022847c9102280b473182d0228470c1022838471f80228384773d1022838471022838a7d47102283844d4731f802284784d1022838475e8ef0d0246531bbca247531f8ca247519de0a946314de0a9465c8e30a9460dd310a946313ca9f946dad310a9f9473cdd10a9f947c5d310a9f9475cd310a9f947310a9f950e47310a9f924d47313c2f946dad3102f9473cdd102f9475cd3102f9473102f950e47313ca92f947c5d3102f947,0x30be10246b85953bb24753bb02c847c9595182d24750ce0238465ddd023846510d72f3846c4d51f8024751f8020b47cc51f82384751f87fd23847b7e5102384793e1f802384710db238461f80db23847510db2384757be1023847bad51f80247512ee023847514ee0238470c519d10247519d1f8024705e51023847159d02384662e1f802384710db6238475951f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 268) (nx := stop_x_5) (dH stop_P 670 233 [0xaaaa129cf0306622aff1a6d1a2a9f2a9f1a2aef22adfdd111ad2a6f5aec2abf2aaf6631211ad0e1a331edb1a1a0e3241f119129bf1ad1a2a9f5a5a2a8f2a7f2a6fd61335d0e329af35d330e8d7e2299f227a7a22298f220e5a2e21a1a33296f295f1e1a0e5a51a1a551a1a551a1a7a2e1a227ad7a294f30e25a5a22292f5a291f1d7f7a5a5a290f5328ff382b7a5a2a4f1e25a5a0e32238f2238f328df1aec6b31b2f232b3db328cf85a33102f23d8e2fafa2e83b115fd88d24ff88d9a82d821f7ffafa83b0e83b2fafa88d8d9a822fa882fa2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4)))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 841 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1506 [0x1098247e85170982408e831008247e83170082408531013d2475317013d2408e85302d96e85302d947e85106a24180849e85102187e851062187e85106241808e851d80241808e851990241808e85170241808e8395024187e8b0d5024187e8502ab41875139d02418774e53102475310572f247531062ac75315ee02475317024ac085302ab4ac753129d064749531d1d02408531d1d062408531ace024751d1d024187531b989d0240859531b90240851b902384751b90623840831b902284731b906228408531b90ca2408a0d531b90240851b9080d24751b999080d2408531b97064087a531b902408531b9e1d0240851b909824751b97098240831b900824731b9700824084951b90218751b906218751b90624180851b9d8024180851b999024180851b9702418088bd51024187395b9024187595e931024085e91023847531023ad47e9310228475e9310ca24085a8e3102475310c52f2475e931706408531055d2475317055d2408e931008247e931700824085e9302d965e9302d94749685e9102408685e9106240819ecd531027598e3102475310872f24753106290d75318ee0247531990290d7531702490d085302ab490d7685102490d7a8d5310647a8d531704749c1d53102408c1d531062408c1d53199247c1d531724757e5310247493cb102473cb106247193cb102473cb19902473cb17024768cb10246,0x5317f52f2475310372f2475310624ad75310b9d6475310e52f2475310662f247f2e53102475108b238473108b228475310172f2475a5310d3d475310d3d6478ad2a531027542d318b24753109fd2187531d88b247695310d3d475310d3d3a47531888b2475a810238475a81062384085310251d4753106251d408a831022847a831062284085a8310ca24085a886d10247a0d5a831024085a81080d2475a83176477a5a831724085a831724fb085a81798247a8317082475a8317064087a5a831024085a81098247a8310082475a8106a241808495a81021875a810621875a81062418085a81d802418085a819902418081a5a81241875a817241875a8170241808395a802418747e5102418719ccd5310275310972f24753106261d7531990261d7531702461d0898d531064798d531704749320d10247320d10624719320d10247320d1990247320d17024759aa53102408aa51023847aa31022847aa5310ca2408aa531706408aa31008247aa3170082408aa6851062408e853189d0240859e853102408e851023847e85106238408e831022847e831062284085310292d4753106292d408e85310ca240884e5310247a0de853102408e851080d247e85199080d240853103fd2475319903fd2408e85317064087ae853102408e8531e1d02408e85]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 841) (nx := stop_x_6) (dH stop_P 420 2894 [0xe017df60412e031b5f238a1acf1b7f000a201b7fd90e190e13661d2e11b0f221e1917b17b1aaf5a5a6e100a03a11c6f92e10e93e1033a101b9f2e10e52a1abf3a2e51c5f3a557a551b8f5a0e55a0e3a3d1a551abfd5523321aff22555a5a5100d372320d0030f1a9f9e25e02e8222a0e0221120e01e3aae00e82a010131b4f3d1aef221c4fd1c2f5c1a8f1d377305ee00e82a1a7fd82a02e181a6f81bef5d559a1e59ad0e80e58281b3f1e52d8a881a7fd0e822550e82a9a59a1b2da8a1a6f0a228d21e1ae0dce0d8e02e5d551e11e001ee16e01e3a2e00e3a1e01b2f3a004e5d3a50e161a5f101101b1f0d2ad1a4fd2e81e33e09e31e02e8222abe24e1023e1032122122a22ad252171e17711b4fd3a75e1994e103a01b1f12e513a3a71e022112771e04e82a07000e0c3a01e3a6e08812d3a77273a101012ad1e0d3a0e03a4e17e00e6d2e00e4001e402a2a5e01e21e121e1020555e201e21e121222e10e03e8223312e01e1002210a030021aef00a100d2ad1200a01e0c0a002e80070e070011d3a0a000e10e00e810a0a1002e11e02e822000e23002e14e00e2a22d8220e13a1e5111a5f14e0c00aa4e52a0e103a3a2e13a11a8f0d03a2e10e96e52ad3a52a4e10d3a101a4f0e10e03a883e0d11aa3a3a1e00e82a1e03a3a000e0c113a03a1e02e82a5e01d01003aaaaa3a00115e04e82add82a08e1d1d03ee05e2a0cee0,0xa110e8d1e1ae0d9e036f5dbe036f2e0d0aee17e06b1e0d6b1e036f0e6bd6b0e036f0e01e0f6b01e6b2e0aa1e100e3aaaa93e14caa19aa0e11dbf114c4c1e13eaa0e1aaaa11eef94e192e5ad193a11330e1d1daf115a5a1aa0e19102ad330d4b1e9f1d9f3a003a030ddaa10102ad10d1e99baa1e10119b9b1e8f0eaa0e900ac4e9009baa4e19b9b3a6e0dca1e6b2e1000e9ccaca2e00eaa3aaad00331aaaa3adaa1e3a4caca60e41e2a0e02e3883e04e31e03e822abe23e123e10326e5a2171e17711e4f0074e1994e10d4e5add5a070e00a3e022112771e0ae82a12d00ad772d70010062ad2e0ccf0e0d0ccf4e11e03e9c7e201e211e23e1022e5a22d25a211dbf30021200a03101daf0d2ad4e23005e18e02022122a22ad28200dd0d03a3311e00e42e01e2a40010110010031199113199113e922192e1163f61991e10e319119163f1d7f7a1d6f32b7a1a1a2b7a1a2e7a222b0e7a1d0f7ad0e55a55a2a2b332b7a2b2b7a1d1f7ad01011001000e30e0330e00e60e0180f68800e301e101cff6d1d4f100106010110062ad1e60e101100e13e0110e0162f60e101162f1d2fead0a0f0a0f2ea9a225528aea9a8a4e9a1cdf9ad0e58582a20a2ea9a29ad6630e11e9192e117ff691e13e60e16611cff35e11e9191e19112e127fd916113310102ad4b04b4b0301dd60e102ad1e9044017ef63300330e0111e02a2e900e4001e40,0xad06df1e900990eaa0e909b9baaac9b9b00111e04e2aa4003e3002a20033881e31e0de27e1032122122a22ad25a2171e177121af0a0a1e1994e10d3e5ad1e0d0a77001e812d0a3230e0a062ad1e22e121e1020e5a5e201e2112122115e020e8223317e020e1aaaa114caa2e1aa0a000a1e10e4c2a2e1aa1e1aaaa1212f00a00a2e10e9114e5a2add5a2a4e10dd1000e0a8800d110e0a1e00e82a0e00e0a1e0d110e0a1e02e82a0e011d0100daaaa0a00115e04e82a03ff0a82a3e06110066d90e13190e3119112e92210e9191520ff20cf7a55a2e3a1a1a57a52e7a2250e7a5060101001d20ef110e925d55d0e9a5858259a1e528a59a54e9a52aea9a9a0a2259a2102ad601102322000a21e911990e15a5a193663a3a2e11def22111e5a2e195a209f31e7f2331208f17a205f7a2b2b0e7a5a1f0f5ad55a5a5335a5a1e6f5b5a1a1a5ad5a1dff25a0e35a21ddf227a7a5a552a2b2b7a1f2f5ad31e5f2335a207f35e100a00a91e1992e11eff1103208f0e1ce5a1122e191f1f31d5ad102320d2e2885e25e03e822a23100231e04bca0e00e801e33a1e0880031e0221124e04b4b2e06e82a0e0101eef1fffd1fdf31e4f1121f9f31e2f010d03d1100d2ad30d11daaaa1101e10e088106610d4e01081faf120ead1b1b9a1eea9a81ecf8d50e8281e1f225528a8d3e9a0e82a9aea9a8d20a281f8f21d37732e04e17e01ebf8e82,0xe2020e03310e2020caca0e20e6111a1a22d1e1a0e028822003e200220e00e300e632e08870ecaaaaa2e80330020e022001e100e12e022122332e02e13e82e6033e11e0666e8d1e01e1366222e161e10e5a17b5a5a216f5a5a11023bf19321df2331241f5a5a23df7b215f5e10600a0e1230f4e1229f1103241f102211e5a2a218fd1e5a1121023af1922bf31d5217f5a23cf7a7a239f7a22ff5a228f5ad5a227a7a5a35b5b3d1a5a5a218fd5a5a233208ef1e7a5222a238f2b7a22af5ad321cf1a217f2335ad30a0372330ca1a1a214f3e0220028820e0a321bf06af213f00231e00a1e01e322e088033f880011237f235f001e1990e1226f225f11d11234f4e1d110e30e13e093fdd093f093f232f093f093f5c1511d3231f031f100d10d0a0223f3cc1dd223f005e122e11e8a0a0a11ead8a8ad0a1e89a9a1b222f8a8a0e0aeaea1b0a550a182f8a1e0adada0a0eea220e0221f122df321af3d23d22cf1a212f231a211f10d03611daaaa3e100660e22e08800ead80a80a80a821ff8a8a2e9a828219f22552cb8a8803ff8a4e9a822aa11227f10e303efaaaa0e91e120e160e14caa073f4c4c2e11eaa0e1aaaa11226f1221f92e19211330e1dca0e12e5ad1c5a5a11aa11225f110330d2ad1c04b263038f004b1e1a1e100e1020e10088181f880e10e00e1d11dd1dd0091e10023e10e30e12e1bd06df1b1b11d00daa10e32,0x22118e02218ae203035e10326e5a8e2001e1024e102e272122d25a5e2110e0331e1021e1022e5a22d25a21300300ee1020e10e1a222a2e2001ee12662caca663e1a5e2300310010622000e1a22a3e622332231e21e620e92219e1a23223244f20e1a220e7a225208ef0e25a7e203030121020227662020265e1a0e23e12ca0e21001e11a1a5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1450 [0x824753188246b753188024a2d085318809824083107924631880792479a51882469a518802475104c3a4651023841875106a3a418751063a1861b51023a4180851d8023a418085188241865188024187395023a4187578023a4187fbd510241875310240e18753106a3a47531063a187531d8023a4086bd53124187531882418753188024180859c10238479c31022847599e3102475310462f24759c10982479c31008247529e31024753106231e75319ee02472cd53172476857dd1024716e531024746e5310247b868530624086853062c8408c96851062408685102384768510623840868310228476831062284080c53102470c53106240853106214d408685310ca2408a0d68531024088a6853106408685310257d4085a6853170408685317064087a685310240868310082479a68510624084968510218768510621876851062418081b6851241876851d8241876851d80241808685199024180868517024180839685024187685780246685780241875f0d10241875310a72f247531ce024668531d824768586d10247531004d46531004d24768542d312476851080d2476853188247685e8d102475a2c5310472c53106472c566d3024753a3d02462c53a3d02472c5109824700d3102462c00d31024768510982476800d310247514ed024187a1d51023847a1d3102284753102082f47a1d5317647a1d31708247,0xf4d31008247f6e5102461cd5102418726e5310247b869530647695306c847c96951064769510638476931062847531064c476931022847695f0d102470cd5310247695310ca4766e5310247695310a9474cd531024753e53102476931008247692a531067695310618769531d80240836e5310247531aee024753ddd02466953106a475317ee0247559e310247530de024656d3102466956dd3104769510238476956d31024755dd310647695d2d1024769510982476900d310247495ea302475ea30624722d5ea30247195ea302475ea30246b75ea39902471a5ea302475ea370247695ea3064733d5ea3024726d5ea302470bd5ea302472c5ea302474953ba024753ba062471953ba024753ba99024753ba7024791e53ba024753dceba02472a53ba024753ba0241876953ba064733d53ba024726d53ba02472c53ba024782e531024781d51d8024180881d3950241875102782f4187ead5310223d7195310223d7ead5310247510223d1865169d02418732e531024753102492f475310ca3a4753102792f475310a93a4753188646b1e531882475318824a2d72c531882475318898247318879246531880647195318]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 841) (nx := stop_x_6) (dH stop_P 583 3287 [0x828580a0e80a8522102ad660caca2e61259f61186f6333e94c1eca4e611660eca25cfca1258fca1dd2e100fd0e33eca0d01e95a5a661257f402ad33660e0caca4e62e0caca0066254f64b185f66e0253f0030256f1e3dd6255f2ad00110e0caca0066184f605e691e06440e01d61dd060d010d6e40016e0d3f000f6f2e411e601064e4010606003eca6060d6d000d3f660f6f44252f7e6111e403cf604e36e0d600e30e0111e01e82a0be201016620622ca2caca21e713ee01e71e99e066066000e8070e06073e803e20080e24e03e2ae0d00ee0d00ee8d829e04e21ce012ce022e8222a22ad282660e0220e80e00e20e034e06600880e0332e032e02e60660e00a0a00e6030e08e11e03e81e20e01e12015e00e13e210e224cf183f1e21e10e2662211265e202011e60e224bf164f0e2111e2000e120e0552224af8a3e213ee0266221129e022001e2002e124df02173f8a22249f8a3e6221e01e20d00e2d0e2d7e26622caca20a220a0e622862e8686826622caca20a220aea9a9a8a86681e65e2dea22d9a0e62882e60066008661e020e0221e01e621e6880e68226820e86860e86861e9003a03311e00e400442e0882a2a404e21d3e21e11e5a0e2247f0e25a2230e2246f3e1a2245f22331e21e7a5a5a25e103035e10321223e5a2211e2001e1020e122111a1a22d1a1a4e22e151e21b220e829a9a1b1b228a220eea0a2,0x19912d28df0d1dd28cf128bf283f12e31d2e31d0e3d66d5e3287f919282f10e312e9191be082f1bd082f1b1991033d33d33d66d5e32d331e1286f281f9191003e082f8d81e9d6e60e9d691e099d9d189f69b9b11001e1d6e60e1d60e16d11d1d90e103cf03cf3e10101e10101011000e15e91e13110311660e15a66130e1aaaa11280f127cf33110e35a5a1170e10e31127ff127bf91e10e30e131103166161e11e5a0e3166100a2110a35e1002e100e32e1002e84e04e1d60e1d31d660a993e10e36e16161e13e1bd16611dd0600a2770a0106161688d4e33e21e11e5a1e23e31a1a2d3e21e7a233005e25e02e8222a5e35e0334e821e101eca2e0221b1b0e283e28a3b3b5e9a8829e31e02e8222a7e211335e100e2721be21e04e80e23e00e212202e11e02e811001100e140e16335e1000e51130036e11e9111e8a2a1e2110e208e11e8a2261f1278f188f270f12326cf3c301260f0277f187f26ff32026bf03102a26ef12026af03ca1e606611112f1e6300e61e21120e19910e112fcaca0dd112f26df33236268f3dd266f265f262f25dfdd25a25a20cf1b8f35b5b1a1add1a23325a5a57a7a5222add25ffdd323269f267f3662661b7f8a610022000a0a6100121e8a2addcad68ad1201263c025ef10d8d32060330020cad00221ca060a306066264f0e11e025cf6d263f00112061001dd80a825af8a8a2e9a820a8225,0x4e31e05e807e30aa0d5e3d1e410102e11e00e2a82e3112e8100100e30d10023311e040e02e82e367e31000e620262800ee301012e603626623311aaaa332a4f30a3322000e14ef4e33e06e32e0337e81e3114e02a3f32e00e35e8d3e32abf4e316e3191910e31293f327ff4e316162e11e09cf3e31e09cf52a9f09cf5199116611e361e360a0a662a4f364e31001e605866d8a0e60e31012a3f60e3d1e3663301010e60332e101f2a7f1e61660e10a0a11e630e02e19901e65866d8a4e637e166110e62e12e1b2a5f0eda5dfafa8ad8ada558afa0ad0ada550a0e5fa5bb2e58a5bb50a5bb5fa29af1b290f27df1bda551b8a1bd8a0a1bd1eea5ae32a2f330e10e391913328ef327bf3361616609cf09cf333e09cf2a1f29ef09cf1e361e360a0a00d369e31001e61e8a80310100d04e35e0332e829df10d010163373101f29cf11006128829bf0eda5dfafa8ad8a8558a80a80a8580a0e503ff03ff0a9a59a2e58a59a50a885fa827af8da5588a8d5e9a8dadfa0ad0ada551e8a0afa0ad0a8550a881e0a5bb0a0a59a5299f28af0a1b243f0a0a8d87e3de17e1b8d1b81e1302ee109e31e13e04e8d8300ee1002e307ee11e01e34e12e87e15e311262296f628bf289f6919285f610018af665a8812e31e10e3aaaa33294f328ff661e312e3298f66295f0e311293f328ef2e3288f919284f16e319191110f665a5e32e110f5a,0xe12214e2000ee13e8a21e3627e310010620a0a2281e313ee05e39e0de32e7a223a5e36225a65a65a4e32e1a3a7a7a3a5a665a2e31e131e103e310e20e30e12e315e22c1f0e12b5f1e12121e39e22c0f3a222b4f7a22335a27a20e10e2112213e20e1169f169f2210e20e10e021e10e02bff111e01e2122002211211e04e2102b2f01e289e22befea222b1f9a0e6282ea2e2111e55e20e104e5ce24e102c1f27e1d27e5d252200e3a1e2110e010e0d02e3a1e0d6f3e264e20e621162126252210100d4e22e00b0010d6f005ae2063e3a12e129f212e01e50e20100e10e02bff0e04e58e2004e10de5d2522e102111e265e211e20e12219e2122b6f120e152f6e2d122b7f125522d18ff22000e2010e0d002b3f11e0d6f0e21e11e2000e120e05522d18ef3e21e1265e24e10526bce21e10d29e102b5f210151f151f2129c25d2151f3e265e25e026269e25e02e128f8e20011de02b2f202215529c25d218df2112e0210e013af63e11e0221e00e13af63e25e12e025e0d200150f150f29c25d2150f2110024e16e020e9c25e16e0d600e22e11e09c66561e1221e100e265e201e20e12219e2d12120e14ff6e2d12d129c522d18cf1e21e01e20011d02d029c522d18bf2200331e83e02e35e05e84b2b0f2aef24e9009baa10aa02affaa1e9009b9b6e037e2aa400820e02e31e8003e31e05e800331e8003e31e05e80e02e3883e,0x221b1b0e283e28a2d5e9a8829e30102e11e02e3112e810015e3aa00610010e2a8e63311e00e833001e300111e03e822d83e21e131154f154f332ccf3154f33113311e212211331e130e122399303016cf16cf2e30e13301e232290e10e35a5a1e3113304e20e130e1662e11e362e313e32caf3e216bf16bf3078f335a2232b3d32b0e32c7f35a4e2d332c9f3e23ae2035e1038e10d31337213838d35a1e30e23233221e35a27a4e22c5f5222bcf7a221e300101e33e02c4f027e011e825e32e011022e0330e81e200e261e203e23316af16af3e230031120e00e61e1a211004e238e02c3f022e0330e80e201e212e011023e028822d8de21120e021330e153f1e2da283e20e82ea2e22c2f5222bbf9a255233101e35e135a5a3301e20e1221332e92e193111e60e10e5ad611711071e161130e616613134b033111e3ae102628de20101623030a0a20a2281e213ee00e7221128e01e105e201e20]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1489 [0x3818731062281875953102418085302c84187310228418740d1b531024081b531062180853115d02418085a531d802408531d806240812d531024712d531d802408531d8021a2f408531d8080d240840d531d802408531d806a2408531d8062180812d531024180816d51d80241808531bee0247491a5310218081a53106218081a531d82471a531d8241808531045d247531045d2418085d2d10241878a53106a478a5310618753102382f475310257d187531020a2f475310290e1877cd5102418740d5317041808531706a47531706a418085a531704180849531702180853170618753170641808531706218081b53172418085317d82475317d82418087b53102477b53102418087b531702408531702464d08531e6d0247531e6d02418084a5170241808510982418751709824180831008241873170082418083953062473953990247395370247395306a24739530621873953d802473953702418089bd3950241874953780265378062653780624722d5378024753789902471a53780247537870247537806a24753780621871b537802475378d802471a5378024180853787024180859dd10241875310270e4753102d91875313ed02475313ed0241808531b6d021875310cfd2475310cfd241808b1d51024187092a510241808542d10241875149d0241872a531d802408392a53024753e9e102475310162f247,0x95317064087a095310240809531024fb08093100824719531b6d0275105d024653105d0247095105d02475310672f247531062eb75319902eb75317024eb08c6e53102475310ed7047fcd310246b2d51023847b2d3102284753102182f475310472f247c1e531021d4753103fe21d4749531021d47531021d64703e5310247510dc23847310dc22847e7d53106275310072f247530ae102475310f62f2475310d9d6475317dc64731708dc24749b1d510247b1d510624781eb1d51024756eb1d51024749552d10247552d106247552d1724655810238473581022847535810ca24085358170640835810082475310b72f2472a5310a94737e53102472a53170672a3100824753107fe2472a53102eb767e5310247b1d2a510247579e3102471a542d31247542d31724727e5310247519e3102479a59531024089a510238479a310228479a5317064089a510982479a51709824089a310082479a317008240853125d0247531725d024089a542d102475319904c47531aed04c475304c80e46531704c47530280e4653117d062408531aed0247531bed0241808e2e53102475106a2384753101ad247531ced02418085953106218085310626c1808b85306218753062c8187c95106218751062]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 841) (nx := stop_x_6) (dH stop_P 719 3146 [0x289fca900e157fcaca9b9910401770e17792eff70e9288f1e91eca92e0d7fdca9110e91d997002eef1e0d112ecf773e02e12cf9b2e099dd0dd77d9069bd11e9193f63e40e9009b0e0de1259f2e1be58e103ee72e12e2f13add3a6e1dce1d11258f2e1ce5d3e58e1773e13a3a773a12e1f0d03a7e11b2f3a8e10285f3a10257f19e5d3a551173a700e3a0e04e0c11001e3a110e0252f3e0bcf073a07700e0c113a75e3a1256f4b6060e3a2e12bf0e3a0e10e010011001e5113a770104e10e0d0e00e5011dd101103a773a007e1255f4e107e5dd5511777e17712d5f0ca02d0fbe10285f1eca0e10e156fcaca511ca11773e1772dcf772daf12d4f91e1d70e1284f1e11eca0e14e0fcfd11ca17d7002d3f0b0e01e0b0bcf0e0b7110d113e0b110e0252f3e0bcf07d772d7f2d2f1e7d112d0f772e4b174b4b283f254f253f0e4bd5e4b2e12af54b4b192f4b0d01d770161ddddd77d011603cfd3e10e01e10e011000e1000e10ae13e01005e103e31e1001eaf1e0191fcaca8ca6e15e02e100e31e030e13e0190fcaca533ca2e90e0221127e010b3e030b1e00e155f0b0b2e00b100e30e00e3000e3c1e32e030e01aae92e02e4b0e020e927e02e80e04b1236e92e02e401e82e031e0311e00e80370e00e3aaaa1e3aaaa403e3008800e3443311e040e30e0884030a2e0990e70063e91e00eaa6aa63e07e35e0335e83e39e0336e82,0xe10e311caca0e1159fca33ca17731eb331e1159f159f9e23e12e313e2caca224e10a0a91e130e13eca0e10e158fcaca6e11e00e107e11e83e12e00e100e32e11e00e84e10e00e10882e30e0311e00e831ef31af77911630ef2eb7e20202e90e2110e260fff0fff093f093f2230df20fff1eb2319f7702f0f2d5f227f630cf231cf77911630bfdeb317f70e164c30af0eb1131df318fdd315f77314f77112eff12e2f2d4f1dd9933dd25cf1226f221f16311f310f30ff61eef1cff0eebd1eeb309f2fffeb1a1a1231bf1e702f8f2e1f03225f6d308f11316f71330e1ca5a307fd2d7702d3f6304f0a1dd0a110a770010e712e01e0a68a8a80e0a303f8a8addd07712eef2d2f16302fdd25bf220f1edf1cef0abf0abf300301101001100103300e0abf82edf2d1f230d224f0abf2fef1001710d010abf01223f195f2fdf5e20100e203230e8a2828d8a8a0abf0abf2ecf2d0f038d2d0a22082fcf13e6266d6ca2233e601e60a133632f7f606600882d0a0a32202f6f194f2fbf88dad525dd2dddddd8ad8a3bd20a2dd0a06df06df2f5f2ebf9a59a2e0f2cff50e2828fafadd25af21ff1ecf1cdfda2d20ad2d282f4f2dff222fdd1770e17792f8f0d06b4e90289f6b900e0d7f6b6b9b6b9bd6b0d7f9b1e90e1046b4007003e6b771e02e12df9b0e099d01006b776b00113e0dd004e0f4f9bdd0f4f9b5e05e792f0f0ca02ecf3e90,0x103ee002ee9c25e15e00a01200a03100d8d4e23006e18e027e8d28232ff0a0abf02291101e2ca7e21001062020a281e23e317e2192232caca25e73e1327f00a00a1e13115e31eca0e14e5a120a2000a91122326f2eaf336f3335f332f17ca117325f2e9f3cca13018c0e10e31324f3c3c311332e131261f10e13bf0e3331f313bf1a12f2f1e132e12e8f2def910ccf31e11e3323fd331e91e303030260f90e134f0e31a91aa0e10e31322f0d0395e103110e5a33838330f35a33112e31d0e15a1e163116333e10e3cad3321fca12e7fca199332e102f0e37a1c35b335b37a35a1e3320fd32f3f52e6f2ddf5d32b331e1a2c7f1e3d35a3325ff22af1f2f1d1f20a2faf2e5f1001165e01b2f0ccf004e35e00e32e03300134f0ccf0ccf1a1a00e7a1c1c1a5a4e325b232cf5b3331ff2f9f5b7a57a2e4f5b2b2b1e35a331a1a3325df228f1f0f1d0f31ef32ef330d0010abf031df2dcf298f0ca32df113d2d0abf11202dbf0331cf210a00a00131bf0a012101034b00296f8dbe2100103300e15af20a0a207100a0a20a0a70063031af32bf100a02001319f0a0210102296f318f32af12daf295f0ca31d2d2f1f2d9f0110032d8f0aa07e35e01e30035e02e8011329f71611311328f7eb1ca11001e8770a0ca2e8002d7f00e6dd0e0221127e05e8002d6f30e01eca0066002e3f6031e030e0113e00e80111e00e2ca2e21e120e91,0xe22e922991a1a22d1a1a297e2000e10e24e90e21351f211a1a22d1a1a556e208ff8a8a3e2829a9a0a0a50e2350f21b1e2122696e210010e15bf2900ce21104210200e1a292828d1a1a20e920d24e90e0291e00e80021121e04062e01e83e2003e25e00e8202e23e12aa115e21e14e4c6e211351f3e23e1026e10d21e5a212828d25a23e1d2e200ce10dee1b8d1b28e12213661d662e195edb1534cf5d5221e3a1a1a5d523327a3e2b501011e09d34bf5d1e8a5225259a1e51e8a54e9a822e15e03e18e0d202212828d252233e06e236e030e8ae35e04e825e3923311661e1a22348f21a4e2311eb0e1a22d0e2fa285e28a2d2e259a9a206df24e30011001010101e20722aaaa25e91e0771e90b1e0221129e016df16dfaa85e25e00e80e200221e0ce27e025e83311001e80e30e03e30e00e36625e31e02322885e21e310010661e1a6e233100107722828d8a8a260230a20a224e1066d1100368831312caf11330e1339f221e11e5a13343f35a5a1a1a5a33262f0e7a35a1a5ad52c9f35a2e3338f221e7a5330016d342feb327f233ef66333e10e0886033bf10022001e18833ff220ead1b1b22eead2e9a06df833af28dada5828a8d5e9a2e1b8d2da2833df21d0037730cee05e80e0118d7e3008833e0be24e0336e87e23001e104e10e03e13e033bf27e8d2829e1be0ce16e9c25e15e06e23006e109e12e0d27e8d2827e,0x1e02d36bf3362f0b0b100b0b000a0a233bbbbd9a0a9a2e8a252520a361f22551e8a5e9a83e1a1e33e004ee32e3c5e31e0d060d3a4e32e1a3c661a3a003a7e35e01604e39e3c6680662e92e00b0b0366223300e0b6600e1a00b07e20101920128e92292828d2196f21e9779362f0a0a110d6e9dd92e12efd1e0d0a771e08a712d13130e0a0b007cfd99770e060e0221125e07786aa82e26e00e25e0550e291e20fee04e0cef20e929e0212e21d66135df11331e2111e1a1e256e1a235cf22331e23e2b6e2106e22e1020225e13e52217e203032e1026e104e52e23e1555e24e100e5ce23e1028e10d21055212828d2520e133e1550e13004e24e100e56e2104e2332e1026e10d20e10e52828d25221221e1a295e2300310201120354f922000e1a282e2354f622dd4e211990e211a225a3359f0e233e1a23223357f1e2356f1e27a7a0e25355f7a7a22352f25a5e22e90e2922d1a1a1e22e9278e203030123e92020d295e1a8e25e00e22e87e35e01602e32e02e805e2020e0331]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1462 [0x845b731022845b7e3e5310247531702ad4753170645b0848d531024748d531702408531dde02478c5370245b0831008245b7317008245b085330d10a947a5e53102475317ce02475330d170675310bfd247330d100824795e530246ebd53170471a58d53124758d53172475315ce0247d4e531024719e5d510247e5d5170247495170d0265170d0626195170d02475170d0246b71a5170d02475170d70247493160d0263160d0626193160d02473160d0246b71a3160d02473160d7024754e3160d02473160d0e62f2471c510238471c310228478c1c5370471c317008471c31008247531fdd7047e4e53102475316ee02475bae1024658e310246d2e53102477c5310a94753102682f4792e5310247a1e53101d24753101d24fa2f71953101d24753101d246b774d53102d975302d9c8602e5102d965102d94b653102d94b73102d95c674d531024751024b46531024b4731025c461953102d9753102a92f4753170d9653170d94743d53170ab40853170ab4fb087bd5317047317008ab47295302d96295370ab4750a102384730a10228475f0d0a10247530a10a94730a1008247534be10247531cee0247490953106408b80953062408095102384709510623840809310228470931062284085310275d4753106275d408095310ca2408a0d09531024080953176477a095317240809531724fb088c095372470931708247,0x5319909824085a53170984085317098640895d5317024085317889824087a5310982408531e1d09824085b8d10982473eae1702475a31008464931008247310086463100862471bd3100824785d310082473100824fa7310bfe082471931008247319900824706d3100824718d3100824731008f3d247309d100824750d3100824708d3100824731008f1d24776d310082475a3170084731700864731700824fa087a3100824743d310082473100824fb731e1d00824718d3170082408317008f3d2408f5d310082478c310082478c3170082408310083b2473170083b24083e2d100824708d3170082408317008f1d24082c310082474a310082474a31700824083100898247317008982408b8d31008247b0d3100824753104fe247533be10247295953106208295310626c08295302c862953062c8729510623872931062287295953102408295302c84729510238472931022847295f0d1024729531ed0247d3e531024729531706729531706408295303b2472953703b2408293100824729317008240853135d0247531735d02408531700ad4753111d0624081a53111d247531711d247c3e5310247531bde0247595310245b0851023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 841) (nx := stop_x_6) (dH stop_P 877 3330 [0xf6f7a7a1bbf50e00e31a1a3e04e35e020a280001ee3060d1e30101d010d2e11e02e0e5f661a3112e1a100be12e02e1030e01e31e13e01f4f2e00e5f668066055ce338af0e32e1a1e3386f1e31a1a57a52e7a2250e31a1a7ad1a0e3037f037f227a51f3f7a7aec51e01e30033d1a1a003e35e01a1a250e05e35e038e02e1a20d002e231100380f00ee0d01ee00c6f0c6f5d7e0c6f5383f0c6f25e0de2110380f30e00e35e00e31e00e1a0e3d1a1a550e2d35d0e23110b8e00e12ff381f336a4e012ff12ff9a9ad29ad9a25525dafafa9ad1e537ff8e9a5e30e10380f2e32e12e01e37e50e10003ee100d30e00b0b11000e5d05e13e319193e2112211991e23e31a1a27a4e24e7a204e33e0331e00e15df0e2000e238e0330e00e20e15cf0e23e53e28a3b3b1e23eea2339210018e9220a0a228220110ce91e8a2370376f137df537af3367f390b1e92121113f93399366f693d669211211220e113f90375fd9113f379f3365f39378f37a7a374f7a36cfd7a252535b5b1a1a7ad1a233253e7a5a8373fd7a7ad3364f37a377f31001020201010e90b010b11e26e9165f0b0b80b0e90372f10b99d165fd0a0371010a0a3363f0011011371f370f00110d99036ff1e9d1e0fdfdd0fdf0fdf36ef0fdf2e9d933221159d36df31010d0a31d00510a0a93e1000e521bbd8a8ad0a9a0a559a9a8a8a0a50e0a550a50a5dada0a0a221b0a,0x1e81e03304e300115e05e8d2820aee1ae55e104ee32e139af2e316e33e15e34e13e56e33e55e10e300300e636002e30e601100126250310100d00e31e03060011e0661a0050e10e0110e00e50e30102e104e5011d3104e30000ee16e5d2be50dee104ee32e1397f2e356e33e55e38e16e3de134e1a1e2c221e31e1a253e2c2122e31d2335e1a2256e3c0b3e2553e13e22e527e1d9e27e5d252ce12e5250fef50e1a33e5223e0fef1a1ce2520e58e3c5221e11e31214e20e1210e233221e35254e20e5252110055222e1000e1094f094f2250e29a222e9a223b3b2e23b3b29a9a0e250e21e53e20e5252e2528256e25e0552255331e03e15e0552822e03e15e00e521e313ee05e39e01e315ee05e39e01e32c2c1a1ace3100106201a1a2832e013cfd1e300394f033e031e00e13cf1e313e08e3ae0199f0b0b2e1a7e31001062020a2830a0a32c38a8a30a3e310010caca1e8a0a0a0e3101394f0b3e30a33e0b3ca0ca0198f0b0b530a0a3008a8a008e310010caca1e8a50310100d02e37e0197f0050e0300389f301e30033390f1a1a003e35e01a1a2507e303ee01e3be07e34e02e16e00e19e03e31e15e0306ee09e30ca0d3e310388f3d010d11e302e11e00e5fcaca1a4e3112e1a1006e15e02e102e35e13e01f7f0e01bdf000e5fcaca5330caca058e32e1a3d5e3387f31a57a53e32e7a2251a7ad1a6e3037f037f227a51,0x2e14e01e5111e363111e31e6192e13aef223edb150e35b333b8f34e2b351a57a51e33adf223e2b5330e0330e01e31e0331e00e15ff81100331000e10e0100e5113e01e19e00e58dd771e10d1e13b7f1d1e15d1e53b6f3b3f591e13b1f1e1557010d3b5f93acf211331000e1011e0d0e53b2f20a20e5dd0e522e59a53aff55dada5528a5d53abf0a53b3b24eea8d537ff5d2da0a2253b0f2113003ce102e58d02e5d5e20be122e11e522d253acf0a090903100d5d113e8771012e0551d0a0e177008e10a2e13e5d0a55e28e100e54e23e122e12212828d25220a10013e633122923a0e311e33a995a0e57a7a1a0e3227a23a33a9f0e3533e7a5a2e30e05e39e00e15ef85e22e01100331e00e23e02955223a6f219af11700d3a5f1e0103f93113de02e103f3a3f0e05e20e00e26e0d202292828d8a8a1e253a2f0055da9a525d0ebbdd9a9a8a20a20a0b7f0b7f0e2525fa1e9a8da2d9a9a259ad9a2300e3002e232e035e039bf300e23838398f1a1a1e32e05e39e01a1a28113e06e17e01e526e32e1032e13a1f2110e35e139af113355223a0f2511397f5511dde37e12828396f250e2d20e50e253e2d8a22396fd2e21eea5239cf28399feaea2ce31e12e02e3111a1a0050e405e38c003a0e4053a8c5335e1552200100e100e10020e13e83010e03e3000e12210e25e102e85e2ae100e56e26e10e822d5220e0388003e31e0,0xe8a88a88a8a1fcf1d3fead8a8a8300f0e8a9a9a828d22558a8a5e9a0e82da1e2520ebb225bb0eea2ea3c9f1e2d1e29a9a0e23e0f223b23b1e25c5c3dff0e23dbf3e23b221a1a0e23b3f0e2d29a36ef223d3f3d1f222fff0e2232f23cbf3c8f2da2dcc20a031f8a8acc22d228a22031f1e2031f031f2fa36df22231f0e2da2e28a2cc1e2559a9a282d0e28a8a20a22d22062f8a0e259a9a282d0e2da1e23b1e2d0e2cccc8a8a4e2cccc259a2282fdf0e21e8a0e20a1e2049f8a1e2fa0a22d25d29a220a2d28d2d258a2da0a2066f9a9a20a558add0e20a3e2555e9a25d0e53a2f0e528a50a1eea525d23b2e528a59a8da0a5224eea5520a0e29a0a0ebbd2d9a2255259a9a8a5520a066f066f3b2f9a221e8a7e9a525520a1e22e54e20cef8a225522d28deaea888a0a26c20a1b888a0e20a20a1e21e80e2d522d9a226c2ead1b1b82fcf228a2e9a28d225528a86c5e9a1e80a0e256cdd2d2fdf2255286c6c8a1b252dad0a6c6c9a59a533ff2fbf221e8a0a1b0a1b1faf1d2f20a880a2e20a3e2cb8a3e9a881e2fa22e9a3e28a2d7e9a22e314e02e3ce028c8c2331e00e3100334e022828d8a8a23bdf3c3f3c0f17173bcf03c2f0dee01e16e004ee10e313bbf0d032e103c1f3103e53bff353e30e1556110e313baf3d1e1d3dbdb0e33bef3db190e32edb5b551e33b9fd2e3d32b2b0e3d32b57a0e32e2b10a29229e18e00e530e,0xc8f427f7233f19bf3c7f2330030e160e1b3c6fdd3310370063aa10068d112210dd2e09e200115e05e8da2822e02240ef408f2e2521eda25bb2bb5bb5bb2252ea30bf23effea3e8fea264f221eea55c2eda1e25eea3e2407f2da52230af225c228a3b3b2e259a9a282fa2dada2412f240df406f405f22dddd6e25c2da0e5c23b6f3b5f3a5f3a0f22dddd23fef3fbf3f9f3f3f36bf2234bf348f2342f309f308f22dddd23eef3eaf3e7f3e4f263f2222cf20ef1fdf1d4f1c2fda7e2404f2dada22049f28a3b23b7e2da522dada22d25d29a22307f2dada22d28d2d0e2d0e28a1e2031f031f3e2cc2da223b3b22559a9a2d822dd22dd28a8a2049f049f0e8a3f7fcc8ad28afbfb58a0e20a220a59a9a588ad0e8adad5253bd2ddddd0e28a28acccc3bd252dad0e8acccc9a59a53fdf3f6fd8305f82e28a2e22e8a2e259a228d0e28a8a2e20a223ddf22dada1e2520a0e20a2520a28228a8a2e20a2e21e8a1e0a2259a220a28d2bbd8ad0e8a2e9a29ad2255257e9a85d558a558a8aeaea525d23b55dada559a9a5da0a53b3b24eea8bbd2d9a22552dd3e52da9a0a066f066f0e9a58a0e9ad1e9ad3e9a5d2e8a525d1e529a50a221e5d58deaea8dd1e8a9a9a341f301f8a88a820df1c1f28ad22552880a220ad58a9ad9a8a56c8aead1b1b8a4e9a28d225526c8da883b3b3e9a0e8dd2d305f225521e1b252dad0a1e6c9a59a59a9a0,0x3aa113060e12166f3c9f3314f13428f60030ff234f2d114f3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1467 [0x475a5310a9475310c72f24733e5310247b8530246b751023846b731022846b788d531062408f3e5312465310d52f247591a531247b81a5302471a510238471a53102384081a310228475310762f2475310625ad7b6e531024753d2d10624088a530c8468a31028468a5310ca47195310257d7510287d465310287d4753e8d10647531022a2f47531701fe47595317647531766c4753106a947b85370647b85317064085370c84653706c847531706c8408c95170647c95317064085170638475317063840831702846317062847b8537024753702c847c95170247517023847531702384083170228475317080d2408197a5310275310d102477a53170675310d170240853d8d10247d4d31024643d7a53102753170ca4753d8d1702408d4d3170247531062fb75319902fb7e6e5310247531706fb7530f9d24651041d246531041d24731031d246531e1d02fb7a0d53170475953172474bd53702475370f9d2473bd5170247517041d2475317041d2408317031d247fcd31702478c5317064088cf5d5302475317024e0e08531703b640853d5317024087a53103b240843d53103b240853103b24fb08531e1d03b240853e2d03b247dbd5170247517ed7024731d6d70247566d37024753a3d7024700d31702474a5317064084a7a531024084a531e1d024084a2c510247531702454d085a5310984753109864753109862408,0xc9595310240853182d06240833d510238475bd510238470c510238475102383a2f4751f802384773d51023847bad51023847510238a7d47519d102384733d510638470c510623840851f80623840859510238475102386c4773d51062384085106238a7d408b85023846b85102384750238c846510238c8475bd5310238408531f80247531f80238408531f806240859531023840853102386c408b853023847530238c847c9510238477ad3102284763d3102284752e31022847310228b0e4731f6d02284755e31022847b5d3102284731022844d473dbe102284786e3102284784d310228473102280b47a9e310228477ad3106284759310228473102286c47310622844d408b83022846b83102284730228c846310228c84784d310622840831062280b408c91022846c93102284710228384631022838470cd5f0d1024719b8530247195302c84719c951024719510238471931022847b2e5310ca24085310ca2d92f40872e5310ca24085310277d475310ca277d408589e310247c5d5310a947539be10a9474cd5310a9475310a924d47310a9f946c5d5310a924085310224d475310a9224d4083102f946310a92f9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 841) (nx := stop_x_6) (dH stop_P 1066 3776 [0xa8ada8a8a9e2312230e27230e27234e2331e0a220a276e200110100110017282aa6e23310e2370f22438f2314f0e2235f66bcbc22bcbc223dbf2bc1e313ee05e39e08e37e2620a5e3d663a0a220a02ee04bf8a5e30600a01015e30e6220a6202f63a2e04bf668a8e37e20a20a5e38a3ad8a0a220a5e38add8a0a220a3a201f1d5f3a22d4e230a1e22e8a21e33e0a220e8a20a220e300e300e300236e238a8a230e25e3001e89e25e15e53daf2525e1330e031e01e33e0332e022300a20cef8a8a3d9f8a8a23304e300115e05e83d8f2822e05e20a3e2432f661e230a223a437f23e04bf8a8a3d7f8a8a200a020220a2432f6204bf3d6f0e232e20a3e288a22da8a2e230a223a436f220a2431f426fce2ae022900a1e5da8a8a201036ffd3d3f133d30e214e00e10435f01020303a3a753d2f43bf30012438f03b7f99d3d1fd43af70cef3d0f23303113d31001103a055d0d010173018c100d5d2200d01010e0be2006e12e05e83cff2822e08e2005e1de53cef25ae27e5da252ae18e2004e10de53cdf258e20011be024df2022900a20cef8a8a3ccf8a8ace29a9a0a22ea9a220a2860e8a20a1e8da8a8a200311f1d3cbf3430f1160d342ff300abf1100d8d622000e10e00e2425f2112d030abf773d7183caf772e12e62e1166f664e11e6aa61336311dd66310f66d1e6122df11fff60e114fd114f6137120aa03110ca2068d,0x303045ef345bf0e9242df1e06ef1a1a44ef2e1a2241df21a1392d003bbf30d392045df06ef44df41cf7e2330300e10e303990e1a3344cf1e1a2241bf21a3322f345af112d003322f45af11242cf44bf41af3eb112d3321f3345af22d5e26633d22333baf0e3d3d375f0e1a3344af1e1a22419f21a1eb2d0e6d3321fd223bf66449f418f0e1a1e23d1a1a2d1a0e2381a23bd21e33b8f3a9f1a1add1a374f36cf2356f234cf243ef43cf23343f31ff1a1add1a265f247f22239f22ff2434f429f220ff205f1d6f1c5f5e1a3d8e2421f1a1e2d220e33b9f33d3dd3d3373f23320f3d3dd3d22238f242bf9e25e15e5417f2525e102e34e06e33e0116e022332552fc25416f206ef23304e300115e05e8415f2827e00e322d24e3d663e2392219223dbdb27b25a414f219df2200a02023112165a5a413f2e32320e3f0e3f26e381a223bd4e23327a2257a223327a7a25a42af200a1210a0a0683fff3e8a3e23e301101001100601160e36622ef204f633161f660e1a5e3371f1e2237f2428f1e1a223dff21a0e23133445f1a1ad100100abf7001236f433f6161f3def2e7220023003100177226aaaa60eaa6682e76e20e722fafa20a220a0e722aa626220a6aa6aa0e722049f049f20a220a8c8ad8aaa660e8a3e243ffbe22e3000a220a661e8a20a223ddf8a8a033000a0a2219cf3dcfce2384f0a228c439f220a2aa60e8a20a288,0xfafa5e9a81e283b3b2e2881e2d6e2395f9a22d9a2282adf228d3e23116622d21a2e20030b0030661e1a7e3103e2010101010e62200e1a2284e233723e302e21e3100106201a1a2822e31468f3e234e3c1a2252e0b23e61e3145ff3e23366922168e1a2e3451f235e1a227a225471f225a3c07068d11206003ee32e05e33a001e806e2003a06201a1a287e2010226e32232caca0e1a1e21e01e83e21e1553e23e10e522e122d1e290e1a1e3d660e20e1991e1a20d11d6601660e1a1e21e7a1e346cf3e1a25c220e57a7a25a246bf27e36e01602e32e02e800e20e30011e27230e2720e3d1a1a9e26e020e8210372330601ca2068d09ee01e39e00e312e06e3ae1a0e31a1a57a57a2250e31a1a7ad1a266f221e7a55e35c7e3111e01e1a2e23325e1a23221e310a0a20a27e313e262d4e3191912e92212e104f661a3112e1a1996e10600a1e12e32e16222e1104f6681661e15e20e10e210e3633125e15e00e30e11e02e82e0334e921116ef16ef555e23bdf0e3465f3464f3326f1e1a33452f1a1a1e2339211553e233003bcf392330303325f111e1a55de203730468f30b03033766303045ff3633722421f21a3838451f1a1a8e233d220e3324f3311242ef1a1a33450f1a1a552241ff21a1103463fd20b11463f376f244ff41ef110d2de00e231e03302ee0de06ef1a3e1f06ef21e03bbf0e3463f3920d2207e20301e3323f,0x50e31a1a57a51e3d223e2b533bff4e33a3a7a7a1a8e33e27a23a1e1a1e344ef1e31e7a3a1a7a494f1a1e326ff227a0e51e357a7a1a0e3227a23a344df33bff350e30e1a3a7a1a2e7a223a4e7a3a82b7a5a489f31c237bd231c235a5add491f7b8e36e1a1e344cf1e31a1a3a7a1a2e7a223a0e3330f31a1a5a491f1ad2e3d221e7a5a344bf0e3330f35a1a1a5ad1a35a2e326ef221e7a5a2e35a1a1a5a7b52c9f35a1e3d221e7a57e3489f7b7b1a8e33e2d2d1e1a1e344af333bef1e3d3ad3a1a3ad1a1e3379f223a1e35a7b7b1a0e322269f2d3449f2b37a57a50e31e1ad7b1a1e326df2223df3a209f1d7f3a2e301e33e0d022e0330e84e1a2c0e23e32c2c211a1a2519212e031e01a1a3e03e31e01a1a250e03883e03e31e01e81e0331e632e6213e319213e1a333e1a225b335b1e1a254e27a2525b25a210d37311e2037266100102020600e60a0101662e2661c8f2e130f62303d2e2663e23003100107722caca20b1e021e013df47ef377300394f0b0b2e0221e00e13df822000e234e021e0d201e2828d219ef0e2004e233e0d023e028822d85e64e02a3f62e0660e24e02e847bf25b5b2472f0e2421f20e84e3b2d3e3b225b9a29ad9ad2d9a21e9a25b5b2d8d828d5e9a822055474f2e0303e68e0162e0660e24e01e83e030e288473f25b5b2472f0e2421f2888e3b2d3e3b225b9a29ad9ad2fa9a21e9a25b5b2d8d82,0x22030a30210f1ccf8a8a0a80a8d2e8a660663135a5ad45cf0a4bdf312101134bcf4b6f333f4b2fd38a48af5d20a16011621600160d6225e12226cf2d2e32e1278f2213dd5d5d111ad6e17e91e3026bf0d345bf0e32e93e3277f229d5d591ad93e10e311062e1026af0d145af3e14e5a3e313312caf3e1d221e11e5a10e32e252234e257a7a25a20e3f0e20e1a2e2459f21a1a49cf276f23227b7b1e1a2d22332e2d522d7a22d5a22dd8e1a1e23321a1a57a1a51a272f1a5a3e1a30e23d1e22e1a0e27a225d225a1a49bf5e1a458f0e3f1e1a1e2331e1a57a5275f1a1a5ad3e1a2e7a0e1a3552331a1a223e7a1a5456f1a0e537cf2b2b1e3a7a7a52332d223e2b1e57a7a337a57a55323227a2d7a455f0e1a51a7a7a34ef5e7a2e1a52e1a52331a1a221e5d55ad2b2b2e1a7a7a0e1a5a5e1a2332e1ad51a1ad7a1a57b1a7a454f1a5a5a1a274f0e7a335a5a1c1c5a37b5ad25a0e35a2dd5a2d22e7a51a1a35a1c35a5a32322272f2ddd46af453f7a57a57a7a0e1a5a1a5a273f240f20bf1d8f4e1a5a3e1a2331a1a221e7a5a5a3e1a2235b1e35b1e2337b2e20e3f1a1a1e33e1a33452f223c0f33332f233e1a25335e27a252269f25a5e1a2e3451f233e1a1e27a225d225a537a55498f7a7a48bf8e36e1a1e3450f1e3331f31a1a2b495f1a2ccf2e3270f222b0e31a1a5498f51e3d221e2b5344ff0e31a1a5d51e337af225e2b,0x335f3026af20220a26220a0a012060310334f04b1f18490f0e30e21e14e2d122d92e7c1e62e21a1e234bff4e21991e1a20e620e64d8f7c1e61e21124bff61991e7c4e630e21d1e20e6292211e1a345f28bf662662470f448f3661e2112664dbf4d7f9191ddddd7bd1addd1a006b6b65e07bf91663112112d223e07bf96d60e1310e92e1d223edb1e199339000e1212292d990e612e7c6dd3a11660e1366192e1d222edb17b11addbdb166336361e361e2332caf3e2140f140fca26af4d0f4c5f7c48ff32268f333f4b2f460f4d2f4d1f321df2331241f34cff4c4fd48ef1ad0e2d331a1a232e26213e319211e1a1e3622241f0e3145ff4e2d1e23c2f392211e1a906b4c8f07bf07bf48df11e7f2311208f3139104c7f97c48cf7e313e2d2d4e3d33d1ad1ad0e312e1a0e31d14c7f2e1d221edb10e31d1d2e137df225edb10e31208f192e1d223edb133c1f4e33a3a993a8e33e2923a2d2d1e345ef1e33a3a991ad1ad1a0e32e1a0e11e31993a33122923a345df33c1f31331e93a93a2e9223a3a993a3a991a0e620a13316646ef0a30022002660101345f28bf6226]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 188 [0x5310262f24794e5302465310562f247549e3102475310afd24753199d0afd240843e53104653199d06479cd5310647534ae102476cd531062408b859530247b853026c47b853bb062408b85953102408531bb062408595302c8475953102c8408b85302c847c959510247c9502c846c951064c47c95182d062408]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 841) (nx := stop_x_6) (dH stop_P 1257 414 [0x3003ce10e2120e11a2281e103ee06b6651e10bee0be201011e3227c2285e3667e310010770a0a80a8d8a8a8660770ce10e61e17c7c6681e1214e3192212e6222e12e1a2251991166111ee392373311665e1a1e3177310e377e212215e23003100122661a2283c0ca06849af120602e31a1a28e3126cf211a1a254ebf292214e31468f25e31e3c221231a2252e0b2467fd0b3367f390b314c9f5499f4eaf19210a20221466f0a0b39099314eaf114c6f5497f3c3f0e31e3a33465f223336f231a1a232e2001302e233026bf201a1a25220a464f3c3f1000e1001e13e32e122923a1463f4e15e5330e11e32e1d001e11e511e31a1a28e310011a1a283335f234e9f226af220e05e300ee02e31e01e30bee09e2035e103115a5a213838493f35a31e12caf31d012026af03108492f334f4b1f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5)))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 923 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1521 [0x88a685310240868531702408682a531024089a68510247685102418768531024180868695310240868531023a408537ae102476ad53102476ad6853102408531024aa2f716d531024716d6853102408536ae1024722e68531024082c53102472c68531024085314ed024749a1d53102408a1d531062408a1d531724753109fe2475310244ad75310b9d2475a53108b24084953108b240853108b24d7d0853108b624088ad531024753109fd2475310d3d24735e53102472a53108b240853108b2418086953108b240853108b23a408495a831024085a831062408195a831024085a83199024081a5a8312475a83172475a8317024085a81024187ccd531024753102461d798d5310247320d1024649aa53102408aa53106240819aa53102408aa5319902408aa531702408aa6851024753cae102475310249a2f75396d10247538ae1024749e853102408e853106240819e853102408e85319902408e8531702408e8b0d530247e85302ab47e8510241875312de0247531024ac753129d0247531d1d024749531b902408531b906240819531b902408531b99902408531b97024089bd5310247531024ea2f744e53102478bd531024751b9024187495e931024085e931062408195e931024085e93199024085e931702408b0d5e9302475e9302ab47685e910247ecd531024753102490d7a8d5310247c1d53102473cb10246,0x1b5310241808531d80247531d8024180822d53102418085319902418081a53102418088a531024180853102a0e4180853170241808395302463953024187395310247395310241808537802465378024187b0d53102418081c531024180853102ab418080953102418085310dc2418082a510241872a5310241808195f4d31024085f4d317024085f4d102418776e53102471cd53102475a695310474969531024086953106476953106240822d6953102408196953102408695310246b086953199024081a695310240869531702408692a53102408695310241808535ae1024733d531024733d6953102408531024ba2f726d531024726d695310240855dd3102470bd69531024082c69531024085ea30246695ea3024753ba0246531ba02476953ba02471981d5310240881d510241875310223d65310223d4753102c0e6531024c0e753169d0247e1e53102475310240e47531063a4719531023a408531023a46b086bd53124653188246531880247fbd53102479a51023a4751023a4187531023a418084959c310240859c310624081959c310240859c31990240859c3170240817e531024753102431e72cd53102475a685310240849685310240868531024d7d08685310624081968531024086853199024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 923) (nx := stop_x_7) (dH stop_P 420 7633 [0x6e100110e047e0034f4e100114eba5e0ce41cbfde403ee071f4430e071eba0e06a8e042e071f0e00e41eca1d13ef1dd013ef0d013ef0d010d35e437e4344d2e4d05ee4ce0aff002a42a4e41e13a95e11bbf2e13310e73e11aef221e10e5191046f1046f1a9f553e0c00aa0e11e95e17173133e52a3a3a2e13a11c2f0d03a96e10e96e14d3a14ec2e133111b6f7111b0f116a6a0e1330e14d3a0e141adf221e11e513a2a3a2ad3a52a191032f1032f1a8f5510e03a0160f160f4e01b9f300e7022333e03e800044f881a7f880e0d11aa3a3a44aa9e0707d023e82a3a3a000e0c113a01e3ace033001b4f70223301acf004a4a0e0330e04d3a2e07e800042f881a6f8801d01003aaaaa3a001100e104e13e0117e0301b3f01aff100e6a001abf004a4a0e01aaf20e04dd2e07e82add82a100fb881a5f882e900ee05e47de9b51e91e08e40e00e1be02e9b4e0dd3e1440dee05e41b2f3e17e44e56e11e08e1d1d6e04e4006e41b1f6e44a0e47e2a1e040e03e41a4f2a2a09ee04e3d5e3be40dee2a5e48e3d3004a0e35e4ae2a0e30e46a0e711d1e71d74a0e700d1e70d7010d76e4777e4d07ee4d6e4ce2a112e84e41e1bad0e20170f11ba0d7e14e404ee2a81baba2e87e170e133e11e01aaf144e10e48e2a0e1811d1d1e0d2e0d0ae40aee81e048e070e030e06a0e0d07e49e80e0dc01d1d0d0d010d9e40e2a55112e89e4dce4,0xaaaa02c2c0aaaa06e837722333e03e80e0d11aa0aa44aa1e044e82a0e0707d021e0aa1e0d11201faaaa04b4b3e01f3f0e04dd0e0ae837722332e0330e04dd2e03e801d0100daaaad001100e104e13e01f2f2e04dd0e07e82add3e8301e9f1e10010e01001e4f20e04dd2e03e82eba5e00e41f0f09ee9b0e40e00e19e03e9b001e4705ee4ac6e0dd3e144ce00e41eff0e014ee9c2e41e8f44034f0eee1aa1d1daa1dd0aa0d0aa0d010dd5e4d5e4d3e405ee2a44d4435e43441e3f3e40e2a2e46e3000ee3d30e00e308ee433de4330dee2a4e42e10e711d1e71d700e700d702e7010dac75e4777e4d3e41fee2a4e42e1d2e204e170e133e11e01e4f7e19e4034f11e41eee2a7e1d1d7e070e030e010e0d00bee4d04ee412ee2a40e166311baba113eba1ba4e11d1f64e1135f61baba1160e16d0060e10eba0037e140e135f2a161e16611d8f0d01d6f311baba4e1330e10eba0e1baba1ba3e10eba3e11d0f1cff3e14dd5e14e0aef2add5e0aef0066070303023e0663e00e105f0080600d116064423e04474e040e105f2a061e0d111d6f66070303023e00e4b1e0335e01cdf0e04dd5e09e0c8f1d0100d66d00110102e104a0e011e00e10e00e19e01ccf2e04dd5e04e0a0f2add5e0a0f1e35e09e41e3de45e31e05e41e30e06ade042e116f0e044aebade0acde001ee4174f2e02a2e71eba1e04e42e15e00bee40e141f51e11e,0x2f0220f106a6a11e0cb20e046a6a4e09e82ad0a1e80fb8821bf882e1aa1d1daa1dd00aa00d0aa0dd010ddd03ee4d4435e43440acf3e403ee2a2e4048f2a2a2e43e30d5e300ee4330aee2a5e48e3051f30e00e3ce438e2a1e10e711d1e71d700e700038f1e70d7010d05ee41dee2a4e42e1d2e20e10d1be40dee2a7e170e133e11e0cb15e4ce2a11d1d0d0d010d9e49e2a06ee41e13a110e60e11e530e17113e91912e9193e0c0064e140e52a0e10070030e13a3a2e13a1216f0d03a2e10e96e14d3a14213f0e16e52ad3a52a30e174e1330e10e90e1991912e91910e03a3e0136f6070303026e060800d1163a3a4e040e136f2a4423e04473a3a000e0c113a03abe02e117f2a070303024e043a1e0333e03a081d01003a663a00116e0115e06e52add52a010100e101e9004a4a2e00e10e00e13e0101161d5e09e4176f660f6f0f6f112a0eee044ae05e4003e44a00e41e35e0be41e300e18e013ee404ee084f0e03e45e92e728ee08e4175f2e02a2e71e91e04e42e16e0de100110e047e010ee41e521e16e01e18e91e02e90be430e071e900e10e014ee404ee083f0e00e40e1aaaaba5e11f7faa116e4c3310e73e11e6f22113e4c1e1aad00aa0e11eba44e4c2a0e17173131e1aa1e1aaaa1203f0d0201fba6e10eba1e11f6f1f5f3e14dd0e17e5a2add3e5a33111ebf7111e7f116a6a0e1330e14dd0e141e5f22113e5a100,0x1e81e0d0e710e75e4a470e00e740e7068f7002e090f788ce3be4a48e3004300e31e0330249f5e300033f37e0ce0b1f0e31e4a3a001e80d221d23272723204ee4a0101011011001100111e020ca0247f10246f10cb2006cca0e010012e0ce0b0fca881e4a1001e801eba6e04e45e003ee40e0e6f8ba1181e040e03e430e071eba00e1ae06e42e0e6f0e0220d70033e25e421e04e2a3e2068f223e0303d222e02e421e2a443eca0e0771e0033f6007700d32eca2e0d62e07e40e21e460acf0e02e46e2a41e2030e100d106e11e04e2a1e22e13e0cb01e12e00e4002e12a2a14e64466030e0111e06c100e100d13e0d107e4660e13e02e45e2a11aaaa3e1230faa11220e13310e73e161e14e4c1046f1521ff4c4c1e1aa0a00aa8e17173133e4c2a1aa1e1aaaa1123af1235f00a00a2e10e91e122ff22ef3e14dd0e1220e13311224f711221f116a6a0e1330e14dd0e1408ef1e17e5a2add1e5a1032f1521ef5a5a100aaaa00aaaaa3e0226f300e7022333e04e80044f8821df880e0d11aa0aa5e0d021e0707051f023e82a0aa0e00a00d110aaaaa2e022cf4e04d0a1e03300223f7022330e0330e04038f0a4e0ae80042f8821cf8801e18e022bf03ee13e004ee80e005bf886e0102ee01e1d1d0ad0a0000ee1022af6e10d07ee106a6a4e100ee1b8d7e1b100fb153e1d00a00a0e0100daaaa0a00118e0229f114e04d0a1e03022,0x62e00e81e00e606063e03e80caca116d064461e04d660e82a3667706a012e0d0d2e711ee01dee89e003ee31e06e36e04e32e83a001e808e3051f33430e00e3033f332e119f32a0e62e00e800e61e03023e03e80caca116d060e04d660e82a7661e205ee030e070e0cbce023ee84e01e64e00e6030e01e13e01e801e6100d010e04d110e8cbcb01d221d6e20102e11e00e61e10010012e026622112e81001e80327272320e00e144d100d0d0116cd62ecb2dcbdcb2a2e64e00e6020e010e013e01e802e6000e14461e04d661e8d862a0e11eba7e070e035eba7e04e48e02e4d7e44a07e414ee8441e23e1210e2aa331775e21e13e4c6e240044e4c2a0e172231347e211259f3e22e14026e14d21222e5a2122a22ad25a2a3311255f711254f11330e1330e14d2140e21e13e5a2e1d2e200ce10dee1b8d1b800ee10d7e1051e1000ee301ee4a05ee41fee2a4e42e10e711d1e71d701ee4a17ee44a0eee2a4e42e1d0e170e13103ee4a105ee41fee2a5e420e137732e124df1e25e12120e10e107f22520e1d21e100110e2005e140e107fae21e1ba1ba11e60e210e106f2251e232300700373e24001e640e106f5e210102e10dbe2ae122120e12e118f225ae2322124cf22330d2202035e21e104240204ba1ba1caca662424d262208ef0e211e0f7f22a22ad20e0f7f2251e77e4a1e702c021e024bf1e7220602e4a2e0ce090f00,0x2a36300200371e6110e610100a04043e61120e1137f112a160102e10d6637737e1220e137f61660e166284f281f00a00a1104d40d04ca27ef27cf27bfca0e64d4dd642121213fec4e08ef2add1e08ef377223161266f26330dd60d03360e1baba1220e08ef5001e62e02e80e070e0303023e03e800d116065e026ef021e82a3033e0707061e0d110a664e0277f4e0426af0a0e08e80e070e0303021e04770e04332e03e81d00110e0ca2e02e80ca030e02e13e03e8d6610e015e0268f111e8cbcb010e0441e1dd0100d660a00116e0276f4e0425ff0a0e05e82ad0a1e800a030e010e025e10e04cb22e03e8caca0e61e0440e2a4caca11626bf062e01e40acf661e2a0e070e0301025e01e2a0e0771e0330161d5e09e45e2a9e030011e06e42e2a00acf9e00e46e2a0e02e42ecad66ddd00600dd060d0ca0dd0440dd44040404040e048e0acfcaca88002a40044ad0660036306600360363061e41cbf025df042a8802a2a443eca2e026ff60e03e40e642e6461e03e45e2a1e0771e0331e070e0301065e02a2a02e60e11e01e42e62e12e00e4002e12a2a10e6030e02e15e01e2a0e0111e0cb5e64e0269f101e4660e13e0442e2a40e6030e0111e0cb11e02e15e01e2a1e305ee01e30e01de05e303ee04a09ee84e05e70ca00a1e70ca02c1e02e6066e0ae09df001e81e0d0e710e7038f77447700d01e7068f772e09df72a0e,0xf36a1181001e802e4a111e05e806a331d33dd31e6a31ba12eba1ba132b1f12a9f29ff2e1d1d2e17e03ff5d03ff51baba1e1b16a331d330d0ad0335e6a3370a7d335e6a0e101012eba010ba010e011001132b0f02a8f29ef1e10269f010245f010cb0a006cd3e003ee03ff88dd03ff03ff881001e82e16e04e4006e42a5fbe42e531e11e040e04e100110e02e47e0ae100110e002ee31e10d1d2e101ee401ee2a1e430e144d103ee43e317bdbe31d3e31d0e30e4d66d4e311d3d2e3d966d40e34d0e34e949404ee085f2a4993e1771e17b6117311d33e1d60e1d310e060dd1010d1dba67e40e35e11e466461e49e2a41e32e12e31775e21e15e4c6e25e10e31e1711e30e12a23ae2032e14038e14d310e311296f311078f11330e1403ef3142e21e12e5a2332a32ad32e5a10e0303302e25e05e84e2338e0722d223e82a33003e3032e0331e03e32e0330e04d34e09e87e2300ae13e04d201e2110294f004a4a0e0cb20e044a4a4e07e82ad22e80be39e40fee2a5e48e3d30e00e35e4de2a1e17721103ef0e731d3077200d6e212ee40e30dee2a5e41e25e0d09e409ee2abe070e030e010e0cb08e4ce2a061e1282f1ca1e120e10f8f11ca37732e1267f163e1220e0f8f508ef0e10a001400440e1d1140e0f8f1d61e1001e16166116627df6621e61bbf0e0d8f6377221120e1baba1220e0d8f61108ef60a0064001e640e0d8f,0xbf11002e18811e20247f10e040099004d2e80cb1e23e11e22e100e12daf1102cdf3e1211e230e02e199024d122a2a22d171f22a0e01d1dddddd11d0bee48e07af54e42e1d2e29e106ee46e07af2257e1d0e1d3e1d0e1d0e14034f1140e07af0e1511d1d0d0d010d0d0d1e11e0d4d1e15e04ae034f001e9c2e17e070e0304e47e0440044004400447e00dee4ae034f2e02a041e08e1d2e208ee16e046e034f009c7e1d0e1d3e11e0d143e10e034f0e19c10e01e32e82c7f30771e35e03e80e03e30e044e82a0e0707d020e04be30aa0d5e3d00ee4de2a1e4d442c5f6e3442c4f6e40e2a6e30d031e6ace42c5f0bee2a5e402ee300d300e300d304e30cee4d36e43319ee2a5e41e307031e6a9e40bee2a5e402ee3077300e3077304e307ee423ee2a5e41e32e013e070e030e010e04a00bee4d1cee2a05e400ee3133112eba1ba130e732e16162e1ae0bdf51baba116613e31144e30307731100e3114770e3433770e32a07ee3d305e313e31103112eba2212e32a4f2e3117b37b33e16222e102ee095f2251baba1166104ee3112bef32b8f3e31ae31ba1ba10e312acf32a2f0e3078f334340e3116162e14e0c9f6e32e0c9f51baba116616e30034a30302b7f30a0302c33220e300e108f33800d323e3737d364e34001e640e108f2a031013e0d02e310100d00e33e033e02b6f39e040e3038e81e30102e1302a0f1e12e00e142,0x8f211232a32ad3078f2e30e131e14730e1433e22e5f0e12d8f3e12120e302e301e33e02e4f022e0331e80e3113e0440e0d3e80d21e011001e23003300e267e22e3f2c202d7f022330e143f800d22110e2334000e622a2a622ad2212212271e210100d1e21e038e0388002a1013e0d2e233e02e2f022e0330e8be230401e3034642e0e7f8e2331d221310e32e1f3a202d6f022330e0e7f0e210e04e12e822132e12e02e0f11002e18811e2013e0440e02e9f3e80cb11e044008e230002ee142e8f212215522a22ad2172f0e2132e1010e22e00e14cb212dff1102d5f3e121811d314431e10e42edf33111e20032e430e2a2e316e21e42d2f2e11e2a0e1731e1335e12f2f60e1d61060d963e40e31e41e60e42e2a1e17712e31e170e130e10061e42d1f1143111e2a7e3de137e1d0e1014ee104ee086f4e12e76e20e712e92210e7110e3116222e16e0a3f224c19911661e103ef72d2020772447102d077110e32e0a3f72a0e25e16e22ddf0e12cff0e130e121211d3e20e1990240e30e0a3f2a0e3775e14144e71102e1d1e2323ee100ee0a5f22177f5e1ce312e92210e32e16222e16e0cdf225a199116613e3d0e300e3441e3d033117b7b332a2a1e3d0cdf3e31e11e315e22dcf0e12cef3e121211d0e20030e199034d132a2a33d0cdf32a7131e1d2e20dee13e030e174e11e0cbde10008ee072f0e1220e10e01e22e11e02d,0xe40eac01d71ddd77dd11d03ee4274f8e48e03cf56e42e10e711d1e71d7d2e7d2e7d11dac7be474776e42a6f44273f8e403ee03cf1e41e03cf2e44e35e05e42e341e3041f0f1e42e0e8f0e41e3114e043001e40e0e8f05e15e04e40040e32e100e40e144fdbdb0e10e00e10e01101044e01e4d1e1013e0771e0dca007300d34e1449e04e41e00e40e31e41e32e1041eff1e42e11af002aca6e91e099002e41e04312f4312f2e900e44e0d4f4dd1e0771e0d300e70e9112e041cbf001e40e0d4f6e90e0771e0dd007031e91e0991e02e41e00e40e22e9d01e40e00e46e8448e32e75e32e744e34d22402ee096f0e48e3d5e3d342a2e3444e3070dd76e43e346221e45e2a443e3aa0031e40e2a30e01e302e35e05e80e03e34e04d228822a3304e300114e040e33e0431e12e0308f20e04d24e04e822a22ad22e80ce75e3700ee4d76e344309f6e407ee2abe31e19e40fee2a5e44e33e11e0308f15e4ce2a2e31e032e0ce4d07ee2abe04a0e030e010e0d08e4ce2a00e2303ee12e0f9f2256e175e1267f7e10f9f0f9f1e1078f06ee11e35e1361e316e22e6f0e12d9f3e121211078f3e25e10e343232a0e33e1713115e233166133d1d9192212f8f312f7f633d11d6116222e15e078f5ad0e078f225a19911660e172711311724d1132eaf221266f22def112d0f113311e078f1210e319e2036e19931e10e33e142ecf314078f07,0xd77d00e700a352f00a033df0a001e730add10a1d337f0a0e70704b04b04b3e04b4b0040a30ff7702f6f02a1f026ff00248f0030a00033fd3e006ee038f001e80e0d77d7d05e7351f33cf1e0443d11336f7732bf707031ef74b0404730ff0e702cbf2aaf279f278f6622df3d346422df41f4f1cef9e038f04e31e035e0325f7001e301e31e02e80d71e3113e0440e0272f3e8004e30700a0e30e04e37332ff7070324f73a0e0401e301e3277f22cf0e3463341f3f1cdf9e0c7f0e1212dd2e0dd015e0323f31df0e00e30e0330022bf1e04e80dd1e0771e0377006df3e0440e0d3e804e1dca0e1d310ca00a101e93e101e3111eca0e12e0e9fcaca1dca1e1771e1d31773110006df14004430e14110e0e9f12e0771e0dca007300d36e13e00e10e02e11e040e30e0d1e041e11e06e80e06ad121dd2ddddd4ad00a0dd0a0110ddd77277ddd23773001132ef32af010322f31cf1009904040e303033276f122af229f164d4dd641f2f1ccf8e06df2add1e06dfba77d070d0ba0d30ef7799baba1e046eac001e9b44771eba5e040eac00e4ba2e7d2e7d700e700d2e7090d730ef3e74662caf42a7f64275f0e0228f408eeac1e41e71e92e04d001f1f40eac01eba6e0440044004400443e006ee4ac779b1eba1e041e09e41eba00e1ae06e42eac8e91e0440e00e40040404040e047472e90441f1f441caf0e46eac4e499114e043001,0xd7727d772e070033ef2e031ff700e21e02abf27af3e04e80038f703440d113e0440e0272f3e80]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1506 [0x244a2f753101d24653101d0247531fee246aad531026aad531024753102d9653102d9471953102ab40853103d024753170ab47295302ab475302ab45b796e531024749530a102408530a106240822d530a10240819530a102408530a10246b08530a199024081a530a102408530a1702408b5e5310247531024da2f794d5310247490953102408095310624081909531024080953199024081a0953124709531724709531702408531b6d024709531b6d0240861e5310247531024eb709531024eb08f4e53102475310ed0247f5d5310247539ae1024749b2d53102408b2d53106240853106fe2475310247a2f7531021d46531021d2475310282f46495310dc24085310dc62408e7d53102475310c62f2475310d9d2475317dc247b1d510246b1d5310247552d102464953581024085358106240819535810240853581990240853581702408e5e5310247531024ca2f7fc5310247492a5310272a5310627192a531024082a5310246b081a2a531024082a5317024082a5310245b081c2a53102408092a531024082a5310dc240856dd310247542d3102472a542d31024082a5310afe240853149d02472a53149d024089a5310624089a53199024089a5317024089a2a51024753104c4653104c2475310e72f4653117d024740d531024180853106a24753106a2418085a5310241808495310218753106218753106241808,0x5310245a2f75313ce024753e8d10247f1e53102475310290e4765e53102477cd53102475a53170474953170240853170647531706240819531702408531799024087a53102477a53170240843d531024743d531702408531024fb75317024fb08531e1d0247531e1d702408f5d5317024088c53170240853103b247531703b240853e2d17024082c5317024084a531702408531098247531709824085b8d317024083100824631700824719b0d53102408b0d53170240853abe10247535be1024753dae102472949531027295310627295310624082922d53102408295319902408291a531024082953170240829b0d53024753100ad24753111d024753102ad24753106245b08531dee0247531990245b0853170245b08b0d530245b7d6e5310247495330d10275330d10627195330d1024085330d10246b081a5330d1024085330d17024085330d0245b7ebd531024758d5310247e5d5102465170d02463160d0246491c531024081c531062408191c531024081c53199024088a1c5310471c53170471c531702408531fdd024771e53102475310248a2f745e5310247538be10247539dd10247197c531024087c5310246b087c530245b753102582f47531]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 923) (nx := stop_x_7) (dH stop_P 868 7551 [0xe04e82add0e8006df0376f106a6a13e0373f20e04dd4e03e809e39e49e2a1e46e3d2e33e42a3e303ee430af344171302f070d010d4e4dce42aff05ee2a4e40e170e1302f0e170e131440e20300e100d100e100373f101ee4d102ee42aff14e41e113ee2a5e41e307031e6a9e40bee2a4e41171d077e070e030e010e0d008ee41eee2a05e41e72e1730e1363f7735af1346fba73e10e31e1330eca0e12e0ebfcaca103ef711c310e41e1d0014004430e14110e0ebf110e7331e14233773e234df11345f202d202337f23772e102119911922137712f2f10e32a3f110e3117bd7bca4caca222e102ee03ef225a19911caca1e15e70eca4e141c3ca77272359fca344f0ca0336f32df7977321f7104040e3131632adf360e342aef1eca231f1f8fca9e03ef0e1773e30e1272360f1343fba73e10e31e1330eca0e12e0eafcaca1d711c30e1d0014004430e14110e0eaf1717e7354f11342f2e7328f7112e91910e310e31127df616230f111f7f11d1f1106ee073f141e71e11c5e73148e7110e71caca0e1773362f77358f353f34cf11341f33ff3dd332cf9177327f320f3e13d1d9191910e32f7f1312acf32a2f1134d11dca1127cfca1ca22ff111f6f11d0f11be1c5adce1c1e1772e311e730e12e327235ff37733340f0d03330f7ba77326f7137710434d303e313162e34342aef36427bf22ef1f5f1cff6e1c332a32ad31e1c,0x25a19911caca15e31e145e310e3111c331e0ecf2e300300300e374e2003aa0037383aa3003e340044722a2a722a1e0330100d00e31e03ae0388002a30df04e36e030e80e314e032e83e3388f037e030e83e33e05e80331e0d302e3d3304e30011009204043030e12462231b1b22a22ad2132f2a3e3387f234a4a033385f21e3d21e3100106df30e132f344e36e01e403e40e3a002a444e31e02e4353aa311004000e434e11e02e430e145f3101042e04e1010110e00e15e90e00e4312f444e91e02e4312f0e109f83300d7022112e01e40e109f0331e0daa1e09e22e02e424d01e40e8002a3e2d223e03031e02e421e800ee312e92210e312edf0e30eca222e1ae300e3385f31100e31e170e31104ee087f2e32a3e322033d030d20aa0303021e0337af0311faa2233026bf0024af3e033721e0d21e3d20e3421e04aa007aa068f20008ee051f2884e3030627e34003eaa222a6e3033aaaa003311faa31e83aace35e035e8002a3e3051f0303e32e030e82e35e04e45eba7e04e46e02e4310f07ee4ae0bef2e02a040e03e47e32e044000e434e43a002a403e31e00e41e00e4310f0eaa3aa6e31381f0d032e14030331e1332e14d31427ef0e10e5a332a32ad30e5a11c31302f11330e136ff31374f221e13e5a133003e3030e033000e300335e04e8030379f300e33e0355f31e03e801d0100377300114e0432e10112e04dd1,0x4e90e22e92020d29039df9922399f2111ff11ff292828d20e11ff2257722d202203e207700299021e00e71e96e010af1e722992e82c001e81e0d2121772320e0772420e00e700e7d2002e10af28803ee303e3007303e303e3004300e31e07e300d37e0ce0b2f33e83a001e899221d23272723203ee4a14ee97e08e0d0f2e93e86e9221d2e2000e103e20e01106ee91e104a0100398f3e92e001ee08ff8d08ff81001e80badbad5e4a040404041e02e11efbaba2e840040d0d1e95e01e81e903ee038af0e0313f1e900ebade007ee82e070e035e9de04e80e02a01d1d2e4a010d4a5e41e00bee2a6e41e13a0e12213772e1ba5e15e50e13a3a0a000a4e10020033e100e583a3a2e13a1394f00a03a2e1403a0e12213772e1330e1403a0e14ba7e10d3a2e15e58d3a4e510e03a4e070e0303025e011df11df2c00a00800d110a3a3a4021e044033e04071e00e11df83a3a000e0c113a03a2e043a5e070e0303022e0771e0338e02e11cf3a3a03a0081d01003a8c8c3a00112e01e13e010100e100e1ba1e00e10e00e19e05e58d0a581010011e317ee05e39e01e300e10aee02e11bf0e01e12e0d2e72fee0178f2e02a1e72e58e02e115ee04e521e11e06e100110e046e001ee100110e01e32e9222e16222e12e0d9f224c199116617e310e3117331e0d9f00ee34ae31138ffbe3192212f8f4e340e311ca222e10ecf6e30e0ecf2,0xe106a6a9904a4a010e01053e9d00a00a0e010e0d0ad0a0011000e4a1e040aae007df90a000a0a04cf0a8d0a0e07df0303b4f03b2f206a6a1001e11e06a6a7e00e07df03e30d02ee3430e03e303e33e04302e30316f2e32e0334300d3d33e00aee04cf0e9005e903ee0d0b000e04cf0b0b0e00b0b0e02330e070b4e00b00b01e713ee01e71e99e070e90e0100ee02e121f3e012e7d2e7d700e70041e70d7090d00e7004702e71e91e0d2e70038cf1e71e96e003ee07cf0b000b0666e93e099de007cf0b0b80b030e0b6e96e00b00b01e313ee05e39e01e30e0100ee02e120f006e29910d2327272320e0421e041aee93e0ae0bff2e92a5e901e213ee00e111f221129e030e071e9de02a2a1e0d111f5e903ee030e071e900e119ee004ee088f4e01e21222e1550e213aaf11331e23e11e56e24e100e520e17223130de22e14020227e10d21055212828d251e213a9f11330e1330e10d2100e23e11e5101ee303e3007300e315ee47e0ce0b3f33e84e42e177211d2e20772003202203e216ee46e06e0daf1e722112e84e411d1d5e4a04ee46e00e147f55112e84e40e1d0e1d0e170e13105ee4a11bee43e000ee52e13e84e401e35e4a02ee46e00e146f36a112e84e401e2370e235e2111e90e20e939ef992239af210e10bf2251e232302200373e24e900e10bf6e233a5f0e230e232213a1f22330d2202031e23a0f3e21e1042,0x2e11e007ee1de036631e16e053e070e0304e4be0034f5e00e148f0e02a01e30e12e31775e25e10e51996e20e100e31e1001e33e10323ae2036e199300e311931e1330e1993142e27e10d32e16e5d353199131e04e33e0331e00e10cf20e3113e00e41e0921e040e0d0e00e10cf3300303307e23220602e122f4e23340044227229222e2c2028c252210100d221e033e03009223e042e233e0335e04e0faf9e2303300408e20e343493ae4b06e0def210e0110e01e210e9010e01e14e00e51991e2010e040099000e401e915e00e57e23008e199201e2100e921090112e0992ce16e5d2521991be30dee46e0b8f2255e48e3d0e300e3de42e0b8f0e344be93077202d6e2ce40e30dee400ee0a6f2255e45e22e9206ee46e00e0edf221120a0054e40327271e92111e000ee4002e0edf1e9113cef991122e90e0ddf93390e792211213e910e0ddf1e93cef0a000a4e900e0ddf800379239300213cef2e9d993c4f93bff00a00a1104d0e90427e90dd904e0bbf8dd0e0bbf933973b6f7922112330e90dd933013e910e0bbf900e0a00a1e00e0dcf03bbf300e7022336e00e0dcf0e0d110e0a4026e00e0dcf80e040740201e0a0e00a00d110e0a2e040a8e06e0caf033003b5f7022330e0331e040a7e00e0caf01e903ee06e0dbfbe00e16e00e86e0901ee01e91d9d0ad0a1e01010110110d00ee92e09e07df5d0e07df02ee9100,0x7ee05e39e01e37e0fc0e042e0d2e02a2a1e0d179f1e01e11e02e1de011003e10e0410ee03e521e11e02e11e08e11e000ee100110e02e405ee031bf0e102ee02e51e16e01e14e03001e32e2c0eef0eef1e3003ebf0a34a4a0332306600e0eef3003e340040caca00e0eef50e3737d320e30310100d031e032e030e0333e0138f005d032e05e3003eaf033e031e00e138f349e31e05e3ae42e0ae0c0f0052e91fee3d304e30e4335e43317ee402ee097f2255e400ee3077308e31fee404ee089f55e42e3dd31e6a0dee48e04af55e42e30d0ad0335e6a3370a70b335e6a22ee43e004ee04af0b554e401e35e4a02ee46e00e149f36a112e84e401e6a1e10e01e16e0ce059f02e30071001073037375e3077304e30011003e11e031e732e16e0ae059f00510010660ae30e0773111e0110770e3033770e32a2e30d036a6a103ddf6a03d7f1d02e11e03d0dd1e13e01faf001bdf0035f035f5d00ee035f002ee3003dff300e300d302e3103dcf3003d7f313303e311fc3003e11e03300319f2e34300d3d32e13e01f9f001bcf02e035f2e32a32a3d302ee035f007300d1e30e033e030e00e34e00e10df00800d023e07073e35e00e10df51e32e013e070e030e040e04a23ee0ce0b4f2e02abe0ddbe03dd30d011003d6f1aee001ee091f5d091f54e02e10dde34e10d18e42e0de50e4003e104ee43e0fc05e35e03e3441cee09e34e,0xf110e56e33e55e1402f553e10e3001e304e20031eaa340bf30407f363373044f38401f317af3003e340041e072027270310100d00e31e032e03300d04e32e039e0406f300167f0053838400f3167f30e10e0112e02e140ff010e01e15e0405f100e518183fff551e3013e00e41e0d15e00e5011d3104e3002e32e1040400410f116a6a0e140ef214a4a01140cf20e14d2ce140af10404f116e5d2521fb183fef55147e31e05e3d76e30cee40ae0c1f0056e407e31e1d109ee4de55e40e30e103e100e140cf1be401e50e12a3e322033d010d204ee46e00e0eff221120a0054e4033721e0d21e1d200ee4002e0eff2551e30d03010d5e41e09e2a06ee411d31d33dd3d11d0dee48e0d1f54e411d31d33dd3d11d30adf0adf2e5d5d515ee43e25e1551e316e24e1216e20e100e31e1032320e33e10be2036e14036e10d3105e5d352e30e131e14030e1403e24e12120e030030e00fbf0fbf2e28e00e0fbf4e2335e00fbf0fbf250e01221220e0331e03e30338e02e124f3e32e0331e0136e08800c04ee04e531e06e103ee05e1001ee16e2119e0d07ee09e094f5d094f25e03f6f00ee04a4a7e01e094f02e2011002e23000e1005e1ce07e5d25210100e10e010e0110e00e10e05e10107e30e10d107e1d10e019ee107ee57e101e3ce0307ee00e7221128e0110e904ee02e123f2e0ce100e100d0e2031aee12e007ee54e101e31,0xae0ac5e033e00e302ee009ee06cf0e006ee19e56e13e71e108e702ee13e53e16a3e72e1431f13dd37e1ddde1d3e1ae5d3e5be19ae13e50e176e37731430f0d0337e14d38e10d3107e5d35332e1931428f223e11e510e33e0330e00e3113e0440e0d0e00e10ef0e01e31e0331e00e10ef8420f072e303e3733000e3040330602e0f1f3001e30a007003e4b00e0f1f80e11e01e12e055377010e040e0d4e00e5002e1427f010e01e10e01e510e0404d03e1dd101103773000e32e13d6f4e14dd4e105e5dd5500429f116a6a0e1426f0a14a4a011424f20e14dd6e11e519e34e42e06e0e0f0050e4003ee30003ee4411f344173e100e131441e231e1d102e1424f7e13e41e10dee409ee56e171d00e700ad010d0a001e730ad0b1e1d0a1cee43e002ee099f0b554e4110e7331e14233000e203991041ff209920041bf2011011000e30110e311fc08ee97e002ee098f0054e90e15e30e12e32723a341ef0d01e311e30439e933030d3904e0f0f33052f35d30f0f39773a077e040e030e010e041bf21ee0ae0c2f2e02a7e02e31e03300d04e3031e00e3ce06e0dff3116a0100d0e9d2e0100d0d3e0d02377300111e030033e04dce08e0b7f5dd0b7f507e311ee05e34e03e407ee904ee00e700ee03a3a773a1e91e0ce45e903ee00e14af0e02a01aee1409f117e55e1403f553e14e31000ee32e1414fbe302ee16a38e16e3de1408,0xe544af2521fb18d558e2001100920100e1478f20262f260e8a20a2cb28447f8a8a1e230e00e10e0d120d0216c2fb822d8a221d0100daaaad00116e0335f1001100d24e04e82a446f445f82a30d1e10010e01006c6c1e03e80d161dd36767636001e14aca060d0106c2e1006a2baf6a2b4f0102e1001100111e06380f0334f602e8f0e1299f0262fcb625ff0100233f100200f01d5f00ae6c63e81001e80dd3d338f3011201101e106ad6ad66d002e10e010199010137ff333f220e0a1237f0a1262f26046cf201fff1d4f8e6c8444f443f6c87e20011be0d200e20220f10294f00cb21e04e822a22a442f282a0fb88d880ddaddadddddd3b0efb3bd3bd3bdada0efbda0efb441f42df419f412f3f7fdada3d1fdddd3bcf3b3b393f38ef37ef332f30bf2f9fdada298fdddd27ff3b3b232f215f1fef1d3f1bffd0e2d228ad23b20efb2e23b20eda3b2fb20afbfb0ad2d2d2d23b3b21efbdada2242cf418f23f8f2da3d8fda28add8a3c0f0a239ff20ad2ddddd2237df331f22dada28add8a0a258f22236f0ad2ddddd2214f1fdf1d2f1bef0e0334e0372e37e08808c0e03e35e02727416f223304e3000e302ee023552058f25d2133f20e30e014e043ff21e0d27e00e133fce30110110110111e0ae31e043ff09ee92e30000ee0a8f2e32a1e901e31e0304ee070e040e010e0d13ee000ee0a7f2e02a2e01e35e000ee41e900e1,0x3dde33bef223a5e3280f22234f3a202f1d7f3a05ee031f8e36a0e300e340e300e300e3d0e32e031f2e3d2e20e34a1f22334e233c3f223a486f22239f247af46ef25e031f455f2031f20e36a33100e2001723100103d00e031f32e76e20e7223320a220a0e7223326220a6aa6aa00ee049f8aaa66aa772030f720e3470207420772d7022a2a0e72d049f772a4e2d2275e23dbf0a228c485f220a2aa625e049f8a8a454f8a8a0e2d223e3100102d0fb822d8a221e73302334a74a4e7d2e3026a0e722d2e202e741e7223323bdf228cd2e701e722332622aa6aa6aa07eeccaa66aa226a21014a1e2d9e21e3722495f1e233010223daf3c2f228c484f220338f22238f2aa629ecc453f2cc201ee303bf7e30a220a334343d308e30a220a334303d3d303a3a201f1d6f3a4e062f2e30a220a332a32a3d38e062f8a0e24e3d1e21e3d33d2370e230a223a483f20d31d30220a2479f46df23d30d3d05e062f8a8a452f8a8a23fb38d8a8a8e200111e048af27e0229552111f2544ff8a8a1e203b2f202e14e0fb800d8a001d01103a8c8c3a000e141af3f9f1e13c1f0a0e1d29e16e544ef44df5531d14a0e11e06a6a109011003e11e511e90070e035e901ee042ff6e913ee06e066f2e02a2e06e9d0d030e010e02010e01e90e0dddd002e142ef004e95e0482f2ae08e066f544cf44bf066f57e2006e14d200e210e0921007e1d10d116,0x30e174e11e0cb10e003ee10268f9e104ee08af3e106e303e301103e11e030e731e16e030e70e3112e81001e80ae30e0773111e0110770e3033770e32a01ee302ee4a30110110011003e11e0330348f1e300d32e16e08e0d2f1e3112e81001e82e11e03e104e105ee04e531e11e010e04e10011003e17e0ae10011002e106ee0347f3e16e008ee81e070e031e10e04de04e80e02a00e23372722e3191991921219131343f1282f12211267f21476f472f2e1ae065f546af458f7e065f15c6a2201021d6a210103e11e065f53e23e3772e20e12239221913342f11216114bf14bf23552046f25469f214bf2115c2e3030e20e3001e37231001023032326a6a1e2303d2d0234a5f372749af2303724ad4a22e3431f430f41ef414f303dddd0d33c4f3bff23a0f2394f248bf488f238ff3381f341f340f33dddd3281f259f2223af235f266f247bf475f471f2216f203f1d8f1c2f7e5cddae5c468f457f8e5c6a7e22e30493f224a302e349df2e23307224a220e30e1223320d31d301922191333ff23323d30d3d0e121474f15c5c23323fb38d35c0e521c25467f25c0e2300303304a7f22772230033000a202c0220a2062e8a20a2044f28462f8a8a2004a0f226a6a0e25e36a22722100100a2020a282e300330e0494f336a6a1e22e349cf223001e317226a220e3000a2010103a0220a30d220473f7e8a22042f28461f8a8a24e,0xe14a01ee307730330e77e31101e3133112e922131e71e30e732e16222e102ee09af22519911662e11e02e10011003e10e043e06e10dee07e531e11e011e0ce1d0e2039e11e0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 607 [0x531ced02475314ce0247537dd10247495a53104753189d02475312ce0247531ae1024753199d024785e53102479cd5310247531064d7d7495310647595310247595310624085310626c408b8530246b85306247b85310624085302c84653062c84753102c847531062c8408c9510246c95106247c9531062408510238465106238475310238475310623840831022846310622847531fde02475318ce0247539e102465f0d1024653f0d10247195a53102408195310624081922d5312475310ca247195310ca24081953102f72f4081953fbe102408531edd024719531edd02408195d9e31024085386d10247195386d10240823e5310465310a9465310a92475a5310246b0853106246b0875e531024788d531024753199246b7a0d53102471953199247195319902408b3e53199024085310dfd247531990dfd2408a3e5319902408531080d24753199080d2408491a531024081a53106240853100fe2475310245ad75311ed024753d2d102478a5310647198a531024085310257d47]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 923) (nx := stop_x_7) (dH stop_P 1216 3295 [0x67e8a304e2007072027280e303e32c2e30a0a335e4b02e0f2f6e30a007003e4b00e0f2f81e30040e035e904ee0300314ee06e09bf2e02aae07e33e03e340301e36e0336e06e09bf0e3003e3030e02e300334e04e804e32e0033f31e03e801e31e046332faf61e3dca06030304a8f007600038f35bf06030304b0046004b4b1e030e63661e300e326af0e023bf00207f01daf000cee033f08e300700a3e30e06303a03a04b02e31e0a0e30330206f1d9f6e033f38a8a5e211923354f11125f125f550e3772e20e199116610e125f24e3000e21001023032320e3721e30be20d220303110d310301923353f233030d3d0e110ff10ff233838d310ff0e51e34c8f2235c220e3030030f223300e1991124c6f10e10ff200ee38e4a3007308e3004300e31e07e300d37e0ce0b5f33e83a001e81e0177233030f0e733d307721e302203e200e70040e70303021e0d2e701e722336e06e0e1f1e722332e88c001e801e99e070e035e97e0433f6e913ee004ee08bf5e01161d03ee030e070e0cb0e040e00e4a02ee034ef002e9fbe013ee8007e300e314e31d3031922133134cf4e31284f222e11e07ef3e3d3be07ef16e35c5e314bff111e07ef2e30033033008a8a234c2f33775e20030320232300d224e3100100a2020a280e372203bf2204ee3d3e303bf305e313e31103112e922133134af1e34311d3d33e1283f222e10eee04df1,0x23302c026620604e030f20e722372212e27272727272701ee20302c6330230e14cf3382322030f2231e7223317211721272700ee20031eaa20602e126f5e2770204421e072027271e27e070e045e97e071aee0ae0c3f2e02a6e000ee28e028c8c0085e242201e7021e02727ae2335e05e86e20e077021e0068f228822a9e207020ca021e042721e02fdf21212d2321e0051f2421e04aa21e72206026ef0e023df2e00e704ee068f22e8000ee200aa1e2772aaaa2286e20071e01e7022728070301011e03776e03772e81001e800e314a005e11e514d7f774baf5e4a070417f0d0d1e0391f770d0d6e03e03df8d4e03df001e804d7f30e734baf0e30e723305ee4a20703003f0f3003d2f2004d00421e037702fcf2002bff3002fbf200dd7e0de03df88dd6e03df001e8022e31dbe29221ca22123139f22523d4e20030b00306600e139f222e314baf22e3dde2039221730d30b03034d1f22137233030d360168f22537233838d3168f31e96e070fee0ae09ef6e0400e71e90e0105ee02e09ef0e0ca77d04ee00e7ae008ee81e070e040e010e02fbfde04e80e02a05e72e3d76e31e09e31e08e31e02e88e33a3a001e80be3494f6e33c5f220c5e3285f2223cf0c208f1dbf0c05ee06afae300e370e300e340e32faf0e3030e06af0e32a13ee36aa6aa00ee0a9f3aaa66aa772e343be73307301e302e30a0a220a02c036220a30,0x1199112e919133383f12aef62e32ecf10e3129df128df625cf1250f6244f1219f1210f11e0f11c8f10eee7b2e11c3ca1e311762e31e10e32288f2d34b1f3dd31191913d31d392e3368f3ca0e3304f365e3d3133128cf22243f3a20ff1dff3a7e7b35a4eef32e7b1a3032f032f3e3d032f032f34e8f4d2f3dddd4caf4c4f334b0f4a9f3435f421f3dddd3faf333d4f3caf3aff3a6f396f3382f364f3dddd301f3329cf28bf25bf24ff240f218f20ef1def1c6f33032f032f7e3d4e31c1c2e35e1a1e34aff0e3d3d1e3439f0e31a1a3ad3a3e3d3d3d3d0e33c9f223a0e3367f31a1add1a303f4e3d3d3d3d0e328af2223ff3a20df1ddf3a7e30ae37e4a2e302e32e00e30045e32e02fff2e33e0ce0b6f2e32a30c001e801e37e040e035e9ae0300314ee004ee08cf6e01e35e4a5e41e00bee2a4e401e35e4a0434f030303d3f1e030272f0d336e0ae0c4f001e801e303ee030e040e02fff0e0102ee030e0272f0e0300f00e3de012ee80e08e2337232e20032c00306600e14df0e21e31722331721172127274d5f01ee203730d32cd30337233d30d36337233030f38d317bf0e21e317224d6f223317211721272702ee32e05e33a001e8003ee3000ee7284d0f37330e71e30e7233773e24c3f334a0f20203bf22e37722332024d0d423c6f22395f37732fef232c1f322fdf20ddd02286f2223ef217f20af1dcf1c5f0fee030fde,0x338384f9f1a1a3e34ecf4d4f34cdf114aef8e418e040f506ee4102ee3114b9f0e3d3d2e3136bf31307f4e34311515f350bf311290f221ce040f3534f7f38e040f131333e1fc352cf3d221e11e515e314b8f3d0b330e17e3152cf31e13cdf226e1514f32e16e54f6f32e5130e134e1031d223e11e51043cf437f03e8f2e31e904ebf032e04c5f304b7f4adf30365f3e9332e002eefc0343bf01ee3452cf1e33e2923a1e34b6f0e3d303e336af32e9306f4e352af303513f350af0e328ff22904eefc34f5f38efc90e11e06a3ae904ee043cf437f1e039e914ee00aeefc1e02e19e31e10e32923a34b5f0d03343bf319e30d313399223a4e933030512f33e97efc354f4f3fc3a3a993a1e304eaf030104acf0102e11e09e2a0aee4002ee3114b4f0e3d301e317e34311d3031192214e0f3f4e32a32a34f1f30f3f331a1a225a1991331369f31d0e3117b3509f3d221e11e5a15e314b3f0d033e10300e311369f311305f114e31509f30e1028ef221e11e5a332a32a4f0f32e5a133111c311302f11330e17b31d221e13e5a13383f2aef3e3d3370f34e9f4d3f3dddd4ccf334abf3436f422f3dddd3fbf333d5f3ccf3b0f3a7f397f03ee7b0e3368f7e3d4e34509f1e33e2d2d1e34b2f0e3d3d1e343af1e3d3ad3a3e3d3d3d3d0e33cbf223a04ee7b34eff38e7b3a1e1463e311761103efca36630d289f606dd4cbf114aaf319199,0x11292f0a11d23e10eee04ef2e18e011007e17e04e10bee07e531e11e011e0de133663de130e148e1292f0e102e1d2e140e138e1293fbe104ee08df1e151e14e3192212e6222e12e1a2251991166106ee38e7331e71e3538f14ee377e30a220a331308e30a220a3303d300c0c212f1e2f0c0cee057f8a1e37e06ace35e00e307e311ee0ae0c5f2e02a6e000ee312e919101ee300e3d31100e319e316162e177300ee0aaf2e32a316616a331537f330e70e20e122330e7233021e14a21e37713e91921021199113772e10a12211291f211dd3e10cee056f2e11e03e1001e109ee037731e11e06e10011003e17e0ae10011003e1536f11e2300ee10e7de16e0cbf2257e170e138e100e1291f9e10e0cbf0e12a10e3d5e311d05ee319221d3e30e74e316222e117cf3e30e73e30e1a225199116618e3777e33cef223a30e75e3622aa6aa63a30e73e36e0e2f3aaa66aa0e341e38e7331e76e30e2334cef233493f23438f423f223320a220a3384f366f223320a220a21af211f1e1f1c9f06ee03bf8a33720233030f21e3720e31200a0210a02289f0ad200a2e03bf22a0a9e34bcf2230e20e343ef33533f3530f52ef352df3336df23352bf3527f519f350df33e03bf38a4faf1a1a6e317220223319211288f211a1a259e314baf20e303bf26e34bbf2200e20e343df392210532f30b0303336cfd221233030518f350cf1e1a2252,0x2e30e23220e12233720233021e14a21e31913e91921991102113136ef2e10a122]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 434 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 320 [0x5a5310247495310247531024d7d75310624722d53102471953102475310246b75319902471a53102478a531024753102a0e4753170247b0d53102472953102475310245b75330d102471c53102477c531024753102ab47530a10247095310247b2d53102475310dc2475358102472a53102479a53102475310241875f4d31024769531024781d5310247531023a4759c310247685310247a1d531024753108b2475a8310247aa5310247e85310247531b902475e9310247]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 434) (nx := stop_x_8) (dH stop_P 420 2321 [0xd0e4d14ad4a11f1fdd4d41b3f1ddd1440e6a5e054f1e6a8bd8b31e6ace4d446abe49e0a1f5e4dd1e4dd2e6a44d0e44abe42e0a1f2e6ad0e6ad2e6ad6a4433dd3d6a4a2e6ad6ad2e6aba4ba4d2e6a43eba4ba43d4dd46a054f3e6a441faf41ddf2e40aee05ef46ad6ad8bd8bd8b6a8bd01ee40e6a7e4d0e4d0e4054f44d0e44abe408ee06ff0e4dddd4ad4ad4ad4ad0404040404a4a4dd4dd4d4d44a40e4a441cbf0e41a9f404eedc4d8bddd8bddd8b6ad6a8bdd2e41b2f0d8b440e4a5edc1d1d5e4ad4a03ee44a7e45e0b9f1e4a5e4d0e4d0e4d0e46a1e4aae42e0b9f0e4dddd4a4ad0e4ad0e4a6a0e4ad6e4a440d5f0d5f40d5f40d5f40d5f4d2e4a41e4a4d4d4d4d44adc3e4a3e40aee05df41d1d8bd8bdd8b18bddce4d5e40e4a5e4d0e4d0e4d0e46a0e4dcae403ee080f1e4050f4050f4d4080f0e40f5fd0f5fd0d0d00f5f0f5fd03ee4d9e49e09ff5e4d0e4d0e4d0e46a0e4d0e44a6e42e09ff0e4badbad8bd8bd8bba8bdd5e4d3e40eabd8e43eab05ee05cfababd0eabd0eabd0eab6a0eabd0eab4a1e42eab2e05cfababbabadbad0d5fd0d5fd0d5fba0d5fdd0e4d0e4d0e46a0e4d0e44a03ee4abd6e4ab2e053fabab053fabab0bee050f4ab0f5fd0f5fd8bd8bd8b0f5f8bdd5e053fd3e053f5eabd2eab2e053fababd0eabd0eabd0eab6a0eabd0eab4a1e053f2eab01ee092f3eab075fab075fabdab092fab075f8b,0xd1e4d4ace42e0a2f2e6add1e6add3e6a4433d034a2e6ad2e6ad6abad4dba46a067f3e6a4baba4ba434246f4d2e6a41e6a1e0441c0f441aaf40aee063f46ad6adddddd6a6ad3e40e6a3e4d0e4d0e4067f44d0e44a0dee404ee081f4e4badbad4ad4add4aba4addba4ba40eba44a40e4a4426ef4245f99baba004a4a2e404ee055f4dddbadddbadba6aba6abadba0e40e4a441b2fbad9443e055fdcba1d1d5e4a5e44a05ee45e0baf1e4a5e4d0e4d0e4dd1e4d6a2e4aae42e0baf0e4badbad4a4ad0e4ad0e4a6a0e4ad6e4ad4a0e4ba4ba40eba44a055f3e4a4426df4244f99baba4d4ad2e4ad4a41e4a2e40aee060f41d1d4ad4ad4a14ad7e40e4a44d0e4d0e4d0e46a0e4055f0cee406ee079f4e43d33d33dd3d33d34d4d334d4d4263f44243f242f44232f3341fff41e0f2e402ee05af1e4d36a36a322cf3dd4a34ad1f5f3441b5f3dd44048f243f242f3e05afdc3171d8b78bd8b18bd9e4d6e4212f441fef8e401ee077f1e4048f44dd1e4d6a1e4d0e44abe42e077f3e46ad22ff76a7dddd77dd4ad1f8f74a7ddd77ddddddddd441b4f7dd44d774d4d4d4d4243f05af242fdd4423ff44231f221f4211f210f41fdf1fcf41dff1d5f441bff41b1f440cee048f41e38bd8b38b18bdde4dbe405af44d0e46a0e4d0e44abe408ee070f0e4d6ad6addddddd6a6ad94942e9494d4d46a40e6a441fbf41def2e402ee054f4d1ddd1d,0xd0e4ad0e4afb4a4a0e6a40e4ad0e4a40e4ad0e4a2e05bf0e4a1e6ad6a4ad4a36a4a2e6aba1ba32c4f0e6a0eba4a4a131251f31e6a201f4a4a2e104ee069f1d0e6ad3e6afb6a6a40e6ad0e6a40e6ad0e6a2e069f0e6a4a4ad0e4ad4e6a4e4a3e6a4a4aba1ba3d2e4a42e6a1e4a30250f3d2e4a41e6a6e00aee064f0d6ad6add4ad4ad4a4a0e6a4a4adddddddd0e4a0e6a2e9f2dff2d7f2cff2c3f2c2f6a2adf6a2a2f299f298f4a282f4a27af290fd4ddd4d271f264f24ff240f233f6a6a20bf200f1ecf4a4a1d7f1d6f1f1fd4ddd4d1ccf1c2f1b6f1acf05eefbdd9efb2e3d030babad2def442d6fba442eba4ba434248f99baba1e0441c1f441abf402ee058f1e4dba6aba6aba2befbad04aba4a0292fba052f2d6fba441b5fbad0443e058fdcba1d71ddd77dd11dd6e42acf05ee49e0a4f5e4052f44d0e46a0e4d0e44abe42e0a4f3e46aba2c0fba6abadbaba7bad4a0295fba4abad0070d0babad2d6f058fbadba442cef44ba2b9f42abf0eba4ba4d0441b4fba44270f7799baba1e02e40aee052f43d33d33dd3d33d1e4d7e4058f44d0e46a0e4d0e44a09ee4d0e4d2e49e0adf3e4dc4dc4d40adf4e46ad6ad0d0d0d6a6addba4ba46a40e6a4baba4ba426ff4247f116a6a1e02e402ee067f4d1dbad1dba0e4d14aba4a1290fba0e6a441b3fbad1442e067f1dcba2e3dd31e6a0e4d446a0bee49e0a2f5e4d0e4d1e6a44d,0xf05ee046f0e6a032f34af3d34a74a32fcf7432c0f7d3474322ff7d3472e046f3dc76a046f5e6a34bf6a6a4a2e6ad6a37731e6ad2e6a4baba1ba32eba1ba1d2e6a46a37731e6a205f11e6f2e10aee061f16a6a34af3d2e6a046fd33330f321f3313f30ef6a6a302f301f4a3dd4ad2f8f332e4f2e3f2daf2d3f32c7f6a6a2a8f2bef3dd4ddddd4329df28df286f27df275f3266f259f258f323af239f6a219f6a20ef22cf3dd4ddddd43204f1edf1e5f1dbf1cff1c5f1b9f1aff01ee032fddde032f1e332ff7e4a02e2f030302a7f1e4a30254f0238f336e002ee074f0042f4a4ad0e4a6a3e4a40e4ad0e4ad41e4add1e4a2e074f0e4ad77dd1e4a31cf31bf4a30df4a300f2eaf772d2f2c6f2bbf2aff2a6f29cf4a4a27cf274f77241f237f222f218f20df203f4a4a1daf1cef1c4f1b8f1aef05ee044f0e4add6a76ad2fcf7042f31cf31bf4d295f7dd474d1f8f7dd473e044fdc74a044f4ad4a6a2e4ad4ad4ad77d4e4a31ef3e4ad2e4a400702d1f02baf02a5f1e4ad2e4a44a273f770236f0217f6e00aee05ff01e34a4a31cf31bfd0e4a34a2fff0e4ad36a36a32f8f3044fdd32e1f2d8f32c5f332a4f29bf4a4a27bf292f34ddd433265f253f3235f3320cf202f4a4a1d9f1f5f34ddd431cdf1c3f1b7f1adf0dee042f6ad6ad1e4a6a3e4a02e0f02d0f06a6a2a3f29af2e4a272f0252f0234f6a6a01e4a1d8f2e004ee05bf,0x352f2e6a33331f322f31e6a304f6a31ba32eba1ba13125bf323cf2e6a207f11e8f2e104ee06bf1032f2e6ad0e6a4a0e6a40e6ad0e6a40e6ad0e6a2e06bf0e6ad1e6a34af33773314f6a6a303f32e5f772d4f32c8f6a6a2a9f29ef28ef287f27ef276f3725af7323bf6a6a20ff206f1eef1e7f1dcf1d0f1c6fec1b0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 40 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x5310246]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 40) (nx := stop_x_9) (dH stop_P 420 42 [0xdddddddddddddddddddddddddddddddddddddddd03ee075f]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 72043278709220074
def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [7, 12]⟩, ⟨.and, [3, 11]⟩, ⟨.not, [14]⟩, ⟨.and, [10, 15]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 11) (p2 := 15) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129462__k13

theorem PEqualNP.Outside.V_meta_129462__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72043278709220074 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72043278709220074 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129462__k13.upper, PEqualNP.Outside.V_meta_129462__k13.lower⟩
