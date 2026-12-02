import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

-- Adapted from open-goat/pequalnp-proofs PR 142829 by davidmacro (Apache-2.0).
namespace PEqualNP.Outside.V_meta_129296__k13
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
def WT : Nat := 0xffffffff8080aaaaffffffff0f0f0000fffff0f0fffff0f0ffffc0c0ffffc0c0ffffaaaaeaeaaaaaffffaaaaafafaaaaffff80aa80aa80aaffff3f00ffff3f00ffff0a0affff0a0affff0000ffaa0000ffff0000ff000000ffff0000fafa0000ffff0000afaf0000fffafffaffaaffaafffafffaff00ff00fffafffa3f003f00fffa0000aaaa0000fff5fff500000000fff0fff0ff00fff0fff0fcf0fff0fcf0ffeaffeaffeaffeaffeaffeaff00ff00ffeaffea3f003f00ffaaff00ffaaff00ffa0ffa0ffa0ffa0ff55ffff00000000ff55ff55ff00ff00ff55ff00ff55ff00ff55ff0000000000ff550000ff550000ff55000000000000ff3fff00ff00ff00ff0fff0fff00ff00ff0aff0aff0aff0aff0aff0aff00ff00fefefefefefefefefefef0f0fefef0f0fafafafac0c0c0c0fafafafaaaaafafafafafafa0a0a0a0afafaf0f0aaaa0000f5f5f5f5f0f0f0f0f5f5f0f0f5f5f0f0f0fff0f0f0fff0f0f0faf0faf0f0f0f0f0faf0fa00aa00aaf0faf0fa00000000f0faf0f0f0faf0f0f0f0f0f00000f0f0eecceecceecceecceeaaeeaaeeaaeeaaeaeaffffc0c0c0c0eaeaffff2a2a2a2aeaeaffff2a2a0000eaeafafafafafafaeaeac0c0ffffc0c0eaeaaaaac0c00000eaea0000fafa0000eaea0000c0c00000eaea000080800000d5d5ffff00000000cccccccc8888cccccc44cc00cc00cc00cc000000cc000000c8c8ccccc8c8ccccc8c8cccc88888888c0c0ffd0ffd0ffd0c0c0ffc0c0c0ffc0c0c0c0c0ccccc0c0bfbfbfaa3f00bfaabfbfaaaa8080aaaabfbfaaaa3f3f0000bfbfaaaa00000000bfbf3f00bfaa3f00bfbf0000bfaa0000bfaabfaa3f003f00bbbb000033330000afafffff00000000afafaaaaffffaaaaafafaaaa0f0f0000afaf0f00af000f00afaf000000000000aaff0000aaaa0000aaafaaafaaaaaaaaaaaaaaaabfbfaaaaaaaaaaaa80808080aaaaaaaa0a0a0a0aaaaa0000aaff0000aaa0aaa0aaa0aaa0aa0aaa0aaa0aaa0aa0a0a0a0aaaaaaaa7f7f5050505050505f5f5f5f000000005f5f5555000000005f5f00005f5f00005555ffaa5500ffaa5555ff005500ff00555555551515000055555555050500005555000055000000550555055500550055055500550555005050f0f0f0f0f0f050505050f0f0505050500000555500004444cccccccccccc44444444cccc4444444444444444444444440000888800003fff00f000f000f03f3f30303a3a30303f3f2a2a3f3f2a2a3f3f0000333300003f3f0000151500003f2a3f2a3f2a3f2a3f2a3f2a3f003f003f153f003f003f003f103f103f103f103b3b00003b3b00003737000000000000370037003f003f0033bb000033bb000033332222222222223333000077770000333300003f3f00003333000033ff00002a3f2a2a2a3f2a2a2a2aaaaa2a00aaaa2a2a2a2a000000002a2a00003f3f0000151500002a2a00001515000000000000150015003f003f000f0fffff000000000f0f0f0f0f000f000f0f0f0f0a0a0a0a0f0f0000afafaaaa0f0a0f0a0f0a0f0a0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0a0f0a0aaaffaaaa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a000000000a0a00000a0a0000050505050000000005050000afafaaaa05050000aaaa000000fc00fc00fc00fc00fa00fa00aa00aa00aa00aaffff00aa00aa00aa0000000000aa0000ffff000000aa000000aa000000550055000000000055000000550000000f000f00000000000f0000ffff0000000a000a000a000a00050000555500000000aaaa0000aaaa0000444444444444fffff0f05050f0f0fffff0f000000000ffffccccffffccccffff5050ffff5050ffff0000f0f00000ffff000055550000ffff000000aa0000fffcfcfcfffcfcfcfffafffafffafffafffafffafff0fff0fffafffaff50ff50fffafffaaaaaaaaafff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff00000fff00000ffeaffeaffc0ffeaffaaffaaff00ffaaffaaffaa00000000ffaaff00ff00ff00ffaa0000ffaa0000ff55ffaaff00ffaaff55ff50ff50ff50ff50ff00ff50ff00ff0fff0f00000000ff0fff00ff0fff00ff0f0000ff0f0000ff00ffff00000000ff00fffaff50fffaff00cc00ff00cc00fefefcfcfefefcfcfafaffff00000000fafafafaf0f0fafafafaf0f0f0f0f0f0f5f5f0f0f0f0f0f0f5f50000f5f50000f0f0ffffa0a0aaaaf0f0f0f0fffff0f0f0f0f0f0fafafafaf0f00000ffff0000f0f0000000000000eeee0000eeee0000eaeaffff00000000eaeac0c0c0c0c0c0eac0eaeaeac0eaead5d5d5d5c0c0c0c0d5d5d5d500000000d5d5c0c0d5d5c0c0cfcf8a8a8a8a8a8acececececececececcfcfcfcccfcfcfcc0ffc0c0c0ffc0c0c0eac0ea00000000c0c8c0c8c0c8c0c8c0c0ffff8080aaaac0c0ccccccccccccc0c0c0c0d5d5c0c0c0c00000c0ff0000c000ff00ff00ff00bbaabbaabbaabbaaaafaaafa00000000aafa00f0aafa00f0aaafaaaaaaafaaaaaaaaffff00000000aaaafafaaaaafafaaaaaf0f0fafaf0f0aaaaaaaaa0a0a0a0aaaaaa00aa00aa00aaaa5050fafa5050aaaa0000fafa0000aaaa0000afaf00007f7f7f507f507f505a5a5a5a5a5a5a5a55f500f000f000f05555ffff000000005555f0f05050f0f055555555aaaaaaaa555555554040404055555050fafaf0f055550000505000005544444455444444550555050000000050500000505000003f3f3f103f103f103f153f15000000003a3a3a3a3a3a3a3a333f0000333f000033000000330000003030f0f03030f0f0222222222222222211110000111100000f0f5a5a5a5a5a5a0a0a0000aaaa000005000500ff00ff0000fa00fa00fa00fa00ea00ea00ea00ea0030303000303030000f0000000f00000000fafa5050fafa00000000fafafafa00000000fafa000000000000afafaaaaffffffff3f3f0000ffffff00ffffff00ffffeaeaeaeaeaeaffff2a2a2a2a2a2affff00000f0f0000ffeeeeeeffeeeeeeff0fff00ff00ff00ff0faa0aaa0aaa0afafafafa0000fafafafaaaaafafaaaaaf5f5f5f500000000f000f000f000f000eaeaeeeec0c0cccceaea0000ffff0000d5d50000d5d50000cccccc88cc88cc88cccc8888cccc8888c8c8c0c0c8c8c0c0c0c0eaeaeaeaeaeaafafafafaaaaaaaaafafafaf00000000afafaf00af00af00afafaaaa00000000aaffaaaaaaffaaaaaaaf0000aaaf00008080aaaa8080aaaa808080aa80aa80aa7f7f55550000000055550000050500003f3f7a7a7a7a7a7a3f3f3f3f3f003f00373700003737000015150000ffff00000f0f00000000000005050000ffff000000ff000000000000ffffff50ff50ff50ffff555055505550ffff0a0a0a0a0a0aff303030ff303030ff00aa00ff00aa00fafaaaaaaaaaaaaaf0f0ffff00000000eaeaeaeac0c0eaeacccccccccc00cc00cccccccc88888888ccccc8c8c8c8c8c8cccc8c8c8c8c8c8ccc00cc00cc00cc00c0c0c4c4c4c4c4c4bfbfbfaabfaabfaaaaffaaaaaaaaaaaaaafaaafa00f000f0aaaafffafffafffaaaaaaaaaffffaaaaaaaaaaaaaa00aa00aaaa000000000000aa00af00af00af00aa00aaaaaa00aaaa7f557f507f507f505555555555005500555500500050005055550000aaaa0000550500005505000033330000333300000000ffc0ffc0ffc00000f0f0fafaf0f00000f0f00000f0f00000af00af00af00ffffa0a0a0a0a0a0ffff00aa00aa00aaeeeecccceeeeccccccccccccc0c0c0c0c0c0d0d0d0d0d0d0afaf0000aaaa0000aaaaaaaafafafafa5555fafa5050fafa5555555550505050555555005500550055550000ffff000040404040c0c0c0c015151515000000000000fff0ff50fff0ffffaafaaafaaafaffffaaaaffffaaaaffff0000c0c00000fafaffffaaaaaaaafafafafa50505050c4c4c4c4c4c4c4c4c0c0ffc0ffc0ffc0c0c00000c0c00000afafaaaaaaaaaaaaaaaa0000ffff0000a0a0aaaaa0a0aaaa5555ff50ff50ff505050ff50ff50ff502a2a00002a2a0000151500003f3f000011001100110011000f0f0000ffff00000f0f00000a0a0000050500005555000000fcfcfc00fcfcfc00f0f0f000f0f0f00000aafaaafaaafa0000000055550000ffffffaaffaaffaafff0fff0ff00ff00ffeaffeaffc0ffc0ff50fff0ff50fff0f050f050f050f050eaeaeaea00000000c0c0c0c0ccccccccbfbfaaaaaaaaaaaa30307070707070700f000f000f000f00050500000505000000ff00ff0000000000ff00aa00aa00aa00eeeeee00eeeeee0000eaeaeaeaeaeaff00ff50ff50ff50f0f00000f0f00000eaeac0c0eaeac0c0cc44cc44cc44cc44c8c8c8c8c0c0c0c044444444cccccccc3330303033303030332222223322222200000000f0f0f0f0fffffffff0f0f0f0c0c0808080808080bfbfaaaabfbfaaaa55005500550055003f3f3f3f2a2a2a2a0f0f0f0f00000000f0f0a0a0a0a0a0a0c0eac0eac0eac0eaaafa0000aafa0000a0a0a0a0a0a0a0a05555aaaa0000aaaa3300330033003300000000003f3f0000ffffffffff00ff00ffff00f000f000f0fff0f0f0fff0f0f0f0f0f0f000000000eaeaffffaaaaaaaa55005500ff00ff005050f0f05050f0f00000ff50ff50ff500000ff000000ff00ffffffff00aa00aaff55ff00ff00ff00fafa0000aaaa00000000fff0fff0fff0ffff3f003f003f00ff55ff5500000000ccccc0c0c0c0c0c0c0c0ffff000000003f3f00002a2a00000a0a0a0a0a0a0a0afafafafaaaaaaaaa50505050f0f0f0f0ffccccccffcccccccccc000088880000ccc0ccc0ccc0ccc00000505050505050ffffc0c0c0c0c0c0c0c0ccccc0c0cccc0f0f0a0a0a0a0a0afffff0f0fafaf0f0aaaaaaaa0000aaaa00000000aaaaaaaaffaaffaaffaaffaafafa0000fafa0000c8c8c8c8c8c8c8c8afaf0000afaf0000ffaaffaaff00ff00f0faf0faf0faf0fa5550555055505550fafaf0f0fafaf0f0ee00ee00ee00ee0000ff000000ff0000cccccc00cc00cc00afafaaaaafafaaaa30303030303030301515000015150000fcfcfcfcfcfcfcfcaa00aa00aa00aa00ffaaaaaaffaaaaaafafafafa0000000000aa00aa00aa00aaaafaaafaaafaaafaffffffffc0c0c0c0fffffafafafafafafafafafaf0f0f0f0cccc0000cccc00002a2a2a2a2a2a2a2affc0ffc0ffc0ffc0eaeaeaeac0c0c0c0ffff5050505050503f3f3f3f0000000000f000f000f000f0ffffffffaaaaaaaaaaaafafafafafafa3f3f000000000000ff50ff50ff50ff5055555050505050500f0f00000f0f0000cccc888888888888eaea0000eaea0000eeeeeeeeeeeeeeee0000fafafafafafa0000aaaaaaaaaaaa55550000000000003f3f3f003f003f000000f0f0f0f0f0f03f3f2a2a2a2a2a2aff000000ff000000aaaaaaaa00000000fffff0f0f0f0f0f0505050505050505000000000ffff0000fff0fff0fff0fff03f003f003f003f00eaeaeaeaeaeaeaea55555555000000003f3f00003f3f00005555000055550000ffffff00ff00ff000000ff00ff00ff00ffff0000aaaa0000fafafafafafafafaffffaaaaaaaaaaaaaaaa0000aaaa0000c0c0c0c0c0c0c0c0ffff000000000000ccccccccccccccccffffffff00000000f0f0f0f0f0f0f0f0ffff0000ffff0000ff00ff00ff00ff00aaaaaaaaaaaaaaaa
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
def s0_d_1 := dS 3 [0x52]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 2 := lowSearch s0_B s0_l_1 (by decide +kernel)

def s1_T : Nat := 7668058320836127338
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (14757395258967641292,2,[0,2],false) := mkSlice (w := 2) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_1 : SliceProp true s1_R s1_T (17361641481138401520,2,[0,1],false) := mkSlice (w := 4) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(14757395258967641292,2,[0,2],false),(17361641481138401520,2,[0,1],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_1
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,32,64]
def s1_QM : List Nat := [1,4,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 2 2 15 4 4 16 (ofL [4369]) (ofL [65535]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1]]
def s1_d_2 := dS 3 [0x72]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 2 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 1 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x533]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 1) (nx := s1_x_2) (dH s1_P 2 5 [0xd10]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3182967604875373612
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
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
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32]
def s2_QM : List Nat := [1,2,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 31 3 5 32 (ofL [1057]) (ofL [32767]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_2 := dS 8 [0x1d5338ad533]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 1 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := by decide +kernel
def s2_d_3 := dS 4 [0x533]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (dH s2_P 1 4 [0xdd0]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 4485090715960753726
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (6148914691236517205,2,[1,2],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(6148914691236517205,2,[1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32]
def s3_QM : List Nat := [1,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 7 5 3 8 (ofL [4681]) (ofL [32767]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_2 := dS 8 [0x5328357933]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 1 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := by decide +kernel
def s3_d_3 := dS 4 [0x533]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (dH s3_P 1 4 [0xd0d]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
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
def s4_d_2 := dS 4 [0x533]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 7957419012188434030
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (17361641481138401520,2,[0,1],false) := mkSlice (w := 4) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(17361641481138401520,2,[0,1],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64]
def s5_QM : List Nat := [1,16,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 7 5 3 8 (ofL [4681]) (ofL [32767]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_2 := dS 8 [0x75301d053]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 1 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := by decide +kernel
def s5_d_3 := dS 4 [0x533]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (dH s5_P 1 4 [0xd0d]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 434041037028460038
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (1085102592571150095,2,[0,1],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(1085102592571150095,2,[0,1],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4]
def s6_QM : List Nat := [1,8,16,32,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 63 2 6 64 (ofL [65]) (ofL [4095]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_3 := dS 4 [0x533]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 1 2 [0x1e0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 16782920098433788136
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,32,64,128]
def s7_QM : List Nat := [1,2,4,16]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 := dS 4 [0x533]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 0 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 2170205185142300190
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,2,[1,2],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (3689348814741910323,2,[0,2],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,2,[1,2],false),(3689348814741910323,2,[0,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16]
def s8_QM : List Nat := [1,32,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 15 4 4 16 (ofL [4369]) (ofL [65535]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1]]
def s8_d_2 := dS 3 [0x7932]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 2 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 1 = s8_d_2.length := by decide +kernel
def s8_d_3 := dS 4 [0x533]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 1) (nx := s8_x_2) (dH s8_P 2 5 [0xd10]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 4534631067787607790
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192]
def s9_QM : List Nat := [1,16,256,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 := dS 5 [0x5314]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 1 2 [0x4e0]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 3385069721987198714
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (4919131752989213764,2,[2,3],false) := mkSlice (w := 2) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s10_B s4_B s4_L (by decide +kernel)
def s10_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(6148914691236517205,4,[1,2,3],false),(4919131752989213764,2,[2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(0,0,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13],[0,2,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192]
def s10_QM : List Nat := [1,4,256,4096,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 5 5 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,3,1,4,6]]
def s10_d_3 := dS 10 [0xb6d09d34b6d17e314]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 5 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := by decide +kernel
def s10_d_4 := dS 17 [0x82d053150509d3150b6d314]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (dH s10_P 5 8 [0x52d000e4d]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := by decide +kernel
def s10_d_5 := dS 5 [0x5314]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (dH s10_P 5 14 [0xd22d0e01d2e04e32e1]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 7704087667619293930
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,64,128,512,2048,8192,16384]
def s11_QM : List Nat := [1,4,16,256,1024,4096,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 := dS 5 [0x5314]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 1 2 [0x8e0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 502721979333871354
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (4919131752989213764,2,[2,3],false) := mkSlice (w := 2) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false),(1085102592571150095,4,[0,1,3],false),(4919131752989213764,2,[2,3],false),(3689348814741910323,3,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,5,6,7,9,10],[0,2,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,32,64,128,512,1024]
def s12_QM : List Nat := [1,4,256,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_5 := dS 5 [0x5314]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 4 12 [0x7e03e10e022e11e23]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 12141889865927141504
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s7_B s7_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[7,11,13,15],[0,1,2,3,4,5,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [128,2048,8192,32768]
def s13_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 4095 4 12 4096 (ofL [68736258049]) (ofL [281474976710655]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 := dS 5 [0x5314]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 1 2 [0x3e0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 4539134736135503614
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s14_QM : List Nat := [1,256,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 15 12 4 16 (ofL [18764998447377]) (ofL [281474976710655]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 := dS 5 [0x5314]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 1 2 [0x5e0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 161569101980762686
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(71777214294589695,4,[0,1,2],false),(12297829382473034410,4,[1,2,3],true),(3689348814741910323,3,[0,2,3],false),(1085102592571150095,3,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_4
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,9],[0,6,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,512]
def s15_QM : List Nat := [1,64,128,256,1024,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 5 5 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,3,2,1,4]]
def s15_d_3 := dS 5 [0xf0e0534]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 5 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := by decide +kernel
def s15_d_4 := dS 6 [0x53fa15]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (dH s15_P 5 5 [0xd3102]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 1 = s15_d_4.length := by decide +kernel
def s15_d_5 := dS 5 [0x5314]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 1) (nx := s15_x_4) (dH s15_P 5 17 [0x4e3141d13e0221e02200]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 16783483056977275114
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s16_B s7_B s7_L (by decide +kernel)
def s16_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,5,6,7,11,13,14,15],[0,2,4,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,32,64,128,2048,8192,16384,32768]
def s16_QM : List Nat := [1,4,16,256,512,1024,4096]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 := dS 5 [0x5314]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 1 2 [0x3e0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 16755898088346413192
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s17_B s7_B s7_L (by decide +kernel)
def s17_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,7,11,13,14,15],[0,1,2,4,5,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,128,2048,8192,16384,32768]
def s17_QM : List Nat := [1,2,4,16,32,64,256,512,1024,4096]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 := dS 5 [0x5314]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 1 2 [0x2e0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 12609708415564820222
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def s18_QM : List Nat := [1,256,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 15 12 4 16 (ofL [18764998447377]) (ofL [281474976710655]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 := dS 5 [0x5314]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 0 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 3386195639074172670
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s19_B s4_B s4_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s19_QM : List Nat := [1,256,4096,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 2 2 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1]]
def s19_d_3 := dS 10 [0x509d34579314]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 2 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 2 = s19_d_3.length := by decide +kernel
def s19_d_4 := dS 5 [0x5314]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 2) (nx := s19_x_3) (dH s19_P 2 4 [0x1d0d]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 3093457196460944110
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s20_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 := dS 5 [0x5314]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 0 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 1152376138517843966
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (1229782938247303441,2,[2,3],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(1229782938247303441,2,[2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048]
def s21_QM : List Nat := [1,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 2 2 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1]]
def s21_d_4 := dS 5 [0x5314]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 2 4 [0x8e011]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 287671815721845758
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s22_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (1229782938247303441,2,[2,3],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (361700864190383365,2,[1,3],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(1229782938247303441,2,[2,3],false),(361700864190383365,2,[1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,16,32,64,128,256,512]
def s22_QM : List Nat := [1,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 3 3 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2]]
def s22_d_4 := dS 5 [0x5314]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 3 6 [0x4e02211]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 574780672900204538
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s23_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (1229782938247303441,2,[2,3],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(1085102592571150095,4,[0,3,1],false),(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(1229782938247303441,2,[2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,2)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s23_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 5 5 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[2,0,1,3,4]]
def s23_d_4 := dS 12 [0x61d053150531db5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 5 5 [0x20044]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 2 = s23_d_4.length := by decide +kernel
def s23_d_5 := dS 5 [0x5314]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 2) (nx := s23_x_4) (dH s23_P 5 20 [0x1e101e203e1d3d32e13000e20]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 1296602377301685502
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6124988953138320640,4,[2,1,4],false) := mkSlice (w := 8) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (3689292520605548544,4,[2,0,3],false) := mkSlice (w := 16) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (17294086455919964160,4,[0,1,4],true) := mkSlice (w := 12) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (6148820867675914240,4,[2,1,3],false) := mkSlice (w := 16) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s24_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (281470681808895,5,[2,1,0,3],false) := mkSlice (w := 0) s24_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (3689348814741910323,6,[2,4,0,3],false) := mkSlice (w := 0) s24_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (1080880403494997760,4,[1,4,0],false) := mkSlice (w := 8) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SliceProp true s24_R s24_T (17361641481138401520,5,[3,0,1,4],true) := mkSlice (w := 4) s24_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_10 : SliceProp true s24_R s24_T (18374966859414961920,6,[2,1,4,0],false) := mkSlice (w := 8) s24_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_11 : SliceProp true s24_R s24_T (1085102592571150095,6,[1,4,0,3],false) := mkSlice (w := 0) s24_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_12 : SliceProp true s24_R s24_T (3674993371882992384,3,[2,4,0],false) := mkSlice (w := 8) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_13 : SliceProp true s24_R s24_T (217020518514230019,4,[4,0,3],false) := mkSlice (w := 0) s24_B s2_B s2_L (by decide +kernel)
def s24_Z : List SliceD := [(6124988953138320640,4,[2,1,4],false),(3689292520605548544,4,[2,0,3],false),(361700864190383365,4,[1,3,4],false),(17294086455919964160,4,[0,1,4],true),(6148820867675914240,4,[2,1,3],false),(1085086035472220160,4,[0,1,3],false),(281470681808895,5,[2,1,0,3],false),(3689348814741910323,6,[2,4,0,3],false),(1080880403494997760,4,[1,4,0],false),(17361641481138401520,5,[3,0,1,4],true),(18374966859414961920,6,[2,1,4,0],false),(1085102592571150095,6,[1,4,0,3],false),(3674993371882992384,3,[2,4,0],false),(217020518514230019,4,[4,0,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_13
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(2,[(0,1,2)]),(7,[(0,1,3)]),(9,[]),(10,[]),(11,[]),(12,[]),(6,[(1,0,1)]),(13,[]),(6,[(2,0,1)]),(0,[(2,0,1)]),(0,[(1,0,1)]),(7,[(0,2,3)]),(7,[(3,2,3)]),(4,[(2,0,1)]),(4,[(1,0,1)]),(7,[(0,1,3),(1,0,4)]),(6,[(0,2,3)]),(7,[(0,1,3),(0,2,3)]),(5,[(1,0,1)]),(13,[(0,0,2)]),(1,[(1,0,2)]),(10,[(1,1,2)]),(10,[(3,1,2)]),(8,[(1,0,2)]),(10,[(2,0,1)]),(0,[(1,0,2)]),(10,[(1,1,2),(3,3,4)]),(1,[(2,0,2)]),(0,[(2,0,2)]),(7,[(1,0,2)]),(6,[(2,2,3)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,4,5,6,7,10,12,13,14,17,18,19,20,21,22,23,24,28],[0,8,9,11,15,16,25,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,16,32,64,128,1024,4096,8192,16384,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,268435456]
def s24_QM : List Nat := [1,256,512,2048,32768,65536,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 40 40 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[2,1,0,3,4,6,5,9,8,7,15,10,12,13,14,16],[11,17,18,41,19,20,21,26,40,24,25,43,49,42,45,47],[69,23,29,30,44,46,51,59,64,27,28,34,48,52,53,54],[55,57,58,62,63,66,67,68,76,96]]
def s24_d_2 := dS 8 [0x53db1dea342dc1dea3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 40 0 []) s24_cfg (LevelN_nil true s24_T 1) rfl rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 2 = s24_d_2.length := by decide +kernel
def s24_d_3 := dS 40 [0x53db1d01453dea5da4b1deafa09442dc1d01443d55bda45b3da7c4c1dea7909442dea5a0d4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 2) (nx := s24_x_2) (dH s24_P 40 4 [0xed0ed]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 8 = s24_d_3.length := by decide +kernel
def s24_d_4 := dS 180 [0x5fcd1da553d051da5b1d0fa0915b1d0fa125c1dea05095b1dea5309553dea05095ea5fa09da5c1d079091542d051a0d543d5791da57931da7c5c1d07912543d055b095055b09a0d505b3097c555b309da5055ba0d2505b37c2555b3da251b79091da507909147d51b791da25079147d251b05b790951b61d5b7925ea57909a0d542dea53095ea530969d5ea793097c5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 8) (nx := s24_x_3) (dH s24_P 40 36 [0x77024f5bbbd4b9a4bbb024fddab9adea71b71713b1b3bdd4e7eadd023f71]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 30 = s24_d_4.length := by decide +kernel
def s24_d_5 := dS 416 [0x5fcd0915c1d0509151ad050917c6050917cafd61bd05309160530937dda643d051da5b1d05309160531da7c6c1d051251ad0517c260517cafd261bd053126b1d053126054ed109e261b05091da60509147d51b051da2605147d2553d05091505fa091da605fa1da26aade0d0fa12693de0d0fa126686cd53126e0d680fa126045d3ed1250545d3ed126045dfa125ea0509a0d5ea053097c6ea5309da50530937d5ea05fa09543d057909160579091a0d642d053091605309169d607930917c65793091da605791a0d2642d053126053169d26079317c2657931da260579f7e126055b3095055b3092682d055b326055b79309693d055b326e0d05b7932640d1b079151b07909151b079091267ad1b0791261b08dd7912693d1b0791261b05b7912661d55b793261b61d79125ea5793095]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 30) (nx := s24_x_4) (dH s24_P 40 346 [0x6633880a0a1e70a6b7730e7a3041ffa03df8b388337afafa0a0c0c7a0a023f42632e767765025f025f1e7db0e7d77cceb11718c3fafa7c337a7a0a0a300a7a03bc631e72b7681e61efa1e7fa2c315b8867a7a6331e78bbb30a30e0c3ac0adc338831dd19c31d11834aba11eaa000e0a0e01eaa2e00e188d0e30b0b71b0b0b0e83da29aea122330b0bd9a79c027f22e60b61e11e211d30e7d33dada110e3038f7db736c03cf5d1bd3b21219a725c5ea8c1d14cd2b6533cd221052cb0e1032f45b0dd11daddada2d22d11dd024b20e8a111efb1a2e18a4b8a2e7d11e7d1e70e170d0d1e107b4adab10ab0e8ad1100111e07ddd33dad77dada722114a0e2]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 62 = s24_d_5.length := by decide +kernel
def s24_d_6 := dS 427 [0x43d05091505091a0d50530917c6053091da640d053095051a0d2505317c260531da2682db5d0531270534ed126053091ffd6aade0d05312793de0d05312706cd5312640d1b05151b0509151b050912640d05fa1505fa091505fa09126e0d0fa12582d68053127e0d680531271b68051266805fa12668053fa12705337d2505337d12605309174d60805fa126056b125045d31250545d3126b5d61d0531271b61d0512661d05fa126ea053095ea05fa1260527e3126053edd150531b9e500dd3125050dd3126b5d0532812740d05793160579309160579309127a90579312782d057931277ad05793127058dd79312793d05312693d05793127055b3126055b79312791e057931270579308e127e0d07931261b07912561d5793126ea5793126]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 62) (nx := s24_x_5) (dH s24_P 40 1094 [0xa60ae316e31e13de13e3d2e35e1a1882e3dc30aaad0a1e30e1a13112e3112e35a0a2e31e132e1310a110a7b7b0a0d0de3ec11aa5e34a11d114e34ad4aaa545443ec452d544517a17e016f337a3e10014e010a10a11d1004e7b330a5a335a3e1450e0434503301e46b8e6de1ae421e12e4226b45e25e630309e17e2112e26b40e25e60505e142e2110eaa10e01e1aaaa3305a5a00e3001100049f11e03e21e01e21e41e200e30005ee21e01e21e41e20e0d002e400ee21e41e20e0330d01e41e21e0d010ce451225880030e09aca8a8a117a000eca10e34e01e3000e3033caca0a110a001e30eca133778d30b0bdad0b783dc380e2d0e20e32e2ea2e2d7e22e3d7b0e30e02e3baba0a110300e300eba0e0221e41e21e0442200baba0be25e01e21e400e30005ee21e01e29e10007ee21e01e21e41e200e30005ee21e41e20e00e301e41e20e01e300e29e0310031e26336222bfb0e10e240e11e28e4dd2e26c23c5dd5633621a1ad2c020f0e1a0e24ea0e2d0e122440d544525c5dd5441d5b1140d45063631efb24c0308383020f020f45bb441540d444b400e122caca54452cb0330224a4a2cbab224a22dd2d254452cb03301eba6e20dd22032f1b223b10032e030e05a2e2d3311223e1001e2004a4a8a8ad11ddd11dd8a8ad00e1009a2e0105ee02e2d334422d0caca00e44e210e2144d40e200442200baba01e4244a410e4,0x652e81e58833780e505ff550c7cc7833631e86d2e862e353353d6e31e55e3048f31e5fa1cbc1c111a1a1e138d63d361e59b1a53e1ad2eb29b047f505df1aac2e26bd21e43636d5755d1eb15d056f051f50e2046f2251e29c1e5667e14e420e1227e120e122de31e5d6e31e55e38b1c03df8b0e11e5151e130d03d30111e519b0e151d2db218c6e25e45303054d1db1054f050f420e53e27c51131e11a23e1a4e603d307e17e42121a153e6553e17e404ff511839b104ef4a4aba221e4a51151e203301e204df22e4a25e80e12b111e614e800ee14e1a18833787a8ad8a0e1a2c1a15e86d8632e8631e10e36e17a7a118a016f016f7a0d015b6e60d7]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 61 = s24_d_6.length := by decide +kernel
def s24_d_7 := dS 157 [0x40d0531540d053126053091505309126a9053126053121ae682d053126b5d05312605312ffd6e0d0531261b0512505fa125053fa1266805312630e0531260531274d60805312661d053126ea053126ac053126053281268ad05312605793126]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 61) (nx := s24_x_6) (dH s24_P 40 909 [0x1e10e3161e300e400e32e0104c007e31e133663110336631e000ee33e44e3004ee1008ee406e30200e20005cf665a1e33a1e3004ff661e203a0e305a5a03c050e340e30e00e2133880e303388300110e52e1d01ff01ff600ee150e144cc01ff01ff4647c46e1212550e130e1010e40550e12e422e4d2e4d00ee603ee10bee43e2a3115a1e31e121223e91050f399104ef112e25a3329121b9254a1e15d2e5a1e35a5a2e22bdd4a22021fd11dd4e9104df110bc021f021f09103b904e3a093a91e03d11dd3115a1e31e1d1e913a99ec11047f041f33ac5a335a0e915e31e155e30e6a0e13a3a5e304e131e911e3a0901101004bf1100e305a2e6a003a1e6a3a3a00e90440e52e400d22052e4d221d01dd007ee40e2554006a0e4044550e411e43e25e09e1004be01e10e44e25e05e16e02a420e422d4d1e42dde622006ee105e42e22e01e144e25e01e41e20e0d0003ee44e20e03a2e0d2e0991e0ddae234400e20d44ca1e2d03d306e20e00e31e209a1e240e2522e06a0e200e22b0e296e2d4225e01e41e20e0d006e28e0ea4e41e27e090e0d9e25e01e41e200e6a002e2de0d41e0d46e23e0991e0dd2e05e36a00e4006a6a00e22e02e6a5e0d44026f1e301e6a1e00e6a2e02301ee03e22e41e2be91e49e298e45e25e00e293e2d44ddd440d2205d1e45ddd1e2dd006ad6ad0090e499d2e9d04e91e41e10d0e2d2e02e901e9,0x2e2a221056f61053f310e24633414038f42afc2a6331e13e420e4fc42a5e641e301ee106ee4544040e35e18e42afc2a2e3d8d351e2a51ad5055f83052f382a2a22eb252d283321a26c0e2d42a442e20e4338435563e33a566d531e511a405af5512a2215511d511054f61051f315424048f40e2422445544d5446334145c43e346e30]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_x_7 := toC16 s24_d_7
theorem s24_n_7 : 23 = s24_d_7.length := by decide +kernel
def s24_d_8 := dS 6 [0x53125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_8 : LevelN true s24_T 8 s24_d_8 := levelStep_fast (nl := 23) (nx := s24_x_7) (dH s24_P 40 44 [0x2add2addd3ad3ad2a2a3ad9d9d2a2a9d3a9dd9ddddd2a2ad3add3a9dd9]) s24_cfg s24_l_7 s24_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 9 := lowSearch s24_B s24_l_8 (by decide +kernel)

def s25_T : Nat := 1583667254014923002
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,28,30),(2,0,4),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6124988953138320640,4,[2,4,1],false) := mkSlice (w := 8) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (217020518514230019,4,[4,0,3],false) := mkSlice (w := 0) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (56294136361779,3,[2,0,3],false) := mkSlice (w := 0) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (18446462603027742720,6,[2,1,0,3],false) := mkSlice (w := 16) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s25_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (14757395258967641292,6,[2,4,0,3],false) := mkSlice (w := 2) s25_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (6148820867675914240,4,[2,3,1],false) := mkSlice (w := 16) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (6148914691236517205,5,[2,3,4,1],false) := mkSlice (w := 0) s25_B s11_B s11_L (by decide +kernel)
def s25_Z : List SliceD := [(6124988953138320640,4,[2,4,1],false),(217020518514230019,4,[4,0,3],false),(56294136361779,3,[2,0,3],false),(18446462603027742720,6,[2,1,0,3],false),(14757170082422194176,4,[0,2,3],false),(14757395258967641292,6,[2,4,0,3],false),(6148820867675914240,4,[2,3,1],false),(6148914691236517205,5,[2,3,4,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_7
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(2,[]),(3,[(1,0,2)]),(3,[]),(4,[]),(5,[(1,0,2)]),(6,[]),(3,[(0,0,1)]),(5,[]),(0,[(0,1,2)]),(1,[(0,0,2)]),(5,[(2,1,2)]),(5,[(3,0,3)]),(3,[(3,0,3)]),(5,[(0,1,3)]),(6,[(0,0,2)]),(3,[(0,0,1),(1,2,4)]),(3,[(2,1,2)]),(5,[(2,0,2)]),(3,[(0,1,3)]),(7,[(2,0,3)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,5,6,7,12,14,17,19,20,21,22,23,24,26,28],[0,2,8,9,10,11,13,15,16,18,25,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,16,32,64,128,4096,16384,131072,524288,1048576,2097152,4194304,8388608,16777216,67108864,268435456]
def s25_QM : List Nat := [1,4,256,512,1024,2048,8192,32768,65536,262144,33554432,134217728,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 23 23 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[1,0,2,3,6,4,7,9,5,12,10,13,17,14,16,8],[11,15,18,19,20,21,22,23,25,28]]
def s25_d_5 := dS 49 [0x53091a0d6046e309150730915a803125098312568073150bb281250728125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 23 91 [0x34993439944339935e6a20e320e3437e2001e2331e01e23322000e28a8a2a0e20022000e2432e20e377222a020601e202e22a020ca01e20e06]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 8 = s25_d_5.length := by decide +kernel
def s25_d_6 := dS 56 [0x53091582d0531260b6d31250731256805315d80512505281250532812683e03125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 8) (nx := s25_x_5) (dH s25_P 23 176 [0x552e139d32e14a4a334d4a4a434fa30cee103a010e03e11e7a00110e01e3a07e11e01e1ba2e015e005ee10e72d75e072e0d5e0ea0e742e20e0da2e0d006e11e1a4d1a04ee17e5a1a554e1aa2e003ee1de0103e12e51e12e502e12e6d09e107e11e51e10e502e106010662e0661e0d001e11e09e11e001ee1009a2e018e0101]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 9 = s25_d_6.length := by decide +kernel
def s25_d_7 := dS 6 [0x53125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 9) (nx := s25_x_6) (dH s25_P 23 40 [0x1e8d1e80d1102e80e0a11d0a0a0e0d0d0e842e1d01dd0d0e0a40]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 1519260431235252048
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (217020518514230019,3,[3,4,0],false) := mkSlice (w := 0) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (17294086455919964160,4,[0,1,4],true) := mkSlice (w := 12) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (23925738098196565,4,[2,4,1],false) := mkSlice (w := 0) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (57421771435671756,4,[2,4,0],false) := mkSlice (w := 2) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (17361641481138401520,5,[0,1,4,3],true) := mkSlice (w := 4) s26_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (14757395258967641292,6,[3,2,4,0],false) := mkSlice (w := 2) s26_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (281470681808895,4,[3,2,1,0],false) := mkSlice (w := 0) s26_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (18374966859414961920,5,[0,4,1,2],true) := mkSlice (w := 8) s26_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (6148914691236517205,5,[3,2,4,1],false) := mkSlice (w := 0) s26_B s14_B s14_L (by decide +kernel)
def s26_Z : List SliceD := [(217020518514230019,3,[3,4,0],false),(17294086455919964160,4,[0,1,4],true),(23925738098196565,4,[2,4,1],false),(57421771435671756,4,[2,4,0],false),(17361641481138401520,5,[0,1,4,3],true),(14757395258967641292,6,[3,2,4,0],false),(281470681808895,4,[3,2,1,0],false),(18374966859414961920,5,[0,4,1,2],true),(6148914691236517205,5,[3,2,4,1],false)]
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
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(2,[(0,0,2)]),(6,[]),(7,[]),(8,[]),(8,[(0,1,3)]),(5,[(1,2,3)]),(5,[(1,0,2)]),(2,[(0,1,2)]),(5,[(2,2,3)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[4,6,8,9,10,11,12,13,14,16,18,20,24,26,28],[0,1,2,3,5,7,15,17,19,21,22,23,25,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [16,64,256,512,1024,2048,4096,8192,16384,65536,262144,1048576,16777216,67108864,268435456]
def s26_QM : List Nat := [1,2,4,8,32,128,32768,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 15 15 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,2,3,4,7,5,6,8,9,10,16,22,11,12,13],[18,21,14,15,17,20,27,28,31]]
def s26_d_4 := dS 54 [0x706e32585d40d072501cd7125a87803250732c9e50b8d32a9d543e03125d86871250712efd5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s26_P 15 8 [0x11070e1]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 9 = s26_d_4.length := by decide +kernel
def s26_d_5 := dS 114 [0x85d40d0532601cd5312605329d12640d0732585d0712578073126073120ae6a8073250798312668073126053274da9d60b8d31250b8d31274d60731274d6d807125d8685312605312efd6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 9) (nx := s26_x_4) (dH s26_P 15 95 [0x2a7a302a1330e7111e3dd10e02e10e0d0ba310131010e01d0e01e73d00e1077071a3101236a25ad005a3701d071001a0a0e09a00e10e0102d121d1]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 17 = s26_d_5.length := by decide +kernel
def s26_d_6 := dS 53 [0x40d053250532a9d585d0531260512d3126073125680531260531274d6d8053126]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 17) (nx := s26_x_5) (dH s26_P 15 183 [0x1ea153e311da3be21de2be10e4a356e12527a20e124a332d112e0ca0e03e14e020d051000e402200e18e02d01d1e14d3e10e40d0d0d1e106602a0a6a0a0e13aa1e4000ad00e2528ad22521a3e28825204400660256e2d240403a3a606dd3a3ad0e51e210440e0d00d9440050d03300e85e044]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 8 = s26_d_6.length := by decide +kernel
def s26_d_7 := dS 6 [0x53125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 8) (nx := s26_x_6) (dH s26_P 15 35 [0x8d3d834d4d38438e63d6d9d93889d4496339]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 9174113892296622074
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,29,31),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (57421771435671756,3,[2,0,4],false) := mkSlice (w := 2) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (3689348814741910323,4,[3,2,0,4],false) := mkSlice (w := 0) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (14757395258967641292,5,[3,2,0,4],false) := mkSlice (w := 2) s27_B s19_B s19_L (by decide +kernel)
def s27_Z : List SliceD := [(57421771435671756,3,[2,0,4],false),(3689348814741910323,4,[3,2,0,4],false),(14757395258967641292,5,[3,2,0,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,2,3)]),(2,[(2,2,3)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,20,22,24,25,26,27,28,29,30],[0,2,16,17,18,19,21,23,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s27_QM : List Nat := [1,4,65536,131072,262144,524288,2097152,8388608,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 4 4 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,3]]
def s27_d_5 := dS 6 [0x53125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s27_P 4 9 [0x10e013201]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 1519401898868080634
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,5,[3,2,4,1],false) := mkSlice (w := 0) s28_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (71777214294589695,6,[2,1,0,4],false) := mkSlice (w := 0) s28_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (3689348814741910323,5,[2,3,0,4],false) := mkSlice (w := 0) s28_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (14757395258967641292,5,[3,0,2,4],false) := mkSlice (w := 2) s28_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (19140590478557252,2,[2,4],false) := mkSlice (w := 2) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (844437815230467,2,[0,4],false) := mkSlice (w := 0) s28_B s0_B s0_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,5,[3,2,4,1],false),(71777214294589695,6,[2,1,0,4],false),(3689348814741910323,5,[2,3,0,4],false),(14757395258967641292,5,[3,0,2,4],false),(19140590478557252,2,[2,4],false),(844437815230467,2,[0,4],false)]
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
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,24,26,28],[0,2,17,19,21,22,23,25,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,262144,1048576,16777216,67108864,268435456]
def s28_QM : List Nat := [1,4,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 6 6 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[2,3,0,1,4,5]]
def s28_d_6 := dS 6 [0x53125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s28_P 6 13 [0xbe35411e03e12e005ee2]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def stop_T : Nat := 1519401900650332154
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,29,31),(2,0,4),(3,0,8),(4,1,17),(5,16,48)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (17293822573129236480,4,[0,1,5],true) := mkSlice (w := 28) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (23925373025976320,4,[2,5,1],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (217020518463700992,4,[3,0,4],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (217020518514230019,6,[3,5,0,4],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4919056694140731392,4,[3,2,5],false) := mkSlice (w := 18) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (6148914689804861440,5,[3,2,4,1],false) := mkSlice (w := 32) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (23925738092625920,4,[2,4,1],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (71777214277877760,6,[2,1,0,4],false) := mkSlice (w := 32) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (17361376567555522560,5,[0,1,5,3],true) := mkSlice (w := 20) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (844437815230467,4,[5,0,4],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4294967295,6,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (14355442855575552,4,[2,0,4],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (858993459,4,[3,2,0,4],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (217017207094444032,3,[3,5,0],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (18446462603027742720,8,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3342387,3,[2,0,4],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (19140590478557252,4,[2,4,5],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (18446744069414584320,7,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (4919131751843889152,4,[3,2,4],false) := mkSlice (w := 34) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (14757395258967641292,9,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4919131752989213764,5,[3,2,4,5],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (71777214294589695,8,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (3435973836,5,[3,2,0,4],false) := mkSlice (w := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (14757170082422194176,6,[3,2,5,0],false) := mkSlice (w := 18) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (17294086455919964160,5,[4,0,1,5],true) := mkSlice (w := 12) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (14699973487531969536,5,[4,0,2,5],true) := mkSlice (w := 10) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (4294901760,4,[3,2,1,0],false) := mkSlice (w := 16) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (13369548,3,[2,0,4],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (3435921408,3,[3,2,0],false) := mkSlice (w := 18) stop_B s4_B s4_L (by decide +kernel)
def stop_Z : List SliceD := [(17293822573129236480,4,[0,1,5],true),(23925373025976320,4,[2,5,1],false),(217020518463700992,4,[3,0,4],false),(217020518514230019,6,[3,5,0,4],false),(4919056694140731392,4,[3,2,5],false),(6148914689804861440,5,[3,2,4,1],false),(23925738092625920,4,[2,4,1],false),(71777214277877760,6,[2,1,0,4],false),(17361376567555522560,5,[0,1,5,3],true),(844437815230467,4,[5,0,4],false),(4294967295,6,[0,1,2,3,4],false),(14355442855575552,4,[2,0,4],false),(858993459,4,[3,2,0,4],false),(217017207094444032,3,[3,5,0],false),(18446462603027742720,8,[0,1,2,3,5],false),(3342387,3,[2,0,4],false),(19140590478557252,4,[2,4,5],false),(18446744069414584320,7,[0,1,2,3,4],false),(4919131751843889152,4,[3,2,4],false),(14757395258967641292,9,[0,2,3,4,5],false),(4919131752989213764,5,[3,2,4,5],false),(71777214294589695,8,[0,1,2,4,5],false),(3435973836,5,[3,2,0,4],false),(14757170082422194176,6,[3,2,5,0],false),(17294086455919964160,5,[4,0,1,5],true),(14699973487531969536,5,[4,0,2,5],true),(4294901760,4,[3,2,1,0],false),(13369548,3,[2,0,4],false),(3435921408,3,[3,2,0],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[(0,0,2)]),(7,[]),(8,[]),(9,[]),(10,[]),(3,[(0,1,3)]),(11,[]),(12,[]),(1,[(0,0,2)]),(6,[]),(13,[]),(3,[(3,2,3)]),(3,[(0,2,3)]),(14,[]),(3,[(0,1,3),(0,2,3)]),(15,[]),(16,[(0,1,2)]),(17,[]),(18,[]),(10,[(0,0,4)]),(19,[(1,0,1)]),(14,[(1,0,4)]),(14,[(3,0,4)]),(14,[(0,1,2)]),(9,[(0,0,2)]),(20,[]),(19,[(0,3,4),(1,2,5)]),(21,[]),(2,[(1,0,2)]),(14,[(3,0,2)]),(19,[(0,3,4)]),(22,[]),(14,[(0,1,2),(1,0,5)]),(21,[(0,3,4)]),(21,[(0,1,2),(0,3,4)]),(23,[]),(3,[(0,1,3),(1,0,4)]),(14,[(0,2,4),(1,0,5)]),(19,[(0,3,4),(1,0,5)]),(14,[(0,2,4)]),(24,[]),(21,[(0,1,2)]),(23,[(1,1,3)]),(19,[(2,0,2),(2,4,5)]),(14,[(1,0,4),(0,1,5)]),(19,[(1,1,2)]),(14,[(3,0,4),(0,1,2)]),(14,[(1,3,4)]),(19,[(0,0,4),(1,1,5)]),(21,[(0,1,2),(1,0,5)]),(14,[(1,0,4),(0,1,2)]),(21,[(0,1,2),(2,3,5)]),(7,[(3,0,3)]),(19,[(3,0,3)]),(14,[(1,0,4),(0,1,2),(2,5,6)]),(1,[(0,1,2)]),(19,[(0,0,4)]),(19,[(3,0,4)]),(19,[(2,0,2),(1,1,5)]),(19,[(1,0,4),(0,3,5)]),(25,[]),(19,[(0,0,3),(0,3,4)]),(19,[(0,3,4),(2,2,5)]),(19,[(0,0,3)]),(19,[(2,3,4)]),(7,[(1,0,3)]),(21,[(1,0,2),(0,1,2)]),(14,[(2,2,4)]),(19,[(1,0,2)]),(18,[(1,0,2)]),(19,[(1,0,1),(0,4,5)]),(19,[(2,0,1)]),(19,[(3,1,4)]),(2,[(2,0,2)]),(19,[(2,0,2)]),(14,[(3,0,2),(0,1,2)]),(19,[]),(21,[(1,0,2)]),(14,[(0,1,2),(2,4,5)]),(19,[(0,0,4),(1,2,5)]),(19,[(1,0,4)]),(14,[(2,3,4)]),(16,[]),(22,[(0,2,3)]),(19,[(1,1,4)]),(19,[(2,0,2),(1,4,5)]),(19,[(2,0,1),(2,4,5)]),(14,[(3,0,2),(3,0,4)]),(21,[(3,2,3)]),(19,[(3,1,3),(2,4,5)]),(19,[(3,0,3),(0,4,5)]),(23,[(1,0,1)]),(14,[(0,1,2),(2,3,5)]),(14,[(1,0,4),(1,3,4)]),(19,[(1,2,4)]),(19,[(3,2,4)]),(9,[(2,0,1)]),(14,[(2,2,4),(1,0,5)]),(4,[(2,0,2)]),(19,[(0,0,3),(0,3,4),(1,0,6)]),(19,[(1,0,1),(0,0,3),(0,3,4)]),(19,[(2,0,4)]),(19,[(3,1,3)]),(19,[(1,0,2),(0,4,5)]),(23,[(1,1,2)]),(14,[(0,1,2),(1,4,5)]),(2,[(1,0,1)]),(19,[(3,2,3),(2,4,5)]),(21,[(3,0,2)]),(10,[(2,0,4)]),(19,[(3,0,1),(1,2,5)]),(23,[(1,0,2)]),(11,[(1,0,2)]),(19,[(0,1,4),(1,0,5)]),(19,[(2,3,4),(1,0,5)]),(19,[(3,2,3)]),(19,[(0,0,3),(3,0,3)]),(19,[(1,1,4),(3,0,5)]),(19,[(1,2,4),(3,0,5)]),(19,[(1,0,1),(1,2,5)]),(19,[(0,0,4),(2,1,5)]),(19,[(1,0,1),(2,1,4)]),(19,[(3,2,3),(1,0,5)]),(19,[(0,3,4),(0,0,3),(1,5,6)]),(19,[(0,0,3),(0,4,5)]),(19,[(2,0,2),(2,1,5)]),(19,[(0,0,3),(2,4,5)]),(19,[(3,0,3),(2,4,5)]),(9,[(3,0,2)]),(21,[(0,3,4),(1,2,5)]),(19,[(1,0,4),(0,3,4)]),(19,[(3,0,4),(0,3,4)]),(19,[(0,3,4),(3,0,5)]),(19,[(1,0,1),(2,3,5)]),(11,[(1,0,1)]),(19,[(1,0,2),(0,3,4)]),(19,[(2,0,2),(0,3,4)]),(19,[(0,0,4),(2,3,5)]),(19,[(3,0,4),(2,3,5)]),(19,[(0,3,4),(2,3,4)]),(23,[(3,1,3)]),(21,[(3,0,4)]),(4,[(1,0,2)]),(7,[(2,0,3)]),(19,[(1,0,1),(2,4,5)]),(19,[(0,3,4),(1,0,5),(3,1,6)]),(19,[(3,1,3),(1,0,5)]),(14,[(0,1,2),(2,3,4)]),(21,[(0,3,4),(0,1,5)]),(19,[(0,0,3),(0,3,4),(1,2,6)]),(21,[(3,0,4),(0,1,2)]),(25,[(0,0,3)]),(19,[(1,0,1),(0,0,3)]),(19,[(1,0,1),(3,0,3)]),(19,[(0,0,3),(1,1,5)]),(19,[(0,1,4)]),(19,[(1,0,1),(3,0,4)]),(19,[(1,0,1),(0,3,4)]),(19,[(2,1,2)]),(18,[(1,0,1)]),(19,[(1,0,4),(0,3,5),(3,1,6)]),(19,[(3,1,3),(0,4,5)]),(19,[(0,0,1),(2,4,5)]),(19,[(3,0,1),(2,4,5)]),(19,[(3,0,1),(1,1,4)]),(19,[(3,0,4),(1,1,2)]),(19,[(2,1,2),(2,4,5)]),(19,[(0,1,4),(1,2,5)]),(19,[(1,0,1),(0,0,4)]),(14,[(3,0,2),(3,0,4),(0,1,2)]),(21,[(0,1,3)]),(19,[(1,0,1),(2,3,4)]),(23,[(3,1,2)]),(23,[(3,0,2)]),(26,[]),(19,[(1,0,1),(3,2,5)]),(19,[(1,0,4),(0,3,5),(1,1,6)]),(14,[(0,1,2),(2,2,4)]),(19,[(0,0,1),(1,0,1)]),(19,[(0,0,4),(1,1,2)]),(19,[(3,0,4),(2,3,4)]),(27,[]),(19,[(3,0,1)]),(19,[(1,0,1),(3,1,3)]),(14,[(3,0,2),(1,4,5)]),(19,[(0,1,4),(1,0,5),(2,3,6)]),(19,[(3,1,3),(2,4,5),(1,0,6)]),(19,[(0,0,1)]),(19,[(2,1,4)]),(19,[(2,0,2),(1,1,2)]),(19,[(3,0,4),(3,1,3)]),(19,[(1,1,2),(3,0,5)]),(19,[(1,1,2),(0,4,5)]),(19,[(2,1,2),(1,0,5)]),(19,[(2,1,4),(1,0,5)]),(19,[(3,1,4),(1,0,5)]),(19,[(3,1,3),(1,0,4),(0,3,6)]),(19,[(0,3,4),(1,0,5),(0,3,6)]),(14,[(0,1,2),(2,2,4),(1,0,6)]),(5,[(0,1,3)]),(23,[(2,0,2)]),(19,[(0,3,4),(1,0,5),(2,1,6)]),(14,[(1,3,4),(1,0,4),(0,1,6)]),(23,[(3,0,1)]),(19,[(1,0,1),(1,0,4),(0,3,6)]),(25,[(0,0,1),(0,0,3)]),(19,[(1,0,1),(1,0,4)]),(14,[(3,0,2),(2,4,5)]),(19,[(1,0,2),(3,0,3)]),(19,[(1,0,2),(3,2,3)]),(19,[(1,0,2),(2,3,5)]),(19,[(2,0,2),(2,3,5)]),(19,[(2,0,2),(3,0,3)]),(19,[(3,0,3),(1,2,5)]),(19,[(0,0,4),(2,2,5)]),(19,[(1,0,4),(3,1,3)]),(19,[(1,0,1),(3,0,3),(0,3,5)]),(19,[(1,0,1),(3,1,3),(0,3,5)]),(19,[(1,0,1),(3,1,2)]),(19,[(1,0,1),(0,3,5)]),(14,[(0,1,2),(2,3,5),(2,4,5)]),(19,[(0,1,4),(1,0,5),(0,3,6)]),(14,[(0,1,2),(3,0,2),(1,4,6)]),(19,[(1,0,1),(0,3,4),(0,3,5)]),(14,[(0,1,2),(2,3,5),(1,4,6)]),(19,[(3,0,1),(3,1,3)]),(19,[(1,1,2),(2,4,5)]),(19,[(1,0,4),(0,3,4),(1,2,6)]),(19,[(1,1,2),(0,4,5),(1,0,6)]),(9,[(1,0,1)]),(5,[(0,2,3)]),(19,[(3,1,2)]),(23,[(2,0,1)]),(19,[(0,3,4),(1,1,5)]),(19,[(1,0,4),(1,0,1),(0,4,6)]),(19,[(1,0,1),(0,3,4),(2,5,6)]),(19,[(3,0,4),(3,1,3),(1,0,6)]),(19,[(0,3,4),(1,0,5),(0,1,6)]),(19,[(0,3,4),(1,0,5),(1,1,6)]),(19,[(0,3,4),(1,1,5),(3,0,6)]),(19,[(0,0,3),(0,3,4),(1,0,6),(3,1,7)]),(19,[(0,3,4),(1,2,5),(3,1,6)]),(11,[(2,0,2)]),(19,[(1,0,1),(2,0,4)]),(7,[(0,0,3)]),(19,[(3,1,3),(1,4,5)]),(19,[(0,3,4),(0,1,4),(1,0,6)]),(6,[(0,1,2)]),(14,[(2,2,4),(2,3,4)]),(22,[(2,2,3)]),(14,[(0,1,2),(2,2,4),(2,3,4)]),(14,[(0,1,2),(2,3,4),(1,5,6)]),(28,[]),(23,[(1,2,3)]),(19,[(3,0,3),(3,4,5)]),(23,[(0,1,2)]),(23,[(2,1,2)]),(19,[(1,0,1),(3,4,5)]),(19,[(3,0,1),(3,0,4)]),(19,[(0,0,3),(1,1,2)]),(19,[(3,0,3),(1,0,4)]),(19,[(3,0,3),(3,0,4)]),(19,[(3,0,3),(1,1,2)]),(19,[(3,0,4),(2,1,2)]),(19,[(3,0,4),(3,2,3)]),(21,[(3,1,2)]),(19,[(1,1,2),(3,2,3)]),(19,[(1,1,2),(0,3,4)]),(23,[(0,0,2)]),(19,[(3,0,4),(1,0,1),(0,4,6)]),(19,[(1,0,1),(0,4,5),(2,2,6)]),(19,[(1,0,1),(0,3,4),(2,2,6)]),(21,[(1,0,2),(0,1,5)]),(19,[(0,0,3),(0,3,4),(1,1,6)]),(19,[(3,0,3),(0,1,4),(1,0,6)]),(19,[(3,1,2),(3,2,3)]),(19,[(3,1,2),(0,3,4)]),(19,[(0,3,4),(3,1,5)]),(19,[(3,1,3),(1,0,5),(0,4,6)]),(19,[(0,0,3),(0,3,4),(1,0,1),(3,6,7)]),(19,[(0,0,3),(0,3,4),(1,0,1),(1,6,7)]),(19,[(3,1,3),(0,4,5),(1,2,6)]),(19,[(0,0,3),(0,3,4),(1,2,6),(3,1,7)]),(23,[(1,1,2),(3,3,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,20,22,24,25,26,27,28,29,30,33,35,36,37,38,39,40,41,42,43,44,45,46,47,48,50,52,56,58,60],[0,2,16,17,18,19,21,23,31,32,34,49,51,53,54,55,57,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,8589934592,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,281474976710656,1125899906842624,4503599627370496,72057594037927936,288230376151711744,1152921504606846976]
def stop_QM : List Nat := [1,4,65536,131072,262144,524288,2097152,8388608,2147483648,4294967296,17179869184,562949953421312,2251799813685248,9007199254740992,18014398509481984,36028797018963968,144115188075855872,576460752303423488,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 290 290 2097151 43 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,2251800887427584,18014407099420672,144115256795365376,549756076032,4398048608257,35184388866056,281475110928448,2251800887427584,18014407099420672,144115256795365376,549756076032,4398048608257]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,2,1,4,3,5,6,10,13,9,7,8,12,11,14,16],[17,15,20,18,22,25,21,19,26,23,30,24,27,34,33,32],[31,28,48,46,29,42,41,38,35,37,52,43,36,39,45,60],[50,47,56,54,79,40,51,73,44,58]]
def stop_d_2 := dS 4 [0x94d19083]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 290 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 1 = stop_d_2.length := by decide +kernel
def stop_d_3 := dS 85 [0x4825da6e184d3d7218448e7d0240e5e36406d9862406d982443908e964592939084294819084f4d81d1643908e94400d19081494d0871841908e2d6450d1902469a8d908469087fc4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 1) (nx := stop_x_2) (dH stop_P 290 6 [0x122fd00]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 17 = stop_d_3.length := by decide +kernel
def stop_d_4 := dS 798 [0xe7d0162539fb0365390e9245b9fb7165d3d0724519022d245e7d0124500d19012506d0762506d07245390893654878931858931183c5390893458931189a5a8b998625a8b998245a80896e85a8893618508936fc5a8089e845a889318450893fc4507bed3845f2e0338453bd07138503a1380c512e031385086e3138503a3f2d385f4d531d165f4d99316508993ced653918d08365390896d365390a5e3652939080654808e976508e976585593908365592908758539083618508722d6185dbd716185f4d7161852948087185481908365190836585291908165190816e851908168a50881d168a54cf0d71653903638529390804508e9758450a190816533d0871650871684d50866d716500d087118519081b865a808a2d365a81908365a5d0873185190834a655a390836539089836532d087358532d0871e85a808986e85089836fc53960d080651960d0816594d085318594d080765087e2d618595d087118519086b16539abd0625ead0622a5390622a539abd0245ead022a4539022a4539d80806508712a18550d49072550d072185190c9625190c924550d080765087c96185d0d80d2812580d28129a569a8d902569072fc569a81a025a880d28245075ed384508724d286569480876569d9087156908713c5690871385bc082816569a808765a8d9082865087286fc569490871569087118519082816569071385,0x4825dd6e2185025d16e2185485893185d3d532185481c92d02542e39036539032d9e539095e365096d8cd365390e9625d3d076255929390254807388a548e97218548b9721852948190254819033854c481902519022d62548081d28a5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 17) (nx := stop_x_3) (dH stop_P 290 94 [0xaad0eaa131f130f3b02a0e012cf131f12bf0acd12afaa130f124f124f130fd3bd128f127f12ef12df4a4add4a4a129f129f0012bf12cfacd012bf0d00129f0edd0128fd127fd1e0125f126f126facdd0b3b00ac124fdac123f00122faa0123f003123f122faadaa0d00]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 133 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1245 [0x64907122a607122a186c3d07624639d8024539d80624619d80124675d0722a460722a77d46480722a460722a58467884e012468807122a6d803af2d24608068d5366085312a186d808076586d8087161860807162a6480ab56e8650d490532650d053218650d076254907c962607c96218650d07624607c921846d9780c92460b780c92468807c962678880c924603ac92454907c924650d08053660853c961860807c965294805cb660724d28626694807626d9d690716669d9071266907123c6694907126690712186190281626c86907166694807246190281246691a071266907129a67880d281246d0d0cc2812678028164d460cc28129a6780d28124669a807626a8d9028626072862fc669a80724607282fc46072849e246a81a028626a81a0ca2826a80cc28246a8d90282466988071260744d7fd2460535ed384601e053138697d0531386f9d0713846071388a46bc028138464972813846690712f9607ca28138651d028162651d0ca2812678028138460bcd281246bc028124603a28f2d24603a284a246a81a6828246689cd281246687281384651d68281246694808536629480852866690853138648087286569087165d90872816608728163c608728163866908716461a08728166a8087286508702d281666949085316690853118669053138608bb31618669080716649087281660872816186072816386,0x5908716e8608798d3166480873618608736185864c0871618608716188a629087161860871618e861908316519083161861908731660881d316186f0d73161861908031660736385860716380c6071638e86bc0316386bc0803166390803646290807584608e97164629087118461908316460a08716186080716b0d608aa716500d08071660871b86186a808076e86a8d9080366a808736186080736fc6a5d08073665908734a6608734a61865a087365865a08716e865ad908316608731689d6480879836608798365860879816e8632d087316608731699d608983163c6087981b866a8089836508035e536660d0807658660d0871618608071610e694d08053660853e2d61860807e2d6595d0853118608a8d31618695d08071660876b16186076b16386087986b1667b021d245dad021db82460dcd21db82467b07230d5c3d0562e86c3d052e846c3d0762539d8062519d80162675d07622a607622a77d64807622a607622a58]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 133) (nx := stop_x_4) (dH stop_P 290 508 [0x660165f164f0d163f15ef013cfd3d124f160f15ffdd162f00161fdddd15af155f149f144f0f6f160fd3153f151f0d5cd123f36d1076f076f2a1129f315cf02a2ad15bfd11d158f0158f16060dd00330e0156f00f8fd0d0d014cf8a127f18ad100d06126f14bf0152f02a0d0dd00135c605c02a614ef0d014df14cfdd005c68a100aa68ad8a611665a66d3e6d00d0aff0146f001147f148facd0146fd008a0e6d008a8a1100145f102f102f0145f18a0dd616631e00e9600696690e00e0ebfaa6000b9663e4a00aaaa4a4a3b3b013df0ebb141f003b0bbd139fbbbb3b00bd00d1113cf62e03b3bd3b3b13ef138f00d00d0613cfd0e060aff013cf136f00d1113bfac13afacac00e0b0137f13bf13af00e0bd60b001dd1136fac001d11904a9a066f63e4aaaaa0e60e190137fac136fd008a0e6d008a8a110eaa12ef12df0e0133f12cf0012bf125f0122f124f123f101131f9a135fd134fd130f133f128f132faad127f1aa0d0126f131faa060d61daa0aa12ff5ad3131122f66312df012af12df0aaaa660601e6d0d0e012cf12bf128f0125f12af1e0335a8ad127f60306030d8a65a0dd8a06d0d8a08a01e6d60e03635a125f0124f122f0125f124f122f8a5a6d0aff608a00dd8a65ad0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 1255 [0x832fc46b7da8032460983d8e246a8089365a80893646a808998366780e8d3146a80e8d3246eb3903626053bed384606c320d3846056e320d384606a320d38460713800e0c653e01380c46b90713846d9bc031386bc01380c4607320d384607fdd13846190313846390362f9651d036258651d0162e867801380c46bc0120c46d9780313862bf8d31246076d78fd2462b3a31246c803a3f2d26a3d03f2d2463bd0531386d5d06c3138673ed5d031386f8071380c6bcf8031386d5d073138603a3138503a3f2d2f96a3d034a2466811daa7146a86889983460ba80893464808e9536608e953658648080dc36659083b36586592908535865908dc316608c8d31618644e5316186083b3618586083b31618608a6d316186085322d618608c6d316186dbd531618608d6d316186f4d531618608531d168a62948085318608dc31618652d08993166089931613d648089936186089936185861c0899316608993168a692d083161864cf0d53166f0d531d3166f0d99316186f0d089931660853ced61860809936586f0d099316603b363858606c36385860806c3658608e95358460853149d6633d085316608531684d60866d5316600d08531186085c316186080724d366390803653908073662948080766290807658608e97165080e971660800cd71664808076e86b908071666bd080716608a2d7316659087365865929087166,0x29190124619012e8460a1901626e5d0716260712b0d1860a1901246e5d07124633d0716260716284d633d071246071284d46011daa7166066d7162600d07121861901b86261901b8246075ddb82460716267d6071267d46d7d7b0245d0d080d31267863e012467807cd2e846d0d07dd31260d5e312460e6e31246080d3129a6a8b907626a80a2d3626a81903626a8d9032186a8b907246a81903246a81a032186a8080d3246a80a2d3246a5d073218619034a62619034a2465a39036265ab9716265ad93121865a39032465ab9712465a1a3121865a80d312460f6e31246390983626b9798162632d073258632d0712e86487983218698312183c6390983246b97981246480789366078936586078916e860893163c659789316678931618607893584607891e846089313c4678931184607891b8664b0789b84607896b16698312189a6b7d03129a60893164d460893169a6780891b846780896b146a809862e86a898362186098362fc6a80982e846a89832184609]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 133) (nx := stop_x_4) (dH stop_P 362 280 [0x115af0110159f158f0157f0f8f18bf156fd155f0eaa5e0135f134f0183fd11154f153f0e1182fd0e1130f12a0152f151f11150fbb013b010188f8014ffbb0183f14ef14df12a187f4a14a11186f8185f03b182f187f4ad181f4a8a186f4add180fd17ef184f17df0e4a0e1184f8d181f8d14cf0e1180f4a17ff814bf4abb817efd0e117df817cf3b3b8070f8ad8a4a4ad0e4ad3e4addd4a8a683b2abb017bf076fd12a2a1d1015df12a179f3d076f178f2a1177f177f1d66dd6175f10e63311d4a16dfac16cf002a16af000eaa305c168f167f174f121f173f166f15ffd165f0eaa315ffd315ef0172faaaad2eaa15bf159f158f157f156f0d3f0d3f12ef62a16ef016bf169f13df1e02a15df14af0e0120f0dd2ad0150f14ff165fac16dfd16af16cfdd1e8a1e033110e5a8a0076f4e0154f05c16afd0d0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 := dS 631 [0xd3d0536264806c33818648025d218548025d321864801dd3254801dd321864859832186024d532186481c053386480a6d32186480c6d3218648053388a6480d6d32186480531d28a66ad05162648e9532186480dc3218648b9532186480993381860993638586481c09932648099328a64892d0321861c92d01626fb03b36586b9fb53166d3d0532466ad0512461c92d01246fb99316186c8007d31fd26007d31fd2463908cd3653918d0362639096d362629390625480e976260e9762586cbd0e9716648b907626b9bbd07166b926d07626593903626592907258659e97162659b97162648073381860724d321863903621864c480721860722d621860716388a648072188a62948072186e971621864807218e86b97162186481903626190362586291901626190162e8619031638648190321864c19016261901628a648081d32186081d1628a63918d0324639096d3246fb0736586c8390365293902450e9725846b926d07246fb0716e86c8b90716648b90724659390324659e97124659b9712460722d218464c1901246190128a46081d128a46fb7316186390321846e97121846b97121846c81903166481903246190325846]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 133) (nx := stop_x_4) (dH stop_P 396 243 [0x19cf1a3f0eaaac0eaafb068f068f1eaad0eaad0eaa0e068f4eaa2ad2a2aaa2a2aaa2a19af2a193fac199f2a198fdaa2a1a2faa2a193f2a1a2faad192f18ff18ef18cf070f070f1eca3b0d2a0eca2e0caca19ef171f02a8dbb00dbb0170fd08016ef19bf1eca80bbbb19dfcaca16df199fd016cf8a0198fd2e019bf16bf02abb0d16af010ac19af196f2a2a4a015dfbb0169f8ac195faa199f13af0113af194f1168f5a122f19af0d193f198fac197f165f199f1d076f8198f0d197f164faa163f5bd162f161f1196f5c1d195faadd192f160f12a193fdd15ff83b3b03b0191f3b803b0ca0e0d2acaca003b8015cfca80e3b190fcacad15bf018ff0dd03b00118df1d18cf1d103b3b081195b]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 451 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1385 [0x470728123c4707281218474ad07ca282471a072816271a07ca281270728164d24707281629a707e7e28124707ca28129a7780cc281247d0d78028124778028124b9d7d97802812470b78028124778071d281247781a0281247780281249a707cc281247d907281247071d7281247c8a8072826a80728626a807286247a807ca28247a81a028246a878028246698805312788053cb1678802c281247c7d8803124788072816278807ca281271a8807281277888028124788014d2812478807284a24705344d7fd2470744d12460744d281247f9d053138470531388a4705310d1384773d052813847495328138476905312f97053ca1386053ca1382797d05312f97053ca28138772d05313847053cb13847053cb16f97a905281384705ddd28124707281384607281382470728162f9707ca2812f9751d028124678028124f97f807284a24703a281246073a28124703a32812471a687281247687281249a7a8687282460b68728124723d68728124749687281247688872812476853281384768728124f9749053cb14749072812474808532866690853166290852816608532816387690853164729085281647087281650872816461a087281247a80872824608702d28124769080531672908052816749085328167085328161870532816387080bb31660807281660702d28124768087281460536265d587053265d5847,0xd849071627d807162187071622a648d8076247d80725846d807625847d80712184707122a46071622a47d978d8012470b78d80124788053122a7d88807162778d88801247d803a1246d8079b246d849071247d8080536587d8080516e87d808531618708053162a7d80807166d8021d1246d8071ec26480ab53660ab5365860ab516e86490ab531670ab5316187480ab536470ab53658470ab516e8470ab5311847880ab53167490ab5314750d05362649053c9627053c96218750d0536247053c921847c807c92507c962507c96246780c9245e2e0c924588053c9627a98805c92478807c9246f807c92466807c924649053c924708053c9660807c924608531657d66948053627d9d69053167294805286276949053127690531218705339d166c869053167694805324748053cb662905cb16649053cb167053cb1618748053cb6472905cb1647053cb11847480bb36260bb31621870bb3121847c2ec7d03124748072862669071626d90728162707281623c749072816270728162187c807281664807286247690712466907162]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 451) (nx := stop_x_5) (dH stop_P 290 1330 [0x24f64a03a00122f4a10dd3a123f6015ff0e01000e10e01e615ef062e015cf15bf00152f014bf142f3e03311dd012df0060303a0110d10d14ff12cf1014ef11060303a158f06d1660313d159fd158f14a0300dff10d0157fd14df33d14cf60304a1e010e01e61e02e100d0e0d3a03a0012bf0603e4ad4a0e01d014ff3a14cf166d14efaa66d1d1d61139f62e114cf1aa3e65e011dd11002e4a0e014bf0e6d4e612014af3360e0d30e10e32e16035a5a146f212d21311331145fba2ba3121143f1127f142f0dba22baba20e1b0e122147fba21b1d21b1b1141fba0e1301ba0310ba38a20e1122f661141fdd6611d0e131e13d62e1122f05a013ef113cf1137f600122f6d140f3a6d613ff1d1d66136f60e113cf440ddd901113af3366336d0e3110e3166016d30e1139f6a1e0d6a0e06a66000e4a004a4a0def137f6ad664a06a060137f2dd6a1e066010135f0134f4e0132f0aa2200e202e20d4e0131f011df129f133f3e05a8ad0e05a5a2e00e8a0e25a0d08a38a12ef012df0e0d2e0d7e0d8ad8a12bf2e0330124f3d32e0051f08a312af3002e62e0d0e012cf668a60333e606d600d60660e09a0603e60e0d3635a0125f129f128f127f8a25a28a5a0e2d124f05df208a08a00badba08a38a3126f123f25abadba31122f0608a00e3d001e8a110e60d00e6033d3d31e00e8a306af31d051f01e3631e603300e60025b805b2a,0xe3b1e05b5b03b3b6d03b182f01d1610172f3a3a13a0d0d01e10e4f0e1180f1001e10dd171f1901d170f39a2180f0e600d16ff16ef1e36d3110e3661e116df610e310e02e070f61e033006016cf1017cfd0e08a00217bf05df0017df216af2017af20d0e16d8a8a3d008a8a11008ad60169f08a337e060630e0300e961e0332e02e066f61e033000b179f0b0b0a0a22002202e2bb2e00a0a1e011d0e02201001235a5a021e0a01550eac5e0176f0b0b016bf178f177f00d175f7a0b001d0109df1174f16afac173f00101042f1172f8e01be01e10de13e0d2e05e3a103a7e0169f0d4ad4a1e00e3a10112e0112e09d2e01e102e1010016ff114a6616cf6d6be016ef114a5e05a11d114e05ad5a4abe0058f11aa1e090e03e908e9066f066f16ff7a0011d066f066f11d1058f16e60016cf60093e10e4a1aa10e61e14a4a0069960e0661e1d160e12e06a2e06006a6a4a1116cf661e00e6a100d90d4e0169f8a8a2d1e0111e0d61e09a0e62e09a9a1e6061e00e9a1003e26e02e20166f135f0060165f00168f8134f162f129f0127f161f128f7a7a0e07a01010e0220e015ff0015ef060168f2e01e200d2e0220508a020ba38a264e0881e02e4a0e014afb1126f01fb1190106600166f0e0aaaa00132f1e4a04a01e4ad015ff0d2e0164f163f155f0e0131f0125f162f161f0d1e0333a3ad154f130f14a0304a030d3a12ff4ad1,0x4a0aff64a018bf175f10014ad117bf1018af174f13a1e10d0d0dd3a3a0e4f2e3a000e4f17afdd3a3a69183f0d1e0d03b0e01]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1368 [0x806c31660806c3163870803b3658472908053584708e9531647080dc316472908531184708993161847080b2d31660805303d6608539c1660a0853161870805316b0d708aa5316600d0805316708531b861870805c3166480807366080736586290807166080716e86d90807316708073163c75908731660873161860807316187490807316707316386080731638708073658472908071647080716e84708731618470a080716608aa7124604cd7124608071b8661a08073167a80807366080734a66080734a6475a08731660879831660879831647087981b8247a80898324608079831670702d1b8247a8002d3246080702d316706dd3124668080734a476808798314760d08053658760d080516e8760d085316187080531610e760d080716608053e2d660807e2d2461a076b1247a8076b24607986b124795d080531672908056b16708536b161870536b16387080a8d316608076b166087986b1247ba7b07246ba0798b8247021db8245dad021d312470dcd21d312470721db824608531655d6079831ec277b053230d606a31bfd507b8230d50ccd988b12470858b16507988b1247c3d053626068d5362648d80562e8775d053622a7053622a77d748053622a7053622a58749053122a7053122a187c3d0536247068d5324648d8052e84775d05322a4705322a77d474805322a4705322a584748d807626d80762586,0xc5d011d53147685316fd24740e053124768aa71246a81a68032475a1a6831247687981b824768789983147689831249a7a8689832460b071b82470b031249a70ba8032460b0789314768078931471a02dd3124751d68031247007e312466809cd312476806c31384768073138478bd0531247685320d2184723d0532ed12749053aed2470886d531660803b36586d4d08053658734e0805365870803b31660805359d66080acd31660804d5316608004d53167015d5316608015d53167294808053672908053658708e953166080e9531670800cd5316748080536e87080dc3166b9080531676bd08053167080533fd66085327d1660805327d16705310d1660805310d16759085365865929085316759085316e8752d0853161870853161813d748085361860853618586085316185871c0853161874c085316187085316188a708531d3161872908531618708531618e870899316186f0d5316186f0d0853161870805361858708099316608099316187f0d053161870805320d6605363858673d0531638705316380c70531638e8706c31638608053638587]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 451) (nx := stop_x_5) (dH stop_P 401 1541 [0x331e0d06000eaa606d62e02e61a7f2a2a4e612cf6118add0e8a6d6012bf00e61a6f8a6114e6d6602e6d08a1e00e8add008a1e08a8a118a1e0116d8ad66d0e8a33112e3d0030e038a300dd8ad8a1a7fdd00300e06af8ad1a6f68a8a61e3118a199f5a5a3e611d00aa6966d64a9a6116a611665a5a6e63668a06af335a9006aa0e4a666a0e9abe636612af08a38a336630e85e300661a4f0d0e08a0e01a3f05df0021a0f201a2f20116d8a8a3d008a8a11008a8a008ad6019ff08a1e32e0d4e019ff8a8a2d1e0111e0d61e09a0e62e09a9a1e6061e00e9a1e600660e09a2e60e016631019cf19ef128a28a0200dba0319df19bf2ba1ba3119af608a00e3d001e8a110e60d00e600e3d0030e033199f3d0300d66310e01e961e0195f62e0198f9660048f9090aa96199037fbe0197f66196f3e0058f058f3e01e64e0d1e00e9037f037f6d6d0e6093390011000e9002a6691e0058f991e09901e96037f61e200e26e033004e366066f5e0195f0042f3e0221e0be17e001ee2be01e14e03e11e0d2e02e1661229e01e37e0de216617a7a20b0b194f20e0b192f0b0b3e2001e0b0caca2e022017ef0b179f7d6218ffbbbb23b00b18ef6018df20200a018cf218bf1121118af17df0e7a9193f189f5e097d2185f002184f0183f20220182f663e4a2e0b18dfaa4a0e00e0b1e4ad0b0e4a3b3bd0bb2e017cf0ebb0e01ebb18cf5b5b00,0xd3f073f1e20ba2001e200059fd059f1f8f059f1d2f0b4f0b4f1e023d00f6f1f7fd31d1f1f4f017df2dd3d128f01fef3d11ef1f6f1d0fdd031caf1f3fd01cff2e03d1cef33dddddd33d1caf1f2f1f1f20e073fdd0fffd0fff1c9f20e0b4f33d2daaaa1eff2073faad8a8a36caaaa1e8a110eaa331eef223d1e24e0baba1e0baba3e2059f059fd059f1ecf059f1c7f1e2fc131047f311c6f047f311c5f4e2ad2a30e13eaa1ebf0ba1eaad8a8a36caaaa1e8a11aaaa8a8a0eaa36c6c0e32a2a1c1f01eafd1c0f110111bff26608a0e0baba1e0110022e0baba1e01100baba2200baba0e1b0e8a5a501bdfd1e7f201bcf21e7f122e01bbf8a8add4e01baf1e5f0095f22d00dba0031e4f1b9f6060066d001e8a11001e0f1dbfaaaa661d3f660132f0661adf60e2a0e60e01e6d1e6001dff0d0d00aaaa001d7f1d2f17cf1e01b1f1acf2a1c7f1a4f0e0dd1e8a1d6f1cff008a8a113e01e8add8a8ad8a8a00d0059f059f1b8f0d1e01d5f1cef001b0f1abfd011c5f008a1b7f130f1aff160303d1160308a8a31a9f12ff1a8f16ddd0e61b3f3e38c30030e033d1e300dd0d0d0dd1bdf1b9fddd1a9fd1b6f1b2f33d0c1a3f19bf68a0d8a317bf123f0c63124f608a08c2e2a6d61d1d2a2ad2e13e31122f1168a0d8a8c8c312ef33119af1c1fd02a2ad1bff11d0110dd60606d008a8a110e0d0033001bbf606600d60e060e033065e060e,0x130e06a6a00d0033661e0139f1818100058f4a00def210f310e4ad6a4a1e61e14e4a60885e4a884a20ff1e5a00d0e4a0def0e31136f1e4a5e3138f311137f31caca1eba6020e0222e02eaa1e020bf206f000d3f0d3f2a1edf0020020e0aa08a0e0aa205f001e8a110020e0baba1e0baba00ba08a0e0baba1e011000eba0e0224e0ba010e0223e01e0f1fdf134f095f220ef1dff20af0220dfdd8a8a1def8a8a3e0115a5a1ddf5a1dcf08abaaa20cf1dbf0e0047fd08a0e0209f1fcf008a1e08a8a118a0e01daf020e01d9f020e022e0baba1e01100baba2200baba00059f0e8a5a5a38a5a4e059f0e8a0e38a08a2220afbaaad0eaa1d7f2200ba21e0d1d6f0e0ba3d1d5f1e0aa1fbf2023daa1fafd22001fdfbaaa1f9f0eaa1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1387 [0x80324607e8d312477804dd31247f3d0731661af3d073127f3d0734a24707c6e31247eb03b362587eb07362587eb07162e8723e78031247004d531384705313800e0c773d051380c47b9053138474906c31384705320d3846053fdd138471c053138470993138184706c3138184705320d3824703b36258f97a9051380c4702b53138470e6d3625864906a313847071380c46bc0313846490731384707313818470713820c47bc031382470736258f9707162e8f9751d0316267803138460bcd31246bc031246bc78031247d9780312f970f8d31246a90f8d3124711e2b531247f82b2c31247076d538fd247f82b731247076d71246a3d780312470c5e312460b6e31246085e7324678f8034a247c803a312603a31626a903a312470a03a124603a1b824603a31b8247a3d03a31247096e31246f1e03a324603a3f2d2467803a31247a803a324603a34a24603a983124773df80531387f80531380c7f806c31386d5d0531386f8073138603a312f965bd0731268803a3126c4d073166c4d0734a247a3d031246a3d073124770d03a324603e073246079839b24703a39b246b4d8c09b2468c03a12468c079b246b2e0e1d7a2460e1d987a1247a8077a24607987a124770d0e1d7a24670d0e1d37a24770d077a24670d0737a247b4d039b246b4d07a124668015d53147685310d9c14763d05310d1476805310d1476811daa53147,0x5a07162e875ad90316275a7316218707316289d75a073258475a0712e8475a731218470731289d475a1a0316275a0cc312475ad90312477803dd312471a0d8d31247780d8d3146480798362707983625870798162e8732d073162707316299d709831623c7597983162779831621870798325847079812e84732d07312470731299d470983123c475979831247798312184707981b86274b0798b8247b7d073124707983e8e247078931660789316474b0789314707891b824707896b124707899831672ad0798b82470983164d24709831629a70c2d3129a60c2d983129a708931249a7780981b8247780c2d3124778089314678089983147c8a8098326a80983626a809836247a4da80983247a80c2d3246a80c2d9832470ba80983247a80893246a808998324788e3d2c31247c9d882b531278858d2b53127882b2c312478805312b0d7883cd531247bad88031247882b7312474b8807b82470a788801247788801b8247d0d788803127d978880312722e7803124702e78031247781a8803127788803129a7a81a880326a87888032477888034a247a4d78031247a4da]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 451) (nx := stop_x_5) (dH stop_P 530 1151 [0x663b3bd2abb03a0112ba047f047f3122df1122bf212d32a230f2ba2ba04bfd04bfd04bf228f2231227f1316c316c1b1b7aba004bf22effb801edf2a094f80e1ba0e0acaca80d0fbbbb80e7a822d1d11c6f111e076f11d1229f1e1217fd145f0e11c4f2a2a11229f12a2a1216f1144f1d2e1d1143f36d1d18c1145fd111c6f01222f1221f111c4f5c1221f0e101c7f6224f8d01c5f076f223f3a0e2ad1d2a2a661140f5c5c0e18c2a2a11d12a2a33113ef1220f3e15a5a112a2a5a5e113df5c5c112a2a113cf2e1d1e10d5a2a2a332a2a8e321ff0d21ef2021df0e4a0e1600d16610081e4a5e32a2a30e82e3110e368664a2aaa2a0e6002e69010212f5a6633621cf4e313312e84a4a30e83e30e83e3d0e4a0eca2e6112e4a114a610e4a92eca5e6193184a21bf4e4a30e85e368664a898de680e6d0ecad866042f1e82a2a213f17ff13bf8900e318114a811be60e80e6182a2a212f8688911e81e113af16611fc1331217fd2047f3110e2a219f32a2a7e3d3215f5e23d0e1d66d2e1663311d32a62e311214f131e1d136611336d12e633116630e13e31e630e83e312e84a4a8830e83300e31180212f11e4a1e388114ad3e37e68800660e02a2e60e0366070f336630e8332e62e3660e30e82e30e83e66e30e8001e31e0110e012e60e0166100110e012e60e016613e33e6886e33e6881e3660e30e2a1e3660e30e1310e0211f,0xd1b0ffb01aff260f13a3a5c14a11d4a105c1aefd3b5b0dfb01125df10105c66d0e1d1d0e15c114a4a11331e5a0252faa01adf256f0b4a0251f258f85b0d1acfbbfb00250f257f823ffd1abfdd1aaf011001105c1a9f4a3a324ff81a8f255f3a24ef4a0e1d1124dfd23ef2a8024cf5b0d3b1fbfb0024bf23cfd01001105c68324af1161e1249f245f23bf0248faa002aaa4a1a7f0b0247f90058f94a04a8244f239f33fb06070fdd8ad8a248f113246f8ad237f4a8a8a4a0e38add8a0e5f1e3dd118a242fd236fd247f0e4add9006241f4a0d1240f4a00e5f0e5f0235f38a8a90058f91037f037f668243f316113242f86d1186688d0e8111e61e1660e1dd88241f0099609001139ad33d9a9a0dff1e5a0dff9a4a4a110e4a61166114e63a4e13ad4a4a237f4a235f883a3a0e4a61a6f0e4ad3a14a4a111e4ad3e4a11d88236f881166d16d860e181188d8115e61e12e60e80e6866161e16d20ff4a6a5a4a4add4a9a4a884a20ff9a9ade4ad20ff4a4a16210f9a1620caca0e104a4a905a814a38234f901011880e682e180e14e60e8234f0185e688233f81e10080dd4e8668830e866000e6180]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1380 [0x1247590712e8474c071218470712188a47190312461903121847190731247081d3121847c807316187480732184707321858472907121847071218e847190316247075dd3124752e073124707354d12470a0716218707162b0d60a071218470712b0d46c80aa71260aa716260aa7162470bd0aa7124705cdaa71247c5d0aa71247011daa7124700d071626071b862187071b821847d7d0b824546d07b824607ecdb824616d07b8246c87b071267b0716267b07162477b0724c0d64b7b072461a0731218707312f9e4707312189a7780aa1246787b01246780cc1b824778080d31247d0d0cc3126780f4e312477824e0312470ad97801247d97801b8247d97807cd3247d9780348e247d978012e847780a2d312477808d031267808d0312477803123ae6d928d0312470a0b78012470b7801b8247d0d0b0312470b03124b9d77807dd312470b78089314778071d1b8247780b5e31247d0d071d31247b3d0cc31247b3dd903124778076e312477803164d46784bd0312470cc3129a60780d312470a2d73124708d073126071d71b8247071d31249a7a80762e86a8d903626a80736218707362fc6a8072e846a8073218470732fc46a81a03626a80cc3246a8d903246a8d978032470ba87803247a8071d3246a5d073626590734a6270734a62187590734a2470734a21847d978034a2470b78034a247b3d78034a2475a07362587,0x35d3162187e4d5316218771e053124763d83d0531675ad83d0531674b05310d14705310d9c16705310d54d147026e354d124702c354d12478bd0531627053149d627e5d05316274905312b0d705312b0d187053149d247e5d053124733d053162705316284d733d05312470531284d47011d53166011d531647011daa53167066d53162700d4905312700d05312187053139e24705c316218705c312184705316267d70531267d47038d53166038d531647c8007d3126007d312460724d36263903625390736262948076262907625860e971626480762e86b90716260a2d731627484907326590736258759290716275907162e870798d316270731638187480732186480736218707362185874c0716218707162188a729071621870716218e87190316261903162187190731627081d3162187d90731218707312183c706dd31626fb073166390324539073246c80736586390362462907258460e9716247b9071246c80716e8648072e846b907162470798d312475907325847592907]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 451) (nx := stop_x_5) (dH stop_P 610 1534 [0xe14a003a3a0027efdd0033001bbf061e0660dd61600d211f0e0ca00eca1e01eca001bafca27cf0ca05e0bd02a0b0d04a4ad3a1b9f01904a06d1de01e11e0276f2e01e18e02e12e010e60110e0600113e0111e02a900e9003e4a1e0aaaa0660110e01e6d3e060e01e086f6000e086f60e04e60e4a00e4a066004e0bd4a1e0aa4a0064a0609d0661e0d091e0662e962e02e900661e960990e1268f25df01105c330e1245f5e01e10092e00e92e00e909902a2a09a15af275f5a5a2a2a2e1159f5ad815a0e1900d2a190902a9273f02a911ff011d01015a5a4a4a1e38833113a13112a2a331e11e32a2a3271f9a4a241f90272f3270fd35a5a04a4a90105a5ad1d3111e81e1812a2a811158f81e182a2a882e1157f826ff0d267f1156f25cf266f105c6630e8332e4a060881e103a0883ad001b8f3a23ff0eca08800113a3a1810e2f1b7f826bf3a154f0e10e3a11e8d5eca880800110d1d1b6f23ef4acaca0e2a0eca880ca0e80e6f881ebb80e6f1b5f4a8bb153f823df1e0110100d0123cfca1e0110268fd123bf2a82a0eca1e2a0ca0e2a0e6f3b3b2a2a8663b151f2a23af2e181668d114ff1e12e3a1880e2a0e80e2a0110e82e114df8d3e2a13a1881114cf881e11e8d5e2a0808110905a9a4a4a881e11e4a5a2e4a00e81e00e2a02a01b4f8265f0b002e2a1b3f011001d10d11b2f0100110d1190105a9a6a10d1b1fbb5b0,0x8f4a8aa81e4a60e84a84a4a0e84a2b9fd1d7f02abb0d1d6fd0110d1d5f3a0010114a4a1d4f332b6f12b1f2a7f18c62a2ad2a2b3f2b0f2a6f2a3f4a4aaaaa85e4a256f2e4ad4a4a02a0b02aff2adf2abf2a1d3f801c7f4abb0d2aaf81d2f85a1d2a5f11d1f018afd32aef10d161fd2a4f2a2f2acf1d0f01d2a9f11cff10d1001c5fd2a8f3ad1cef5c28cfdddd287f27bf5c5c1cdf5c1c8f190f160f5c5c0e097f2a4f15cdddd1ccf1326cf264f1cbf105a1d1d5c1caf0e126bf260f4a114a11255f32e84a4a30e83e30e80e3629ff129af66110e3290f11331003e311be082a2a81e0188f2e082a2a81e00f7f2e0dcadca001e2a0e01e3b02a25ff254fcaca0e066008029ef03e3b0e0d2a0d2a2e02a2a2e029df81e088232f225f801c2f8297f28ff8187f08eca1e00e8d080e03b3b801c1f1e00e3b29cf19d00111c0f296f28ef1e026af2e025ef253fd1e0fbfb001100800110299f0e0d10e00e808088076f298f00eca088dd00295f28df110166d03b0d010d0105a1293f10d328ef01145f292f291f28df5c5c284f27af5c5c186f15df110e097f292f15c226fdd13269f263f10811d5c1028cf101d6069028bf8803b3b0d28af8801289f11bff10d0101288f1dddddd1bef1279f010e4a331014ad11bdf0281f285f0e00eca00eca0e03a3a01e3a0d281f01bcfcad01d1027ff0e02eca001e101eca1d27ff0110e0114e0,0xe7a310e7a551fb0e20059f8a5110e3caca21e9f286f5220caca011211285f283f20282f1e8f0101231281f1e7f280f00123127ff20e0111e01127ef0027df0521e6fca02095f27cf1e5f22ba31014a09df11e4f01042f1100278f00277f20e0111e03e6336d3e3111e30e11e366336d2e3110e3113312a0e8002a2a101f0e80b0e2a101f1e3f82b5f0b167f4a2a029ef3e02c1f5e01e2f082baf2b4f8191f2e0d1e01eca80f7f2e0dcadca0881e02e80801e1fbb08262f25af3eca0e0086f8100f0e8100f1e0f82aff008801e0b2c0fcaca0808d080e00e801dff2b9f80e01ebb2bff11dd0ccf2e3a0ccfd1e0330ccf0ccf1def0ccf1ddf2b8f2aef1108080800e82bdf001dbf82adfca0e0880299fd0e026ef2e01daf2b7f2acf00261f259fd03a3ad1e0fbfb0026df01105c1d]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 787 [0x7480e9536270e95362587cbd0e953167480dc362648b9053627b9bbd053167b926d05362705310d27d1675903b3625875929053258759e9531627590dc3162759b953162706c3163818752d0531638705316a9e187053163813d70c8d316218748053381864892e03218620e48053218748099532187481b0321864881e05321874807532187480536381870536381858703b3621858703b31621871c05316387481c05321870a6d31621874c4805321874c1c0516270531679e18705322d621870c6d31621870531689e18705316388a7480532188a70d6d3162187480531d321870531d1628a729480532187e95316218748053218e870dc3162187b9531621874809936260993625860993163860993163818752d09931627099316213d7480993218648099362187099362185871c0993162709931628a792d03162187fb0536586c803b365860e95325847b926d053247fb05316e87c8b905316748b90532475903b32584759e9531247590dc3124759b95312470c8d31218470a6d31218474c1c05124705322d218470c6d31218470d6d31218470531d128a4752d0993124709931213d471c099312470993128a4792d03121847fb53161860533818584703b3218584703b3121847e9531218470dc3121847b953121847099325846c809931618748099321847099321858470f6d3162187005d536258705d53162187,0x15e86d53167c4e0536586015d04d5316]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 451) (nx := stop_x_5) (dH stop_P 711 552 [0x2b8f51209f01102b7f50332e3f36c4e21b11e23100103df31208f222dcfac2d9fac2eaa2a2d2faaaadaa2b6f0eba6e2068f068f0eaafb068f068f0eaa03df068f068faadd4eaa2a7a03df03dffb0eaa2a0eaafb068f068f0eaadd1e068faa4a2eaa2a4aaaaa2d2d0eaa2ababa0e2059f2d1fbaba01edf03df094f8206f80103df31205f2dcf013d2d0f2dbfaa01d105c1204fac2b3f7a22dafaa2d5f2177f102d6f0e7a1b1201177f0109df12b2f203f5a1d31202f0e7a1b125a127f2d9f312b1f027ad2d7faa2d8f2cff2b0f2d3f01d31200fac2d7faa2a3fdd2a2f1fef095f2aff1fdf02d5f1d2aef552047f0baa2d4f0b2adf2d3f01d311fcf0d2acf552a2a0b0b03df1e0b2a1e03df83e2acaca80d0fbbbb80d0f1eff03df82e2a2d1f2a30e13e32d2f36c1fbf33103dfaa1fafaa2a2ad2a2d0f2cffaaaa03df03df2cef2a3f86e03dfaa2aaa1f9f80d0fd03df03df5b1f8f8d2cdf1f7f1331d0cff2a2f1f6f5a1dd11f5f31eaa2ccfaa29ff073f073f3b0e2001e21e2a02a1e0d2a29cf001eaf29bf03129af2cbf21299f20d12298f22d0296f010295f013101105c1102c9f0101042f1294f81310131d291f33103dfaa2c8f13310cff291f5a1d13120e073f1132c7f3290fba5e2ba04bf2aba02a042f880131128ef0013128df2a2a82acaca2a04bf3b3b2a2a804bf04bf36c1d2a82aaa82a804bf2a5b80e7a316e7a,0x1e20e02eca0a21e02c0f06220ef2d5f2bff07a020df2bef08a2a2a2e020cf82d4f0b002e2a2bdf02d3f60e2d2bcf060e02bbf060e0059f8a8a20bf02a2b9f20af]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4)))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 820 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1444 [0x532816748053286240869053124769053162408290528162408053281218408c8053ca12797d053124705359e2464ad053ca282408053cb166053cb1647a1d052816270528179d24705c7e281247035d28124602c28124606a3ca1247c80bb31260bb316260bb316247c7d0312460bb3ca1247c80728126c80728124707281626072816247e9d0728124707ca2812473ad0712460719fd2461a0728124707281249a77802812467807281247014d281246a8072824607284a246cad0281246cad072812475a07281247073ca124788053281620888053ca28120872d880531240888053cb12408a988052812408880512d28124088806a32812408880bb31247880bb328124088807281247880732812408eb0728124705344d124705344d2812408053281384705328138240805328162f908053ca12f97053ca2812f90872d053124f908053cb124f908a90528124f9080728124f97f80bb31247f80bb32812408f807281247f80732812408a1d68528124768728124623d68532812408496853281240868053ca1240868053cb147680bb3124768072812476888532812408685328124f90849053281240808532816608532816470872812460805328167080bb31247080728124768085328147034d28124601d0536258705316265d701d0532584701d05362584080531265d4705316265d4089bd0512469bd05281247,0xf1d316260f1d316247a2e0312460f1d31ec260f1d31230d60f1d8b12460531ded660731fed24713e0731247079831db240808531db66053db230d648d8053627d805362587d805162e87d84905316208d805316218080531622a748d805362408d805325847d80536258408d80512e847d805162e8408d80531218408053122a470531622a408d8051dfd247d80516291d7c8d807126d8071626d8071624762dd80712474bd807124778d801246d88805316208a9d8880512408d888071247d8f8071247d80539b247d8057a1247d868071247d84905312408d808053167d808071247bad8071247d80531ec27d8058b1247d8071db2474b078d531240868078d53124080ab531660ab531647025eab5312408880ab5312408680ab53147c8053c926053c9626053c96247a905c924607c924588053c9247f8053c924768053c924708053c9247071c924605316257d70531257d4705316257d408ac085316606a319d124707319d124705318e246053129e26c8034d3126034d31626034d316247d2e031246c805339d12705339d124748053286276905316272905281627490532816208053281621808c80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 820) (nx := stop_x_6) (dH stop_P 290 3829 [0x2f1343114bf13bf500128f20107214ffd703a33a3114af511d1d0117d72277200e5110f0f0e15522d002100f0f1149f0d36a711771130dd0409a1739a310d34d020e101010d1d1d3e604041d66d1e141e1d0e131660e1313af61e14e31e12e39930e0330e10e031e1eaea13e3901404ea3366336d0e3110e31662e3048f930e0330e14433dd2e3190140044d5e0556e06a6a5220dee0d6ad6a3e0d2e01e313ef313df0124f8e03d36ad213bf6a06a06a3d525206a06a02006a1726a246e02002139f0e201e20be3001e6a3118331e03e6a343e02e4a03313cf313af30e0124f331e00e6a309ff3311138f334e04408bf34002d0e5020d6a06a36ad22572d38d5204004400d2e0d8e0dae01e06afce0131f006af012af2d22e0eb2e02e32002e7a2e0d1e0552e0d2e01e06af1e0130f006af3e505222e0dd07ee0d669a3e0d2e03300e630124f3e0051f09a3d3200d0ba1e0d0e02e300127f0300126f03d2d22e0206e322deb00e21e0d63e32e01e9a6110e34e044eaea41e0d62e060330e63124f334e00e9a309ef66110e31e0051f0343d41e056e0d0302e50e20cee01e4de01e28e07e7a3e00e28e072123f20285b5b4e21e14e2d20100e1332e3a122e3a7e27e020e070a0a26e022a5b5b1e7a270a0a772122f03ee21104041e32e1420e1ae20122d317e21e01e47e203ee55e21e4221e01e55e00e303e4001e11e01e41e0,0x118e01e1434412e017e0048f0d2e01117ef17af0016bf01b1b3417bf4163f149f001e143ae008cf08cf6693e0048f1e02e63e0048f1e09960b5f9be0040f2e04de0048f048fae008cf6693e0058f058f0048f1e02e63e0990e00e048f99607df91d1d08cf08cf0e14173f416af60e41b4162f1142f12ff4461e100170f100910030e1096f1344010d1d0109010d1d660e11e4172f0e41b42e61141f640e60dee0161f3147f37e0440dddd445e01e3dd33e0d4d40e00e4169f043e04000e430bdf4d11d443e02e308bfd30bee01e400e43e040160f1137e04e40d10dd010d1e0d2e4d2e4058f441e6140f4a0012ef63e40e0f449e048f090e00e690bee01e44e04004015ff11146f7e04e409ee01e38e03e38e03e3001e1b5e00e1b41e0058f044e0403e1b1134e04e30e6430e43411331e41e6112e390031e43447e09082e0111e0110e01e103e140883e1022167fd738164f2e50115021113f8163f1e0711305df7110d17310139f50042d55160f401831160f400440182a2ad115e600890098e183640040e6d0e6d66d6dd6d33131313cf611e600138f900940044096f61e183140044004336630e13112e32e133001900115df15cf1e13312204404e20e0d2119e24e1d116e202e31d02128f222e1155f1152fbaddd0e7a211d11e20d2f10d2f0d2f5e114cf2e12d50e122e1128f01154f151f22150f05a09a14ef1040d,0x9cf19bf2e010d6e01133123a3a211d0e0196f00770e03a3a0100135f012bf114e00e3a1e2195fd738188f12af5203a003a3a00128f201072194fd703a33a318ff187f129f7a00199f071e012e0cb03e100186f1e10e0200d08e7a00a072193f0198f077a090044f2a185f7aae0184f00f1f168f156f03ee0443342442dd0183f133f2e01019077192f771132f1e055704042191f0434318ef181f1e02072e0113e07e12013e05500776e07153f1e02e74e04433426a5a209ee01e701ee01e78e01e0a5f7a000a090114f8180f00d2e016e0d9e038a38ade0d2d25e021e01e324e0d1e0112e015e0d0e038a38a1e0167f214ff2139fd2e7a5e01e5114e03a3a1e514e0444e00e40e01e522440016e0440e00e400442209ee01e4de01e57e04e40bee01e4de0166f1137e04e47e02082e03e13e01e140881424213ee05e1003ee13e0d1e03e3a6e05e3a1be0127f083d31e04e3a10112e06e2a2e04e10e03e101e140881136683d309ee0165f1138e05a5a11d446e01e08bf5a37e09082e03e10e01e101e140882e103ee016ef2e0338e01e130b1f10186f5e01e11e610e0186f18e01e1011001611300110e014e01e11e610186f3e0d8e0dde0d3ad3a16df2e0333e0131f0126f0d3d31e01e3a30a3f30d12e0112e0048fd9e0dd4e017ff3a17cf3a00170f4d416cf033164f314af300130f06138f3d3113e0111e01101100161,0x2e92e00e9001e900e9320206a6a31720200d2d023a3a1d02ee3a1e10e3a200210011331d2d2e211e01e3200eeb220e0202dd2e14d6e15a2e13a1e141b4f1121b3fd00223a17112020431d11705df05df01b3f07506a6a1e00eeb22d0e20e42415ee01adf116e04e12003ee13e0d04ee05e3a18e01acf3a3a2e01a2f0d2d21e04e3a20112e0112e09dde02e101e141e01abf111a8f1127a7a1a3f2d2be01e49e01a7f1125e00e42ae0449e0d10dd01091e01e4d2e4d4e41a6f111a5f1a4f001a1f90090e411d066f066fd120a5f0a5f10a5f0e1d114e7a001a3f90097e15e2058f0e1d1121e12e29920e0224420e020e42074f074f11e29e0d6a6a1e21e0212d221e03e6a241e0d7a8e0d9a9a24e07a110e21e04e9a201ee0100996e04e44e0be42e61e090e00e91e09901e41e01e53e26e00e311e01e2001a0f2e209ee00e341e03e20550e22e052205229e01e37e001ee20e0d6e09e206ee01e14003e201ee03e103e141e32e10aee01e5de003ee20fee01e57e003ee20bee001ee2003ee14e2de06e317e007ee20112e0114e22e09e101e14008e20aee005ee3448e01e21e00e7a3e00e13e02e11e00e120019af015e00e50019af1be00e7a2e0111e00e13e01e14005100424200e7a220e0197f0e019ff070019df2e0044f0044f00190f02a0018cf0115f00137f1e20200e204e20199f0d8e018bf00f1f00136f012cf1,0x3b01d0f70a0acaca01b7f073b1d8f747e044040022110102e101e14d01771b6f710104341cff57504041b5f221aef03e3a13a1e102d20d021102020bef3e140bef0e11cef111caf102020110110420dd1cdf110e049e0440455222e12e05a5a2e7a003a3a11001e52e10e02e051f8e1300660039e1001adf06e10e03a06ee12e0d4ad04a051fae3a01051f051f001c0f3d3d4a4a003be3a1d1e3a001acf04e3a111e01e10e0110104a09d9dd091e1051f4e11c9f113661c5f3d38e14dd0e101abf00e11e011e03e10e00e10112e02e100e600e15e01e900e9001e9004a112e00e900e4a00e903e051f01091e01c8f112e390037e4001aaf00e40e05a11d1e90093d5a31e421c9f5500101b4f27d21a8f01011a7f10e51d6611d3e130aff0aff66110e6001c5f90097e11a6f611661e140e30e13110e3660e12e399301c6f0331e1d132e11a5f610e3115df310056e0d030e02e54e22e03e31e045e03e11e05e14e23e02e1000e30e6a1e3006a6a3111c5f0e30096a6a34000e6a01a4f06a331e0334d2040751b3f221a3f04042d8ad22331c0f8a32d1e202112200ba8adba0e201a2f08a23e33e033d6330e9a1e3009a9a6110e390030e9a1e601a1f09a336e0990630e0301e91e033001bef600e15e04400d90e30048f92e054e0d030e021e01e50e22e03e31e015e04404524e02e54e22e03e31e01e61e093e03e90660099,0x114e2de06e317e005ee20112e0114e22e09e101e14007e209ee003ee3448e01e20fee01e57e003ee2be001ee1de005ee209ee01e5de007ee2001e29e09eaabe005ee24e04e63e0465e01e2a66002a4e60e09001e69099001e908e64e04e94e00e94407df90040931e69922001e2ce07eaabe004ee20bee01e5de01e2001ee7a20b0b1e5f20e0b1d7f0b0b3e2021bdf20b2e270b1e2f7222a044f044f2a0e06e2d0b1e23b3b0e0bbbb4e01d6fbbbb01c4f0e02d0bb2e01bcf0bb2e07bb1e1f72285b5b81e01e100d003a3a01002201c3f03a1bbf03a0072e3a0021d5f05df520101baf271e0f21b1f010101201311d4f1c2f01011b9f271dff21b0f1e13a3a00a1e102d20d02dd02020bef3a1131310bef2e3a1d3f3a3a02020bef1c1fdd0e7a91dcf1d2f70a0a71b8f2791d9f702d1e07a8e01d1f3b3b0e0270a0a7d03b6e0222a5b5b2a03b3b2bb]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1418 [0x2408680532ed1240868036e31247fad490531240868065e531240868053aed24787d080531674808053660805365860805316587a7d0805316729080531670805316e8708059dd31675908531660853161860805316187490805316705316386080531638708053658472908053164080805316e8408085316184741d08053167080b2d31247080590d31670805303d24708539c1247053b7e12470a0805316708aa53124704cd531247080531b8670805c31247080731660807316470a0807124708071b82471a0807312408a808073247080734a2475a087312470879831247080798312408b3d07312470702d31247080702d3124087bd073124736d0731247053eed246050ed1246680807314760d0805316760d0807124708053e2d247076b1246080536b167080a8d3124708076b1247d0e0531260531255d605316255d70531255d4705316255d40805367e1247ba7b053247ba07b8246ba0798312408021d312460721d31247ba0853166b0e05312606a31ec260731ec2606a31ec2470731ec2470531bfd26053b8230d606a31230d60731230d60577e1246053158e260531a8e260547e1246c805d2d12605d2d162605d2d1624705d2d1ec2605d2d1230d6c8058b126058b1626058b162470557e8b124706a8b12460ccd8b12466858b12460858b12460590d8b1247078b1246058b1ec26058b1230d6c80f1d3126,0x8c70d052468c059b246b4d8cf8012478cf80712478c0539b247c8057a126057a162606a7a12460e1d7a1246077a1246f80e1d7a124770d057a246057a9b246f80e1d31247f80e1d37a12408f8077a1247f80737a1240870d0537a2478c057a1247c8d1d03126d1d031626075e31246d1d70d03246d1d039b246d1d07a1246d1d037a1247b4df8031247680f6d3124704e0531247680b2d3124768088d5312408b3e68053124086805d531247f7d0531247f7d680531240868035d312472bd05312472bd68053124086805303d24768539c1247680539c1240863d053124763d68053124086805319ed240868aa531247c5d05312476805315fd24086805c312470a6807124768071b82471a6807312408680731249a08a868073247680734a2475a6873124768798312476807983124080b07312470b6807312408072dd31247688807312408680e6d3124768073124f90802cd73124723d6807312408680531384768066e312470a4905312408490531b8240849073124705320d2464968073124086805320d247496805320d24084968531218408053178e2623d72d0531240872d490531]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 820) (nx := stop_x_6) (dH stop_P 488 3664 [0x1eff10ee2be04e341e0ae22e051e205ae00e92e051e0554e034340e055042425e01f5f995e01edf7a5e20053f9ce02a6693e0058f058f01e64e0d1e00e961f4f91e01ebf16e049e01f3f1f0f009900d90366931eef141e8f94037f09ee0d1e0d66d3e0037f2e0333e00e633e0037f2e01bff1e099037f037f31e0d001e2a1e00e91e00e32e02a6691e0037f992e00e31e090902e93037f322be01e37e001ee21e0d7e01e9f0ae20dee0de20be51e209ee04e37e003ee210ee088662a09cf2e0331e01e631e01bef2e02a3d309ee06e34005e209ee03e2a02a2a66460336e60116e208ee01ecf3e317e007ee208ee03e100ee01ebf3e121e0d2e04e122e0d17e001ee1018e005ee209ee0d04e1001ee11e02a2e010e03e109ee01e5de005ee54e2de07e37e005ee20fee01e57e003ee209ee01e5de003ee20dee0de2003ee14e201ee06e317e005ee20112e0114e22e0be101e14007e211ee01e57e003ee2be001ee1de005ee20bee001ee2003ee54e201ee07e3ce01e9f02ee20552e0554e2ce07e3001e20553e20e055e00e7a2e0551e0393901e5209ee03e38e005ee20aee008cf08cf6693e0116f2e03300e637e042e093d309ee01e3de002ee22e0d505ee01e5de002ee20e015e02992e0550e02e901e520aee008cf08cf6693e0048f2e03300e637e042e093d30fee01e57e005ee20bee01e5de007ee20bee0de2001ee1,0x213f333e6d1e60130f066210f613e60e10e61e0d60e06062e09a9a1e6061e00e9a41e03300d62e0d61e0d6064e0aaaa60600662e02e620ff1e6069067e09664620cf400d612ff68141fff611810e6d64a664a0e9a60066012ef00e620ef9a2e66a644601fef060e46620bf9a5e603e6900dd3e00e9a208f2e09a1e09a9a81180208f1e00e9a1e01e9a40033d631e630e9a3311334433444e30030e039a340e04dbdbdddb9ad1e0300e09ef66db9ad69a9a61e3116a207f0e9a1f6f0e5a4343d366207f9a09ef3341fdf5a1e31e630e9a332e6110e390034430e039a9a0e3dbdb9ad81186a0e9a90090e300e0a0f466db9ad69a9a60e39a9a125f4040e3d36612df09a39a0a0f40e681e6860c0e8334e600890094000e8640110e36630e8332e60e39930e0334430e030e433d81e309ee01e5de003ee209ee01e5de002ee21e6d330030124f033d3e62e02d8ad2233202f8a32d2e202111e20200ba8ad8a0e20201f08a23e31e23e033d6330e9a1e3009a9a6110e390030e9a1e60200f09a1e35e0d7a8e0d9a9a24e07a110e21e04e9a20dee0d669a3e0d2e03300e635e042e09a3d3200d0ba1e0d0e02e3001f8f03001f7f032d0e22e0221e022d0200e21e0d63e32e01e9a6110e31e04e9a41e0d62e0600e32e030e033d0e60e31e01e9a30a0f30dee001ee2000ee59e205ee01e3de009ee21e01e50e2002e2ce07e3001e200,0xbaddba2230f22cf20e069f3d9e069f3223f069fd7bdba22b2e2204f21faf1e37e2d208a08a2e3dd33222f0eba6e21c2f2129f1e327bd0e22b3e2ba23221f0e2ba1e212af22ba5e20d0ba28a00ba1e32b2ba0a2ba7e0a22d0a22d1d1ba1d10e0a2081f313d7e081f0e1220f1ba0e2b22ba222b3e212128f1e37e2d208a08a2e3dd3321ff22e2b1e22b1e2134f0eba7e2121f9f1e32e2035f035f1e207a0ba238fba2e04bfd0e04bf21ef0e7a2000eba7a007a0a3e7a0e0a7a00dba8a21df235f132f1125022d0501eba3d21cf0e011222b2b220e7a552000eba55ba00dba2e1bd0e1b21bf0e52073f0e50eba0e0baba1e011004c224e0233f8a00e3006e51e0d61e0664e07117061e04e9a4001eba00e4c0e7a0232f05e8a30eba1e00e52231f8a52110e528a521e0d7a4e07a4e0711707a1e04e9a40055d51c1e02e1b9a1b0e9a556a55a51e9a0e51c02206a0e9a20024e1b9a1b1b5e9a404224e021af8a8a2d1e01100ba0d001e8a330220022ef201e20e0d7a6e0219f9a9a5e2de0218f9a9a71178e0443344e0d0ba26e03030022bf08a20e0217f0aa2d22e02201e2000a0a3e21e0d60e0600662e01e9a1e6061e04e9a40e0d6d060d8ad08a021af0217f00d8ad8a215f60214f060e3221fd3dd661e031c0f8a00131f0126f08a8a212f3211f20df3d13dd66003202f8a01f7f08a8a320af32e02e6d0608add66216f668a6,0x34330275fd6a13af01083e4a30e83882e390034000e433d85e3010113ef31275f6ad0c81e23d3d220e2b1e213bf0e29e52e2151f216e30e6a0e30e7a6a6a5e7a30a3e6a3433ca207570d05723caca9007200c2eca880c0e81e3661c5f138f33669980e0894480e02e84ec80bee01e701ee00e728e01e04bf213df33664a06a08c17e01e21e027a27225e0204bf281e27a7a2273f7a22552552d9e2de07e37e003ee2272f113151f6a06a306a6a0206a075139f8305df4550d726a247e31e03118331e03e6a34002040751b3f2271f0406a6a3172026e01e21e0212d221e03e6a240e22e0baba1e00a0a0e20035f2e08a8a3302200d200e2000a20eba265f260fba5eaa22afaa1e2252f3e2137f7e20a0abe2035f06ee22e0264f0ba09bfaa00d3e09bfaa00229f09bfd1e02ba257f2251f246f21c4f1e01eaa2d002ba0a2241f23cf2206f001eaa2000e20e01e26e030300d08a20020022e00e2250f21e00e2001e20a0a1e2000eba2e0baba1e0baba008a020e0d2e0d8a00e3002200dd00e200dd00ddba2e8a228f8a8a256f24bf008a0135f012bf118a1fbf1e02004e8a228a8add8a228ad0e8a1e0d2e0ba030300d08a00227f0117fd3e02255f24af001c3f1e0d002123ef205f0e02eba0e022ba0d05e8a30eba1e0ba2ba2dbad1eba2ba2dbad2000e2d2babaddba1e29e3224f301ee22b8e20ce20d20d2bad2dd20dd0dd,0xee21e55e211ee3290f301ee21e55e211ee328ff13e21e15e21e15e2be32e1331e128ff10e3663110e312e39933d6331e1d12e32e19c316e051e03e51e04e6a47e022003e5225e0443348e061e07117661e04e6a40e028ef1e0d00067f067f1b0e6a55051e01e51e4004067f067f1b0e6a5e5200240044330e5a555a46e050050e04e51e04e6a48e051e06e7a5e044334005052be07a1e071177a7a1e04e6a4001e1c0d0055001c6a118f0e6a775544002e6a028bf36a56a6a040e1c0e6a02209ad20024e6a1e0bff0e5ad6a35a11721277e0286f6a6a0e0d3e200ee071170d4e0443340e02d172d270e06a6a3e06001e6a8118661e04e6a42e06a6a1e06006a6a4a11ca661e00e6a41e03300d4a2e00e4a4e0058f058f4a02e4a2e02e4a283f4a11ca660e0994a4a2e0427ff4a400285f142f284f18427af13186a141f281f31181827ef44a4ad6a4a0e6a06066a0140f04a6a6a280f6a4a8118664004427df6a4a6a442e4a03e4a94e00e6a0e0208f006a1e06a6a81180208f1e04e6a4001e4ad6a30e6a3310e34433431e030e036a0e3dbdb6addbdb0d00300e09ff6addb6ad4a0e6a1e3119a207f1e40044334027bf34a4a207f6a09ff30e6a0433dbdb6ad6addb6ad4a3e6a08bf3381189ad9009401e35a5a4a13ff0e3d5a41e4a31182e30094004d6a30e6a0e36a5e313cf633101080e30e6a0e30e7a6a6a5e7a30a3e6a,0x2e22e5de210ee9305ee21e57e203ee55e21e329bf5e31e12e39933d4e63328ff3130e129af312e30e131e12e39933299f6331e1d13e63e3031221e55e24e3d070f35e55e24e3290f070f070f1e20bee0de2003ee54e2de07e37e005ee209ee03e38e003ee20bee01e13e0d2e033061135e042e013d10bee01e13e0d2e033061135e042e013d0e36630e8334e62e3294f630e0330e128ff139c9c830e12e22e501ee3d315ee209ee01e5ce006ee36630e12e3110e312e39930e0330e10e031e19c9c14e3293f0110119c336630e8334e62e3292f630e0330e128ff1339c83e3291f0110119c221e51e21e5ae39d3e3dd303ee21e15e21e32e1428e15e21e30e128ff110cee2ce12e203ee12e21e73e20e7106ee201ee3a101ee21e45e21e3442e23e408ee22e50dee25e527e9305]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1451 [0x88805317ed2408880531b862080ad88053124088805312fd24084b88053b82408a988051b82408880512d1b824088805c312478805c31b824088806a31b824089ad88031247c8880731278807316274b8807312408a988073124080a8807124788071b8247880731b824081a8807312788073129a7788803124778880731240888014d31247a888073247880734a247880798312408a4d0731247074dd31247f3d053166f3d0731247eb05362587eb053162e808b1e0531247eb0731627eb78031247eb880731270731cfd24707bdd124673d053138470531380c4706c3138464905313847053138184773d053138240805313820c40806c31382474905313824080536258f97053162e8f908a905313847053ddd124702b53124f9080e6d3162682e03124606a31384607313846073138247073162f9751d0312467803124f97f802c31247a9f802c312408f82b531247a9f82b5312408045e531247076d531247f805c31247f805c31b82408c8f8073127f80731627a9f8073124080af8071247f8071b8247f80731b8240878f803124778f807312408f8014d31247a8f8073247f80734a247f8079831240832e073124703a31246073a31247f803a31247f80531386f807312f975bd05312688f8073127c4d053166c4d073124770df8073247c80539b260539b62606a39b2460739b246f80739b247c88c051268c051626,0x2b731247c80a071260a0716260a07162470aa71246c8071b826071b8626071b8624707b824c0d64b07b82467b0712461a0731627073164d2470731629a74bd0731247e4e07312470a78012467801b8246780cc31247d0d780312477803124b9d7d9780312477828d0312470b7803124778071d31247b3d7803124778071b8247781a03124778031249a707cc31247d90731247d9780731240828d07312470b7807312408071d731247b3d7807312408014d1b8246c8a807326a8073626a80736247a81a03246a87803246c80734a260734a6260734a624778034a246c85a0731275a07316275a0731624085a071b82475a1a0312475a78031247073dd3124707d8d31247c807983127079831627079831624084b079831240807981b8247a4d079831240807c2d3124707c2d983124080b07983124080789312470789983124082ad0798312408079831f8e240809831249a77809831247a809832465a098312478805318ed24088802c31247a98802c312408a988e3d5312408882b5312478802b5312408a9882b53124088805314fd24088805329d124080a88053162080aa988051240]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 820) (nx := stop_x_6) (dH stop_P 668 4660 [0x12b6f12e6110e60e10d610e4a114a614a4a2aaa0e2a6e64a4a0069960e0699660066941662b5f2a61e1aa900990100112b4f33114a4a3110e30c2e3039f930e0334130e032e10e32a1f3dd35a314a2baf9010132aff332a0f5a0e32a2a30e10e3110e312e39930e0330e10e032e1d131e18114a0e15e614a4a0060e10296f062e12aef15e611e6969d669182a2ad1611881e1146f882a2f0080e2a0e0890e10e082e12adf881e16611929df1295f112acf1336630e10e3110e312e39930e0330e10e039c9c11e3d11d86114a4a3361e1d3316d1dd11e82a1fd33d8d68dca61e39c9c112a4f60e12a6f11e31e631c7f13145f143f0e12acf3182a2a1e12a0f0080e2a0e0890e10e082e1d331d611d2a11311e81e1144f2e13d0e36630e82e3110e32a4f62e329ff63329cf63329af1339c9c34e11e2d1d11e21e3d3e30e12a7f101ee2d2e20a02ee23e1d13661132e11e633112a5f10e32a62e311d13119e28e30e1d104ee2be513e630e83e309cf64e3d82e32e17e71e29e32a3f31e7ce2109ee3d83e4ad6e3003081e300940044dd33448e30e60e309cf62e39933292f291f30e933d2a34e2a0660bee0de2003ee54e2de07e37e005ee209ee03e38e003ee20bee01e2a3e0d2e03300e635e01c6f2e02a3d0e36630e8334e62e3963299f070f30e033290f2a33d81e305ee201ee12e203ee12e21e7226e3101ee204ee3a11e2,0x6c35ba221b2d4f38572522d2203c00a00a0241f0a063f222e0a00a0bb5b0a5b0a0a2d5f0a0e9f0e9fd063f063f0e9f2cdf777a7a220102023ef047f03a06ef3a312ccf22b2211d1fcfc0caf0e122114ef3e15efc0e20e11e0caf12151f2d6f25a5a8e1200211fcfc2e5a135a7e17070114df0d35a71101705df7e0ad0a0a4e3a10e0a16c01ee3a1353355856c50e0a54e3a12e6c1b2a1196c3398e418e1b30e45a5a13311e1b5a914e1b5a30e22b2b7e2a2de11b04ee122d2b2b2e29e1220f7e2a64e1d111e2a5e1d01ee12a7f1d6d2e60e114cfae1220f18c0e11e8c4e2a609095e10d112a2a112caf8c3e12c8fd5e11e3275f8c8c680ec0114bf1101010220f18c335e2a6d62e1d2a2a2cbf1e13a118c4e1886633114af3e1d5e2a65e11e2a3e1279f5c5c2e60e1148f7e12c8f00ee101010d10e8c3e2a3e12a2a10c0e131147fd15a11d1d1d0e10e32a2a2e3110e312e39930e0330e10e032e1d130e190101d332c2f305a3e32c0f1105df3e20e00e2d20d3204e21e5a7007be2115a5a1e318e211220e12bff3e14e200d4e22e11e201e4a1e1661e14a4a006966006690e10e061e1042f042f160e136900990101042f6630e15e32a630e0330e10e032e12b9f12e310e3112e84a4a30e81e30e80e32a3f33000e830e033bc2a30e0333a130e033a3a1332b8f830e1901012b7f33d305a1e4a0e161e14a4a006966006691e,0x80e1661e18662e13131e181e6112f3f2e16e6811662e10c0c4a4a11dd13131c8f161f331e0c90091000e1dd1e15ad5addd12f1f2f0f12eff2ecf1188668181e2a110c5e131160f330c00890098e18d1e1d0e18e60082e12eef160e14e613e69181e2a11d162e188115ff882e9f00890098e1810e62e1661182a2a11d1d65e1096f60e8d00890091e1660e184e600890093e1d2e1617e67e70e7a26e1b3832ebf81e700ee5001ee520e6d60c1e6d60c0c6d334e60660e3869009100116d10110220e3b7094fd2e094f2e6f1e23c001e200a2272bb00285b5b0e21312e5f3a00113a00e25e105e25e11e20e2ad1d2a2a30e15e31131100e18c2a2a0013a11003e12e3112a2a12e32e13300190014110e00e31d5a5a16630e13e3113662e1312a5f60e10e31e10031103091e12a2a34e19e31109ee03e1001ee15e010e04e1240ffcfc112e1f1fcfc0a6f1e12abf1158f3e10efc212e1f0e11e0a6f12bad22e12b1d123ff112e047f22e1f1d0e10b6f0b6f2e10b6f0b6f0e12d3f0e12aafd215af21e123df8e2ade11bde12a9f12dff1b2daf1b1e2a5e12ba221bd1b2d1f0e52ba0e7a5157f0e23e7ad7aba21bad113315ba1e21e2b22b4e7a2d115af11b1b3131d1b1bd1b2d0f0e520eba5521240f0100a6f10a6f1e1312123ff1e1012d7f101310b6f10b6f12cff2e123df16c0e11e6c8e2a95e11b1b1330e133276f6c6c1b86c,0x4cf3e16688104cf04cf9d1295f1312f307f612acf1e1db27cf08bf08bf306f36a335adbdbdddbddb0e9ad81186a27cf60060e30e0d9a9a311f30efdb0e9a305f4a0e9a0e32e9a027bfdb9a0e1f1010e3d27cfdb0e1f0e1f11fdf030df304f331282f0e9ad9090037f911e8f0e037f07df07df609906037f990e1d1d661e166119c12acf11d1d27efd114e61e1281f611660e1dbdb0e4d2eff11d0edb0ddbd90094400e0bdf0e1dbdb0e40bdf4e166111edb1e35a5a4a4ad11dd4e412eefd11dd27dfd4a4add1e40e0f41160e166280f0e4a20ef62e40e0f42e107ee037f66331e62e30e13341332e1366341334e172500720181e2a110c3e131166f330c00890097e13303f300f805a0d305df0005df05df2205df05df0f2f2fcf1d1d2205df05df1e011017207100d0f2f200172315007201732e12ca7a007d7550e175007066f723caca7a0050072071132d7550173150092fbf2200e202a2a22a201866d1e15e60081e68e1813660099018232a2a90092033066f066f31e14e390093e134e1660c2e1661e0c1e67e18660e10e30e109cf5eca0c2e8336683831c9f164f2ebf0c60e08833000e82a002a1001e80e12fbf81866036d86601ca66112faf0e14e600ca1e64e166110e60e106ca6ca09cf1e6d612a2a62f9f2a058f0e2a8e600ca600996600660e2a61e1811058f60099010012a2a2f4f12f2f63e1162f612eaf,0x5e12eef01ee2a12e602e13e062f1e10100102f1f112e4a410169f01d5a11dd2e100114a27dfdd5a4a07ee039f5a904ee01e16e010e03e1003ee13e0d1e03e3a8e05e3a101e3a2e0214f08dd81e03a0e02e3a10112e06e2a2e04e14e01e102e1010881180213f8dd8110ee02f0f112baf5e041e05a5a11d119e05a5ad5ad6630e11e31133111e300660030e10e03111e38e14ad3ad4a4a33d0e3a1e3212f0e3d3a133114e383d32a0033a130e033a3a31166d1d335f3a333f0e163d1811883d3104a4a114a616644a990e4114a6992e611e6114a4a0069960e00e60669966460e1d110e61e1284f61661e1333f11661160e1331f0e6113e61e133114a4a11331331dd112e35a332f113330f3e390030e40e030e1db30e033184e60081e63e1d6e13e63e12e4a31180e30061001d6ad32e6a0e36a330307e32a2a1edb60060e100e0b1f1db130cf60e10e31dbdb0e10b1f1e13113a8e1dd3ad3a320f1edb031cfdb317f8dd82a002a0e300e0a3f1db3a3ad30bf4a0e3a1e3dbdb211fdb20dfdd0e3a0a3f1e131319d1d8118031bf8dd8103a314f1d30af11210fdd131ff031af9034a4a94a04a04a4a2ad11d912e2a27ff00319f0e90e007df9600316f1e966310f4058f94037f64466411283f20ff0e907df91f4f90e164418096f096f309f61661182a110e2a88d0080e2a0e0860e10e080e1313f1130ff1308f65e19c1e81e1,0xa5a0e1039f9d0e0d90e0a7f0e0d332f5fd3111e5a4a4a1e3dd31d1334001039f930e0334130e00e35a5ad5a5a0e32e5adbdb6a6add1cbf175fdd6a6a4a4a6a335a5a3d112f5f30efdbd90091000e5a332e5ad5a11d100490094e5a174f5adbd0e5a4a4a3e5a35a339a9a4a4a33dd9a9a2e35ad113330f3390034130e01e3db31e011e01e2a40e040104039f04001e900944a310f2e2a115e01e900627ff355f6054f054f1e12a2a2f4f11173f2e11e054f10092e12eff135a2e16611660111e054f0e1010d10e06ff01095e12a2ad1132f3f11172f0100e1054f359f15a3e127ef354f182a2a881e160063e1d15a5a134bf2a5e1080e1171f83d3334f113a112a2a1e1054f134af2a1e18811170f333f0e82e2a0e0860e10e01e838d33a3a1349f341f811901006ff1330e62e5a3e30e5a3d630e13310099630e0331130e031130e01e36a348f340f5a5a9a330e5ad5ad5a5a347f4a5a5a4a338118100160061001105e5a16ff5a30e5a6a9a4a33ff5a5a6a10db6ace017e04e104009e2a1e094e00e900e412e062f5e14a00611016ef2e130cf7e2a110e01e63a06ee13e3a1d01062f1e3a1d4e3a1062f062f00215f4a84ad83a1016df2e3a30bf3a15ebc2ad3ebc010e00e4a2a01e10e07e1d81134cf11e3a11062f134af84e1881186686d6116cf130af6e2a6d81e2a001e1d8e12f2f2e1285f0e2f0e2f60e116af6e134af,0xca114a66ca6d65e0dca0e00e1038cf0d10dd1e61e01e1378f6e401d11dd00d61e062e411e6286f4a00219f660e0660e4106ee00e2a6e0380f4e04e2a1005ee2a3e0d2e04ebc9e01eca3a011af0bc6e0217f0ca4ad4a37ff4e00ebc03a4a320f3a02a12e0112e09ca2e0bcbc13e01e2a3e01e2a3a01e2a101eca2a2a4a66ca6d637ef002a110cee0d9e14e012e0d2e11e037df2e01e1de00e2a94e0119f02fbf2a2a4a1e037cf1e0994a31ff90e01be0d00d3e0d60dd996d66d6e9377f6e901e64a4a006601f5f03ee960047e90e010e80e1812a2a054f1e8134cf2a2e1054f216f8d117ff335f1e10113a1101e3a1e2a4e18131e13a03e3a4e2a608063e108112a2a13a3a1135bf06ff1e86e18816683d3117df1315f0100e8110100e84e1812a2a1106ff884e188113668d117cf1314f186635af2e13e6112e60081e67e133661132e13e6330e13130e13e39630e0330e10e031e19c130e1be02faf114a5e05a11371f112e05a367f5a4abe0d05ee0039f039fae02f9f2a2a4a1e0d4e00e039f0376f2a2a370f446e00e039f4a4a366f361f4a2e5ad054f5a40099003e5a179f5a3d3374f10e5a1e2a2e5a35ef06ff06ff1e12a2a2f8f11178fd15a3e1365f35ff1135bf06ff19001100331d1054f0e13e5a01093e12a2ad1131177f5a5a0e15a1e1364f5a054f054f3a3a11dd2f7f2c6f1ccf176f5a115a1e2a11368f35df5,0x3e00e5a03381185e015e5a312fcf2c0f0e5a1e05a5a4e03e1ae01e12e03e12e038ef0e003ee103ebc2e07e3a6e021af0ca4ad4a1e00e3a14e0d0e03e3a2e038df0e0112e06e2a2e01e105e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1466 [0x605303d626c80539c1270539c16274b0539c1240863d0539c1240805310d124705310d9c12408e0e0539c124080539c169e240805354d1247a905354d12408a914e0531240805359d246004d531247e3e053124702c317d1247a964e05312408e3d02c31247c9d02b5312408058d2b5312408a9058d531240802b2c312470a49053162080a0531621808053162b0d70a053121840805312b0d47053162b0d408c80aa531270aa5316270aa53162408a90aa512470bd0aa531240805cdaa5312408c5d0aa5312408011d531247011daa531240800d0531627490531b862080531b862180800d0531624080531b8218408005e53124760e053124705316fd24703cd53124746d053b824716d053b824702c1b8246c805c312605c3162605c316247bad031246c87b0531277b05316277b0531624087b05324c0d74b7b053247a97b051247038d531247f5d06a31247e4d06a31247c8fb073127c8056d73127fb0731247056d73124748073626073625862907162607162e86d907316270731623c749073162759073162707316218736d0731627c8073166480736247073258460736258472907162470712e84607162e847073123c475907312475907316240807312184707316218408d7d031246f5d073124746d073124707316ed24707ecd3124716d0731247048d731247e4d0731247fbd073124707317d1247e3d0731247,0x59053162e808053163818752d05316218080531621813d08480532186480536218705362185870531621858081c05316218084c0531621808053162188a080531d3162180829053162180805316218e808099316260993162187053eed626d3e051626050ed1626a3e031626fb05316603b325846d4d05325847ebd05325847c8053658603b3625847d4d053124703b31624729053258470e953162408b90531247c805316e87480532e8470dc316247b905316240859053258475929053124085905312e840852d0531218408053121813d4081c05312184084c053121840805312188a4080531d312184080993121847c805316187053163818408480532184705321858470531218584082905312184080531218e840809931624709931621840805316218c0d080f6d3162662e031246f5d0531627086d53124705add3166f3e0531247c80b2d31260b2d3162633e031246088d531627015d531247a1d05362587a1d0531621808f7d053179d240805312e9e47005d5316270531621891d08035d3162672e031246e4d0531627048d590d31240883d05316663d83d05312408055e5312475ad83d05312408c805303d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 820) (nx := stop_x_6) (dH stop_P 915 3890 [0xbc2a30e0333a130e033a3a133d81e32a2a63adf060e13a8f111e2ace18639bf2e6110186f3e10be1d2e100e2a60e06602a0809893a7f8091e2a099f1e2a9044f882a2a8668639af61d2f185f2a2a1e02e2a0dee01e2ad0d9e05b5b082a2a85e01d1f2e02a339f327f2a2e0d2a2e02e2a4e03abf81e02e8d080e01e82a0882e6f2cdf8021ef83a4f399f81d0f001e10e01101080989d8091e10b7f5e81180b7f21df83a3f398f8114e00e1d0dee01e100a7f4e034ff1e088118dae01338f326f12e0d12e02e14e0d81e01e83a0805e82e5f2ccf8d0021cf83a2f397f803e3a13a4e2a608063e108112a2a13a3a0e8106ff1e188183324f31182f1323f3366336343f3365e3322f0031130100660031130e03113d2e6ddd83683011001ec100e32e8cec601012d0f14a4a060601d10d01390f385f37bf379fddd1324f1d18c8c34ef342f338383880e8c61cff181f337f321f0110d013dd10ddd0e821bf882e03e102ee0384f04e11e02a2e010e03e12e000ee14e04e100101e15e05e13e0383f0e04e130e0101e12e032e00e11e02e106ee03e2a002a4e4a4e0382f001e2a4e95e02a9099001e9007e4a1e0381f1e0603305e61132e032e01031e0113d7e4a03381188e011d4a12e4a2e0112e04e11e011e03e18e05e14e04e11e010e03e15e00e11e02e101ee03e104e10883d314e0603361e30e05a5a61135e0103003e5a100,0x4e0dd1e01e9007117994e0113312be02e13e25e05e12e02e11e04e125e05e1006630e11e3114e32a630e0330e10e032e1d130e13b0f36e60c2e10c002e65e10c611660e10c660e10e32e13b0f136630e10e3110e311331130e03e39630e0330e10e032e1d130e10c0c1e6110c6e10e38002e68e130c6116612e2a2e03caf0b3c7f082e099f1e82a0e044f099f099f0022af4a3c4f84a3bef3bdf81d7f0b018cf04a2a4a32ff4a4a002a07ebc2ad2a1e4a2a1e0bcbc003adf9e03c9f1e0d0d8e02e85b5b6e0229f083c3f3bcf81d6f2e0833ef32ef80e12e0dcad080b7fce3a010b7f0b7f00228f0b7f83c2f3b9fcaca00ca2e3a00100e3a0e07e3a1d3a11e03a3a003a8f9e0d2e011bf3e01e83a353f2e0d6e0227f083c1f3b8f81e03a33df32df3a10e83a3a11eca054f1e81352fca2e3a054f226f83b3f3a18af33cf3a2e1bc2a80e082a0e3a0e01e838d3113a3a1e10bc82a0800e80e3a1081e3a11eca83a06ff884e3a88332bf306ff225f83b2f3a189f3a32af0c8d5eca0c2e8330c221f83831d5f188f2ebf0c833bc2a80e082a3a180e02e81ec8664addd2e4a345f1e3224f3383e3329f30330133ec32a0033a130e03113d0e38c8c010220fd8c338c39bf02a02add4ad4a03ad10d01dd392f386fddd132bf3ad18c8cdd351f344f33888c8c223f8c222f83831d4f187f33bf328f32e84a4a30e81e30e80e32a3f3883,0x2c2f0e5a1e05a5a002ca7a2073e4f70d0012010d1f1392f230fd03dff073e3f1e01e10e087f001e087fae03131001100391f3a3ad23dff2022ffdd0101042f1390f75d03ddf8e05e047f8e06e11e038ff112fff1d23ddf21e010047f047f0ca5e038ef115e05e16e04e126e038df3a3a2e03dcf03daf7dd74e0113310022ef22002e12038cf711703dbf7dd77a01ee0414e038bf171138af7120101389f0289f1e0dd2e071170289f4e01133124e0d388f289f0028af00095f095f00e0b7e00b0b0e0387f0ca022df3d8f3d7f00b7e020b0b0e01133120bd2d723caca7a0b0072000a00b00bd702203a061f3a33d5f386f22cf095f0b090ca2e020157090920201cc133d4f385f0772e092298e011331775e0776e07fc4e0994e0113312287f0b4f7a7a70220287f00d77020201010eaf90eaf0eaf5e977288f7a993e071178e0113312fef203ee0383f1e120110e02001e1be0381f0042f0e20110e021e0cccc00ee017e04e14e0ce2a1e094e00e900e41ae03e102ee05e1003ee103ebc00ee07e3ace022bf084ad81e04e3a10112e06e2a2e09e103e100881186686d609ee02fdf114a9e01e042f113e04e042f5a4a7e0380f086f086f1e2003e25e0113310e08e7a0e26e037ff0b0b3e2003d1f00b2e070bd7225e011331007a202037ef71173d0f079d9022be037df99220e090079be037cf996e03e20e02e208e22e04e9,0xe05a5a0e0a7f117e05a5a0bbf5a0bbf077017e0267f011e71e05e1553e0267f11e09e11e05e128ef4e01e0a5e00e7a7bb8e00e85b5b0a20a3f3f20e7a1b15010223f2f5067f5a5a2e51000e5a3e510202010135a31313e5a555a55a0e50e0ad1b0e3a067f0e500e52002200210011331067f2e5d2e5a0020e7a33f1f1b13f0f256e0a00ee05e3a1be05085d51e03a0e02e3a109ee005ee1b113e06e1b0e0a6e055d1e00e52e025a524e0113510020172d28e702ee3a10e7caca00ca4e3a1e10e05a00ca4e3a125a3eef5a23edfd1c5a5a9a1105f23e5a7005a075a100120028e5a6ad25a5a6a6a15ee05e1003ee13e0205ee00e71de0232f01e71e04e3a11e1c20022e1b11b1b5e11c53e175e10e71e1c0259f1c3ebf022020027701011c3a0fcf0fcf5e3a1c5231f1c5773e3a03ecf203920201c28cf0bff6a011b5a1c1c259fba1cd1c02206a28cf20029a9a01011c9a0e3f0e3f5e9a28bf1c1010d28cf1c00e3f9a1b128df159042f042f9712152091b1042f991c702201e1c09ad200201011c1c0c0f0c0f3131d0c0f0c0f393f1e709a3110103e8f0c0f5a5a11b5a5a7550aee01e7de01e79e00e042f83e01e78e011331773e00e26e071178e01133101ee03e102e10883d31075837556e0303f1e30e05a5a81135e0103003e5a105a5a1302f7205a5a20205a31301f022020135a5a811cf2028e081185e015e5a31300f,0x411f002101e10110d100a00226e0772e00b7044f0aa009091e03a7f087047f410f0021dcf04e047f00112e06e2a2e09e103e100881180236f840df3faf810dd03a6f040cf3f9f2112522112201e27a70e04bfd2204bf3a4f722caca0e20020a0a200a0022003b3b0022a5b5b0e23a3f22d0101002773d3a2fd2010011007a2042f042f404f2e201e7a2023d042f403fca02dcf409f0097f402f1d35a1d10cff13a1f250522dd33fbf52012515af0405f3d0f4f401f3a0f3f9f5a11d00f3f1339cf0e32e6cec1b31312dbf103df03dfd9d9d1d10e36c6cd39cf8383880e6c1b2202027701011b1b31313f7f1b1b39bf0e75522b2b513e2d0e50e22b2b1e7a3fef1b11eba5be23e7a277a7a709093efbaa9aa93f6f922fb39af770e20e7de270e21e72000a063f77a00a00ad0a03b03bfbdfbfb5b2a5b3f8f3f5f2a063f063ffb399f72772caca770e063f7a1e2000a0a202023d5b0eca20101106f1398f235f201022d2010011013d06ef1397fd331e10e36e2a9d82a99e11b3e1881131b1b83ec33118d1b13dd388234f881e201220233f4f1bcaca2526e0a00ee05e3a1be05085d51e04e3a109ee003ee1b113e06e1b11224e022caca000e56e24e0113517e01e28e011331721e01e71e011005e100be1de01e77e05e15e01e15e05e115ee05e1003ee12e0775e077be00e71be0233f01e71e04e3a108ee00bbf0bbf110bbf8,0xa422f41bf2a222efb3bdf70e2252f22775e271e200ca063f063f00a0241fd063f2e2063f70bb0bbfbdfbfb5b85b421f41af8063f063ffb3bcfcaca77063f063f251f063f246f72772e200a2020223d5bcaca2250f20dd431f0097f419f24ff1d35a1dd10cff13bbf24ef0d21dff2dd3426f12d0d19bfd0428f3d0f4f418f3baf423f24df5a1d1d00f3f133b4f24cf01d01fb13b9f24bf01022d1002023efd03a3dfb3a3b8fd224af116c6c332a8d2adca2a8e3a16c01ee3a16c6c33245f383ec1e03df34e3a16c6c313dd6c336c3f7fd2ad2add03dfd03dfd1d10e36c6cd3b4f886c6c249f6c244f8383554e2de07e37e005ee2112e21e7226e3101ee204ee3a10e20e54e2de07e37e005ee2112e21e73e20e7106ee201ee3a14e2416f2073f073f1412f11e26e30e13b0f10e23fff3e219e2da06ee20bee01e2a5b5b9e0882a2a89e00e042f2a22de0220a0a7224e01eca2abe020e070a0a2024e01eca2000e0a1e02efbca00415f3efb3b003adfcaca007a1e73b001e04bf2a1e0a07e0ad2e0a2e0d2a2e02e2a4e02e80801e82a0882e7f2d8f80239f840ff3fdf81e26e0be25e0113310e0112e06e2a2e09e103e100881180fdf0fdf803df3fcf84e077e03abf0e3b70238f3bde0772a5b5b2a23b414f219d3aaf200205200211237f40ef3fbf5e03a9f00f5f3e021121e020d5e01133100111e071e01101b03e1003a8f11,0x73d3c1fd2255f3a002013a05e2444f2442f2440f439f2438f2435f142cf10cbf0cbf313420f41ff0cbf0cbfd0cbf3bff0eba0e2b2ba2ba20d20209df41ef254f2e2d0d20223d09df41dfca253f2e20ad22434f432f42bf429f1e2daadaa41cfd3e2daadaa3befd71dee200ad1e2700b00b7427f425f0efbaa2aa]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 225 [0xc805319e26c8053d7e127c80f5e3126c80530fd26c8c3e05126c8051ed126c893e031260530fd246051ed1246086d53162703b362586d4d05362587ebd0536258703b31626d4d053162705359d6260acd31626004d531627294805362729053625870e95316274805362e870dc31626b905316270533fd62605327d162748490532605320d6265905362587592905316208]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 820) (nx := stop_x_6) (dH stop_P 1096 689 [0xe1de01e28e06e20729e00a0d1e24e01133100270f22725e009af09af00415fae05b5b3e02e8be026ff0844af437f81e0809df09df8000e20ca6e02026efcaca22d0ca0e02eca70e01eca8001e7a5e02000e2caca020e01eca20e01eca2001103e09af00ee07e3ace026cf0803df436f81e04e3a17a7a1e24e022caca1e20e7a8e25e0113310e073e0205ee01e7be026bf01e75e00efb8112e0775e077be00e71be026af01e71e04e3a101e77e0267f0d1e74e01133100269f0268f771e0095f70fef0b700fbfb0bfb83caf0b80fef265f7427f0b19df00e0b0a000a00772aaaaa2a20b452f1e0b207074e073e03c9f080264f449f7bb8e00e85b5b82bb451f211dd0e067f0e3a3c8f3a3a1e067f055d2002200210011331067f067f263f067f262f448f426f1e12e07073e01efb0aa0044ff02a00fb7003c7f0844ef0020260f7425f1e5f0087f0020087f087f0113e0d00ee07e3ace025ff08447f424f81e03a0e02e3a10411fd4e03c6f00f5f1e025ef446f423f1e050d2e023a3a220d5e01133100113e0205ee00e71de025cf01e71e04e3a110e71e1c0259f1cd022020027701011c3afbfb5e3a1c1c25bf1c25af773e3a6e2fbfbaa8aa3c4f8ce27e72700ee2722072e02207ee01e7de0242f00e725e00efb1e27449ffbfbd220efb3c3fca0e2257f22722caca002202200a2272bb00285b5b0e2d3c2f256f2d01101002,0x17ee05e1001ee11e1c20021c12e1b11b1b5e11c53e13a6e113ee05e1001ee10bee001ee20be509ee201ee12e201ee116ee06e2055e02e10cee2ce12e201ee109ee01e5de005ee209ee01]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4)))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 750 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1475 [0xec270531230d6ba0531230d7c0e0531247053168e247a0e053124705d2d1246ba05d2d1247058b12460538b1247ba058b12470f1d31246ba0f1d31247c80531db270531db6270531db6240890e05312470531fed24780e05312470531ded247053db24c0d74b053db2470590d31db2408a1e053124706a31db2470731db24768531db24708531db247ba053db247c8d8053127d80531627d805316240862dd8053124084bd805312408d80512491d7a9d8051247d8071246d88805312408d8f805312408d86805312408d80805312408bad805312408d80531db2408078d5312470ab531247053c92460531c9247c8ac053127ac0531627ac053162408ac06a31247ac0731247ac68531247ac08531247acd805124705319d124741e0531247053edd124731e053124750e0531247053128e247034d31246ac034d31247c805328127c805328124080532816270532816240821e0531247e9d0532812408053ca1247053ca281240872d0531247053cb12473ad053124705319fd247a1d05281247052812491d7a9052812470512d28124706a32812470bb312460bb328124707281246073281247880532812408eb053281240805328124f908f8053281240868532812476805328124080853281247080532812408ac05281247c801d05312701d053162701d05316240801d0528124774e053124754e05312470531b8e247,0xeb0731247eb880531270531cfd247053bdd124705313846053138247053162f97c1e0531247a9053124f9080e6d3124606a3124f97073124f97c8f8053127f80531627a9f805312408f80512d3124080af805312408f80531b82408f806a31247f80731247f805312f9788f8053127c4d053124770df80532470539b24605319b247f80539b2478c0512468cf80512478cf805312408057a12460537a1247f8057a1247f80537a12408d1d031246d1df803124762d680531240868053124c0d0841d6805312408a1d68053124086805312491d08680590d3124080a6805312408680531b8240868073124768880531240868053124f90802cd53124723d6805312408490531247496805312408053188e24772d680531240805397e1247fad68053124080805316608053164741d0805312408080590d3124080a0805312408080531b824080807312477bd053124736d053124768080531470531c8e24760d08053124080536b1247080536b12408c8ba053127ba0531627ba053162408ba0590d312408ba053b8247ba06a31247ba0731247ba68531247ba085312470531ec260531ec247ba0531]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 750) (nx := stop_x_7) (dH stop_P 290 7828 [0x34f50e13e522132f2052440a1a1a0e50a441e51a0e544ea5455221e55e2555e20f9f0f9f5e1d1152e20e121e156e2dd240e21a22e12e21a5252d5d5d0550e21a51a0a0a40a0a1a4541e50ad5dd22d0e7a21a51a41a45455d11e2ea1155450d4f0d4f10d4f0d4f5e1d112e52133f50e121e1221e55e2555e20aef0aef03ef103efdd0e0aefdd0aef0e50e20e11e52e2053f22000e21124420e1a20e420eea1e20bee02e1adbe1a2e28b6a8b6a6e028e1ad1a09ff1a2d2d1a12bf2e24423e1a423e1a28b26a0e1a55d2e2d1a1a1e2555e203bf1a03bf1a1ad1a6a1a1ad1a09ffd2d1e212bf3e21a21a3e26a8b8b2252d6e21a1a1e2441e21a0e244ea242e1a52dd05ee02e1a5be1a2e28b559a6e028e1ad1a09ef1a0e521a12bf2e21aeb3e1a429a9a8b8b0e2d521e55e2555e2045f1a045f1a1ad1a9a1a1ad1a09ef0e52d6e21a21a3e29a8b8b1e54e2eb1a22e1a0e24eaea00ee21e55e20e546e242e1a4be247e5be21e4d406ee2ce17e20e1a02ee28e14e20dee55e2d222e1a11a12e201ee3a1de20e1abe270e2d5e24e3a0e22c4e2552e2555e2dd229e124e18e21a1a2751e20a0a5e2770e24dd4e21e12c2c00ee21e55e21e421e43e0b8f2e4be247e56e22e4dd0e47e50e72e53e2be44e0a8fce40aee50e2775229b0e522ce44e5de201ee42ce4be22e46e20a0e279e2ce4ce29b0e20a9e20e55e20cee4208ee405ee25e4,0x1a41a44e1a154f2143f2137f0e1a3e242e1a21e1a9a9a8b8b20bee01a1a220b5f7a7a9ae01a1a164f00b5f00e7a22e02053f3e01a1a20e0b5f270e058e00e1a2e2053f2e040e0ea0e020e040225e1a50e1a76e1a053f053f9e001ee1a2207df7a7a93e1aea1aea2e1a41a41e022e1a163f1a07df1a0e7a22e1a2990e00e053f20e1a20e07df20e51ad2e51e03e55e02e07ff1e43e07ff2e41e513cf6e54e41a44d2e422e4d5e424e400ee1a22e56e1a9c1a1a4e5ce1ad1a41e546e042e1a49e51a6e542e540bee00e1a28b48b46e042e1a4153f2142f22e1a2e21e48b8b40e1a51a1a0e420e1a22da1e1a1e2d42e1a44210ee00e1a2442e1a4420e40e23e41a6e41a7e415ef0e4152f1122e1a2e22e426e46e023e1a10e1ad9e00e1a22442e1a2e420e40e23e41a3e4cb1ace415ef0e4151f1122e1a2e22e425e41ad11add01091e0de4dce4150f11140f136f1a1a12df90095e47e03e1a10e1adde01a448e1a1e41a1a3e41a6e4ea1a3e4eaea0e414ff1113ff7e0441e1a5e41add1add0048f0048f1e01ad1ad2e1ad0d00d4d4dd1a1ad4d048f4d04d04dfd14ef14cf141f13ef13bf135f1a1a12ff12cf048f00048f1e4dea47e03e1a10e1adde01a1a441a1a447e1a441a1a441a1a3e41a8e404df1a2e414df1113df7e03e41a1a5e45d221e50a75dd22d0e7a255dd1e20a2fd0a2f0a2f03ff103ffdd0e0a2fdd0a2f0e521,0x1a13e1a16af1a0b1f3e1a2e2113e1a2118b8b21a181f1e02d2e1a52e1a51e11e521a22181f51e020e1a551e1a17bf54e01a21a554e1a0e22e11a1a046f1a3e11a1a169f110e520e1a50e1a20e1a50e02d1a52e1a1e52e1a42e11e521a181f3e0d0e021a1ada1a1a0e2177f2e1ad0e1a71e00e1a25e1ad5e1a26e1a8b8b3a8b3a0e022c1a2c2e1a16ef1a3a3e1a168f1a0a3f1e1a22131f1a12ef2d2d2e23a3a3e1a23a3a8b8b22d51a1a0e2552e0053fd1e020e1a0a51e1a771a1ada1a1a2176f2e1add1e1a770e01a21a175f55e1a4d1e1a41e28b3a8b3a1a1aea4ea42c1a2c1a1a16df1a11a1a167f1a0a3f157f2147f21a1a130f1a5132f2d2110e1a27e02e1a58e1a2e17e03e1a1e55e01e1a0e096f57ce03e1a441e1aeaea1a1a0e13e00e1a1e55e01a54e01e1a107f1a3e11a1a166f11550e1a51a0e56e0271a52e1a42e1424421ad1e70050771e00e1ad71a1a20e70a27700d01e71a1a0e51a115e02e59c71a1a113e04cf1a1a170fbe04cf11a1a158f1755146f55138f1a1a7a7a0051155475511a1a50e04cf51e00e1a58e03e1a053f2d1e020e51a54e02e54e1a0e04cf1a1a16bf1a1ea4ea41a1a165f1a04cf156f145f1a1a1142420e1a56e02ce1a28b6a8b6a6e023e1a155f2144f6e20e1a6a6a8b8b270e1a58e01a2e2441e1aeaea1e1aeb3e1a2dd4e04e1a50e1a74e00e1a206ee1a8b9a8b9a6e02ea1aea2e,0xb220d10dd01091e01e4d2e4072f2e42e074f1e4074f074f7e4d0e4d11dd00d90095e45e050e078e01009900ee02e42e24e072f2ae402e4ea006ee4d0e47a112e290221a1e91e09924e406ee23e1a7e21a06ee21e1a2218cf11e2046f8b5e20bee54e200225e1a6e2092f092f3a092f3a1e23e1a2e2191f8e21a01ee270e2d5e21e1a2218bf3a1e22c2c5e2552e2554e20e0224e1a4092f553a2204df404df41a1a2e2553e21a0e2751e20a55e2771e2dd4e21a1a218af120e2c01ee2de429e4be247e2190f20e102ee2420e41e2cb42e29e01e1a7e41a1a3e41abe41e0cdf7e0441a1a4e418ff1a0e1de00e1aea1a1a4ea41a1e47e25e1a5e2092f556a7e23e1ace2402ee20e1ade2d53e25e1a5e21e57e23e1a8e240aee20e1a9e2401ee21e405ee205ee4242e5be2447e2123f41e50e7502203e22e50e2775221e0221a2e53e01a21a0e51a1a453e05cf22dbe05cf11a1ad10cee58e25e1a5e21e57e23e1a04ee57e20a2e2d2e29c1a22441e2eaea06ee250e278e2de1a2e242092f556a7e2ea2ea2e24244e1a19ee25e1a5e21e57e23e1a0aee58e21e1a22441e2eaea00ee25e1a5e21e57e23e1a05ee2d51e20a5ce2053f1a22441e2eaea2e26e02200ae200ee03e2421a3e21a3e7a4e21e0248e010ee2d52dd0202e2de4dce40e56e20e412af2e4ce2de42ce4be24ce502ee212af424ea42441dee02046f1a8b2e1a16ff,0x1770e14dd0e140a21019cf05e11e0500256e01b6f11023e11e00a210e05e10024e04001a7a001e140e7a2441e00a11e02e29900e25e01b5f991e21a21a5f0a0a94e2006e91a1a20204e21a0e2420243e20e01e24422e51a1ad1e51ad5021a1a22e51e053e44e0aaf6e406ee545502ee41a443eeb0202e21e4eb5e421b2f116e26e40e23e419bf04e41a445a1e11a0e420e0220e40e0e7f0e4221aeb2e2051fd11ddd119d051f051f91e4d8e41b1f111b0f1adf051f051f1aaf91a9f1a6f901ee419af195f6e4ea445d2255d122108f0e1d110e5205df05df7a7a5211e5221acf20020e51a0e50e154557112e51a0f2210a211199f7a5e1511a51a3e545422552e20e1d110e54e21552e290e2d0e24422d1a20e42074f074f15e55e2198f25e12114bf2122552e20e6ad6a6a5e21a2252d6e21a0e20e6a24221a4f556a19ff26a6e2197f25e6a3e1a3e242422d52552e20e9ad9a9a5e21a1e54e240e24e9a4e55e2196f25e9a3e1a22500e25e0d9952e22e02e54e2006e900d521155e24422d1a20e42074f074f91e2053f91e0203e20220e502e241a5e200200d997a6e20e02e7a4e24241a21a3e2006e900110e72e1d0d5f0d5f7a0e4558e44e0a9f03ee1212770e100e1213e4556e4ea42e70e155d0d5f0d5f1e7a55e41a2e1550eeb12ddebeb0202e201ee4eb01ee475a1e17d0e4221e022de4d112d0eeb3e26e421a1a1ee,0xda2e21cff1e022008e203ee09e22e08df21e0228e02e21cbf09ee20a52e255000e20e02e2da0e27a1e00e20e04e20e04e201ee021e08df2204af904af92002002e27a7a9e24e0501ee05e0ade002ee7a2204ee04007a7a0e00a003e209e20e59e2055f25e0a3e24200e25e0a2e2ce06df001cef2a0dee201ee05e21e0d8fde004ee200229e00e2422000e246e2d7a0e022002212ee08e7a4e21e0228e00fee201ee0055f024e508ee027e5de08e524e06e520dee0221e0d7fde004ee2004e2da00ee26e01e0a1e053e059e00e7a3e02240e0a1e025508e907e7a6e2be01e27e7ade009ee270e2503ee022441e2eaea6e27e02200ae209ee03e21e2a904af04af221e0228e00bee25e010e0d6e07c7c06ee040e0163f7e02a2a6693e0d2e0407c2e004af04af01e63e0991e00e7c01a6f1e0996d903ee200ee04e21a3e21e0d6f03ee04e20a0cee2d7abe200ee04e21a7e7a03ee009ee209ee0221e5de008ee2d56e2401ee22eeb1e11a2001a22eb9e11a1a1b9f0e15e21a25e12eb10e20e10a2120019ef0ce10e1a3a10ee12e0d2d02eb4e3a1d1a12001a22ebde3a1a1a1b8f3a3a1ebeb221abf2d2d2e21a25e3a21a3feb3a3a22da20e3a173a3a1d3a713c23a20019df0be3a10e1a20e150e255020209d2dd023a3a111baf0e1eb1e14dd1a422e1eb4e11b7f111b3f112551acf2d21a21a27110a110a117111a2feb1dada21,0xc7c2e01a9f1e0996d91f2f1f0f1e01ecf1ce042e01d9f2e0441e0dd000e90bee0221e0dafde017ee21dcf000ee2d505ee0221e5de01bee21dbf0ae20a1e2d5221eaf72e02022e05070e02031f031f22d8e031f00d031f0e21e52e21a8f0020e031f220e52773e50e2775002200223e022002200e507752e00e500450e027e031f22dce031f00d2a0eee5209ee05e21e57e010ee20a52e21e4f01e21d8f01e21d2f031f22e031f1e22e0a52d0a0202e21e11e00a00d023e05bf22d3e05bf100d10e52e20a221caf2210020e05bf209ee0221e5de008ee2093f57e21caf0e21e3f01e21d7f01e21d1f122e05bf2e203ee05e21e5de003ee2093f57e2055f0e2401e2d01e2441e2eaeace20a51e2d71aee0221e0d9f3e2ea2ea2e24248e00fee209ee0221e5de005ee2d51e20a57e2401e2d01e2441e2eaea5e2d52dd0202e29e4022e083fce40e56e24e4209ee0221e5de008ee2d51e2d5ce2040f0224422e083f5e2d52dd02022e050d4e023e040f22d4e040f00d040f0e52d0e2d2e21a7f0020e040f2de050e0702ee050e0dce02e2040f5596e02ea0ea2e0402e040f2e0d0040f00e522e02e242e0221a7f2e0220e040f209ee0221e5de008ee2d51e2d5ce240221d0f040f22e040f5e2d52dd0202e2de4dce40e56e24e4209ee0221e5de008ee2d51e2d5ce2401e2d01e2050f050f0e20bee0be21e0228e008ee20dee0a0e2,0x9ad60d09a045f045f9a1e6208f2eab060e0661aaf9a0012ff012cf09a9ad6dd9a20cf6161620bf603bf208fab961e09644206f9a00204f0201f01e9ad6dd9a9a0e0550e72e53e21e51e7b0e7a21e52e7b6e084fd084f0aee50e27752200e520e500e5454770e544e5de21e55e21e52e26e082fd082f06ee52e20a2e2d2e2441e2d01e2441e2eaeace51e28e07afcbd07afae212bf0dee5de240e24e02200ae209ee08e7a4e21e0228e00fee2d52552e20e9ad9a9a6e201e57e24e9a4e55e2d25e9a1e206ee050e0701ee05be02e28b559a6e02ea0ea2e04043e0d00a0f00e56e242e022e029a9a8b8b0e2d521e55e2505e2045f08b00d09a00d00a0f4e22e0221e01e54e240203e29a8b8b20fee00fee21e7f01e21e2f01e21d6f11e2046f8b5e204ee0a552d4e54e2de04e22e08ef7e02e21f5f0dee21eaf71e2dd4e21e6f01e21e1f01e21d5f3a1e22c2c5e2552e2554e2ce01e08ef22031f9031f9002e2557e27521e0a55e2771e2dd3e21e5f0221e0f0221d4f120e2c0e21e057e00e0a1e025504e90e03e527501155e040e01daf000e40e02d90e024400a1f0a1f90e508ee00e20c3f0a0a900ee01f9f00c3f07a0a0a24e0d6e020e0c3f20e021eef15e02402ee02cccc0020a0bee021e2a9031f031f8e008ee21f3f1f1f1e21edf1ce2401e21def01e2441e2cb8b2e20bee0d0e02a2a6693e07c2e0031f031f01e63e07,0x104fd6e213af0e21e54e223df212103f211e2d251e26a005d6a503bf03bf8b557b557257b7b1e77a2553e21e71e7b2dd21e72e7b6e060fd060f52550e252252e21acf2132f20e060f1e20e50a21e7d0772240e700e740e7ea0e72b773e2060fd6e2139f0e250e254e223cf2239f1e060f1e20e51e2d2d26a006a6a8b8b6a2b2d0e55e20a51e2d79e210ee0221e0dbf3e2ea2ea2e24248e00dee23e01e21e02d2d6e21e028b26a22d550137f003e2d6a003bf03bf8b00eb20420de250e2710ee02092f6a092f6a7e2ea2ea2e24244e010ee20e6a1e21e0212d6e200e26a6a2422d556a19ff26a1e2d25e6a3e0dd2dd2dddd221ef21bf28e043fcb219f043f22bfd2dd221f5f21cbf221abf191f2131f12ef2043fcbcb2d0a2dd2e2207f2203f2043fcbcb2dada0e28e7a2d7a2224f2e5222fbabaddba0e7a202ee043fcb218f043f8e52d4e7a1e52130f5e50a8e520a0a00ee5200d5054e054e01e5054e04404ef04ef1e58e0d9a0045f045f8b000e50e21e01502e5d54c0550e04c229a0e7a0d09a2554c4e9a50051e00e52d9a3e56a50a0054000e40e52d9a53e9a40022d7a8e0217f9a9a24e07a114e24e9a1e7a5502e23e9a01e2d200e21e0d202e2d7a21e7a2e28e01e2045f08b00d09a20e0216f0109f2e22e02201e2007a110e29022e01e2000e20a220e044cccc0e20eab60ddabab1e62e09a09a2e0d0d00d669a2eab,0x77a552e28e420e56e25e4d01ee4ce21e55e203ee57e2d2e2d2e2441e2dd8e52e23e6b0e1d11e20e03ef1e24e01e21e01e7a225e02065f210e28e07a07a01e20a202e21e0226e0226e003bf08b00d06a1e06e23e00e2001e2d021e5220a226e02064f211e057e051e07557554e04404ef04ef4006a8e0d6a003bf03bf8b0020d21d1e0221e0dcdc5055dc0e6a5505005013cf04e50a000a4e6a41e0dc2252003e6a520e5d552dd5224223e59e00e5003bf08b00d06a1e050020e050051e02022e02d0d3e54e04405af05af4004c4c0550e04c226a226a0d06a2554c4e6a0505000e6a26a2d6ad27557550a000a4000e42d6ad26a23e6a4be0259f6a6a1e21e0212246f3e23e6a2422d5502e23e6a01e2d202d202e24e050d2e28e01e203bf08b00d06a20e0258f010cf2e22e02201e200212245f2e2001e29020a226e02cc24223eab04a04a2e06a06a2e0d0d00d6ad6a2eab6ad4a0d06a03bf03bf6a24df4a24bf4aabab0e0208f4a4a0e04a4a1adf6a0013bf0135f06a6ad4add6a24af4a1249f14a244f242f045f208fab94a1e094a6a6a1e01e6addd4a6a6a0e03e210bfd0e55e2134f2e56e25006a58b56a550e22e54e2155f21203ff212e2551e2755e2248f56e20506a03bf58b55d56a2210afd0e57e2133f0e2551e2751e22e54e2144f212056f21de21e75e21e72e26e085fd085f701ee240e200e2441e2eaea19ee2,0x11e4a61e1d4a4a16d1dd2e1dd4a4ad1d61d2a16b6b1294f60e1296f10e4a1e66b1b0f16b13ef13df116bd103ff294f6292f4a06b04a20bf6b7c9291f606b28df028cf696b44286f106b280f027af279f114426ff1d6bddd82e12e2d57e21e55e23e52e23e6b0e1d1503ee2d55e20a17ee26e6bd6b05ee2093f0bee2ce524553e2d77e275575e275572e25e08ff6bd08ff09ee20a51e27ce200e240e2eaea1e244ce22e51e21e52e22e6bd6b2e5be2093f57e2289f91e227ef278f1e2273f921e0dcf6b0aee2055f1e2d52d702022e05074e022e055f6b22d3e055f6b00d055f0e56e21aff001e6b24e02200227e022002210ee04e0a4e21e01e21e0224e01dee21e55e21e52e26e6bd6b07ee57e20a0e2288f285f1e227df01e2272f6b21e055f6b5e2d52d77a552e22e07ef5e420e56e208ee4ce21e57e203ee57e2d2e2d2e24421e07ef6b8e55e26b6b11d11e29c2277f0e21e57e26b1e1d116e52e290e2d3e2277f11e244207ef07ef15e55e21e6b0e126ff111e20212d52d702022e05074e022e9c6b22d3e9c6b00d9c0e56e21aef001e6b2de040e0702ee050e07ce02e21e16e02ea0ea2e0400e9c06b2e0d09c00e56e242e0221aef2e02e6bce21e55e21e52e26e6bd6b07ee57e2d2e2d2e24277f22271f6b21e9c6b6e21e55e21e59e26b6b03ef103efdd3e6bdd6bae52e2d22000e2112d14e2270f129c9c6b2e2d52d,0x22af0a2b0a2202ee0a22d0a2200a0a5053a12b22171d10e0a22c0a2c1e0a52b7f0a3a12e2b7e088f0e12b2f17752522527222b3e212147f1e32ce059e03e1de01e55e010e02e15400e505ee0441e0ea11e0200110e02201212d10e2b0200e23e121fcfccb1e14142b1e17b0e121142fd15a3e10103e10efc0e20e11e0ddf12144fd20a0a55d6e0ade4dce41e524cf6c6c50e0a55e40e2da120e122d14e2b102e122e13e202ee12cb4e144e1056fae103ff3e17e28e1ab102e1d1d2e1d01ee2a6de11e2a11d4e146e1dce103ff3e1296f124bf8c8c2e60e1141f5e19e28e30e12a7f107ee20a2e2290f2e228bf11e2284f01e2276f11e2cb8b5e208ee52e21e73e21e71e201ee32a6f33e22e7ce2293f3e22e71e2dada1e23c2e228ff2e228af3a1e2283f01e2275f3a1e22c2c9e21220e32a5f2110e27b2e205ef22000e24420e020e42cbcb8b1e27557113e2d1d1e311e2d2d1e2020d25a2e212e21e1214e20e16b1e129ff112113e2112e2922000e24420e020e41e2001e2442cbcb16e211220e12a4f1121e12e20a22000e24420e020e420a4f0a4f124e12e24e14e2020d212e21e0a1e2112213e211e20b9f0b9f6b16bdd1e0b9f2a2a3f2a2f2a2113e20a0a2e2991e2001e20a22000e24420e020e420ecc01ee21e15e29e30e129ff1220e101ee203ff7e20b0f2e228ef2e2441e2282f01e2441e2cb8b3e24a4ad11d861,0x1e1d3e2a3365e11e2a3e1dce12c8f1e11e31e66b0e114cf8e12c7f0e100e190e100e142e12c6fae103ef1100ee23e6b0e1d104ee2ce507ee2295f51e0a55e251e2da0a04ee21e11e202e242e206ee30e1d10fee2de050e0401ee057e029e16e02ea112e04043e0d1100e56e242e020024e120a0a5522af8e0a1e1d1d10e0a15e041fd3e041f0e12b4f10a0a55297f5d5d50e0a515149f50e041f52e0a55222af0a2b0a2e22e2b07ee0a221e12baf1e2b2110d110d110e0a24e041f1e2b22b5f2b1e041f3311334d4e041f0e12b3f1525522248f1e2b2527d1e2b3e212148f1e32da0a20a0a522]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1207 [0x70b2d3124641d0b2d3124794e0531247088d531247a1d0531627053179d247d4e0531247005d5312470531dfd24705316291d7035d31246e4d0531247fbd0531247c80590d31270590d316274b0590d31240883d053124705303d246053103d24751e05312470539c124705317d1247a905317d12408a90531242ae08a7d053124705318ed24702c31246a902c31247e3d0531247a9e3d0531240802b531247a902b5312408e1e053124705314fd24761e053124705329d1247c80a0531270a05316270a0531624080aa905124705319ed24705317ed247a4e05312470aa531247c80531b8270531b86270531b86240870e053124705315fd2470ad053124705312fd247053b824c0d74b053b8247a9051b82470512d1b824705c3124605c31b82477b0531247b4e053124762d06a3124706a3124c0d741d06a3124706a312491d706a31b82479ad031246c8073126c8073124707316260731624762d0731247073124c0d74b073124741d073124707312491d7a907312470a071246071b82460731b82471a07312470731249a778031246780731247014d31246a80732460734a24607314a2475a0731247079831247c8880531278805316274b8805312408a98805312408880512d3124080a8805312408880531b824088806a31247880731247f3d0531247053198e247053a7e1247eb0531627eba905312408eb06a31247,0xc80537e3127c8053cdd127c8fb053127c8056d53127053cdd1247fb0531247056d53124787d05316274805362605362586053162587a7d0531627290531627053162e87059dd3162749053162759053162705316218736d0531627c805316648053624705325846053625847053125847053162584082905316240805312e847053162e8408590531247590531624080531218470531621840862d0531627053199e247053162c0d7d1e05312470f6d31246f5d053124746d053124705316ed24787d053124705387e124716d0531247048d531247c841d05312741d053162705add31247053138e24]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 750) (nx := stop_x_7) (dH stop_P 715 7067 [0xf0e0a6e22e7a0097a37a90a0a0e22e0a2e22e9f2123214e2551e27727b7b0e21212ecf2e6f7b7b0c4f2ddf12121b2f153f221e7b200240044330e175571122e9fd0e2d1d1e0c4f152d155fddd2775a550555a7707b7b22122112e5f1e17b121d20e7b0e103ff1e12d5f2e121152f12d0e21e7b20024000e450070057e1d22d1211210df0e12dcf114e7a22246f20027e1711550e1d2210a4e10e7a2771550550e100ad1e0a570a066fd22d093f1212d0a11dd0e21210abf2e2f0abf0abf313dd1e0abf2a2dbf2daf2aae7a22245f7a7a50070059970e0a007a7a240044cc7a0e13e7b2a2113e21e17b22121d2e103ff03ff32132d0e12d5f1120e17e212151f1e31e25e7b220800ecf22110800ecf1e11e32e10cd11d8609cf1109cf6d0c0c61e1d0c0c16d1dd1d11d11dd0c0cd1d61d2a103ff03ff112c8f0e1294f624df0c0c2e61b1f1614ef14df116d103ef294f62cef60806244f8960606961108061e1d8d62e11e52d57b2e53e21e51e7b0e7a21e52e7b5e090f3d090f09ee50a0e51e2775520e5052240e500e540e5ea6e5223e00e21e0031f56e04e50fee021e53e0ea0ea2e04048e00cee52be04e5ce023e58e02e57e0ea0ea2e04044e00fee55e2d3e271d11e2ce30e12caf10dee20a0a0e22b7e23a0e205e38e210e21e12e23e13e20e11e311e216e2442003e10e2001e2d5a01ee2de12ae1be26e1ce2de11e211,0xd2e1d12d8f2e1256f06ff06ff1e690e4161f2e42faf443eab0039f0039f2e04040400400d0d002d7f2c9f2b0f2a1f1eab039f00039f1b4f40160f04dddd0e4039f00039f440044dddd3eab01091e09e40d00d0e4d2e4002e4314f039f4400310f04e42d6f112a0f1eab900944015ff1e430af42f9f0e4d5a1e1dd2e91e0995e40e0d5a250fdd5a20ffd3eab01091e07e40d3e4ab8e42d5f1129ff1eab900944015ef3e4062fd11dd5e4d2e4d5e42d4f1129ef255f062f062f214f0e415df2e42f8f449e7c0e42e7c90d10dd01091e01e42e00ecc3e4d2e47c2e42d3f1129df254f00213f900944015cf3e45e0100998e01009905ee02ecc04e40e0cc05e43e01e7c03e4003e2a1e091e01e91e099040e03e43d11dd6114a4a3398e4d44d2e4dbe461e13253f0e3212f1e632e4159f3e42f7f0e4d61e129bf3d3030320ff3990306933e4ea0159f1e42f7f1e4dbd11dd2a119ddbdb98e4d442d1fd1e1dd250fd1edbdd990d0d993e40eea3e4d44d2e4d037f7e42f7f442d2f1e129cf252f251fdbdb211f210f91f8f1ccf92e4ea5e4d1e42e7b2210e0a22e7b3e0baf0e12e0f1ce524e7b52200e520e500e510e530e511e5755208ee51e27093f720e7221e7b1e722edf2eaf22e7b7e089f3832dff82522527720e73e21b3f2157f1e322cff7b5522da21e72e2da2e720e705223a0e700e73a50e30e70a0a56e22e7f2210ef2de,0xfbc0312f03a2c2c3aabab00219fabddddbc00bc1b8f3a0168f03a3a30ef306f3a00d1ab112e00e100bc100bc2a3e07cd2a2add002a2a003a1003a13e04d11dd0011033af0336f00332f13a1330f13a12eab131ff811d811316f2a0311f012c2c12dff82caf12b2f12a6f8abab00218fab244f8dddd20bf82a002a1b7f10167f01130df305f13e0106ee02e103e2a3e03e2a5e01b6f2e00e2a9903ee07e2a002a2a0e01100ee03e10bee0335f1e0d112e044e10ae10d2e0d2e11e02a2e010e03e10cee0334f0e01e2a93e07c2e0cbcb02def2a2a4a1e07c2e01b5f1e0994a304f9d0e0100ee040e0d0e0d0e0d00ee04be03e4001ee15e040e04e404ee005af1e100110e04412ee01e4be004ef03e40ae40d2e0d2e15e040e03e40cee03e40ae402ddf112a5f5e040e03e4d00e1be01ecb400d0e0d1e0d10dd01091e01e432df8e42dcf112a4f259f00217f90094e42e07c7e40d400d2a0dd09091e07c7c9d09d1e7c04400e2a432cf323f00319f410ff0edf97c90cc042dbf2a2a2a3f258f00216fd90163f0991f9f0e7c9430cf303f45e0100997e01be0440044ae09e43e00edf07e402daf112a2f1e091e0990e00e9041e03e42e1d5e2a97e41e2a3e10e4322f2e4315f2a7e42d9f2e1257f054f054f215f0e2a90e4162f0e430bf6e100e131ff0e100e19be12d1f0e129bf10e402e1d2e1dde2a901ee41e2a3e14e4321fbe4,0x12e0d2e11e0368f2e05e10bee00e2061f0a0a900ee0334f0110f02e7f0a0a2e2367f5e099061f061f20e011e02402ee0cc00d06ee005ef05efae0061ffcfc49e005ef1e022e6ffcfc2e2366f4e00e05ef24061f061f24e00abe022d40bee0103ee01e28e44e03e47e0319f4402e5f112e294e00e924e420d10dd01091e0de4d00ee42e4f112a9f25af0021af90095e45e0100997e010aee07e43e0ea00e44e01e7c4402e3f112a8f1e091e0990e00e905e42d7a2dd992d02d6e9d1e9020e0222e0c5f9e900333f0e90e7a3e201fafbe9270e950e9d90e22e9200404ee90e0be21e55e21e52ce9ce20e08e55e207ee90e26e0104ee02e102a3e03e2a1128e020e2a2203ee03e2a0e02002a2a01e200ee03e10cee02cb112e044e100e18e0d2e021e12e22a0e0224e12be040e0ce40de15e06e403ee00e41e0cb41e0200110e04412ee01e47e0cb0be4048e0d2e022e15e040e03e45e0100997e0106ee01e27e4040cb08e47e0319f4402e2f112e292e020e00e924e423ecb01091e01e4cb1e42e02e1f112e390095e4eade46e033cf0338f002eab1318f2a0313f01cbcb11eab2a002a1b9f1016af01130ff307f1ab354fab2a006e1d1d111e0354f1ab5e2a11e05e11e01e2a7e1abbe12e0f2e12a7f11eab1e2a110169f3e11eab11910e002ee1d0e1d0e1ab354fab2e0dbcd0bc2e0d3ad03a033bf0337f002eab3ad3ad3a317,0x221ef2d2d2e24e3a25e070e0d1e03e3a0e030e020e0383f00e211000e26e0ace024e101e140033af112edf1127a7a246f2d27101e0a55e0771e0dd2e03e1020382f7e02e21e46e022ecf116e20e428e022440eee0381f01e2110e73e100277102e12e00e1002101ee41e04e0acf06ee472e125ef007a72e1211e0a5e45e050e0703ee0220bee409e48e02ebf112e225cf2e03e24e4ce201ee42ce4de24be502ee2ae44e2d12dd0202e21e4d1e4020e0222e0c7f9e400339f0e47d1e17d25cfd1e2dd221e022de47a11225df0e221df220e0226e4219ee0cb032e036ff0100a7e0338f02a01e236bf2e020e00e0a1e011061f061f200dee0a8e0d0e07004e3c0fee0061f061f3a061f3a2c032e036ef03a03c7e0337f0111f0e02221bf2d2d236af2e020e00e3c1e03a3a061f061f220a1000e2110e00a51e070a5e09d1e07703c3c13e01e0a06ee0061f0a0a3a00cc4cc42c030036df010a0e0336f02a2eaf0a0a27a7a245f2d2369f00200a4e0102ee02e1de01e0a9e00e0e8f10ade0441e0ea31e020e0d0e00a0a0e70a0e0d90020e95e0a1e02e1491e0a0110113e01100111e02e0c6f05ee9172e0a25bf007a9929dbe9108ee02061ffcfc9de02e9ffcfc28e099061f061f270e056e00e2441e0ea31e020e0d8e050099001dee93e0ea992e04048e02e8f0faf0faf2e291e0be921101ee04004e10cee0cc9e100ee0335f1,0x77fde470e575262f261f1c1c220f1e7a5ce44c4c5e74e047001e1270e00e70110117e011003e12e4cbe05ff10033ff11e71e4cfc00fc7727d0e710010e05ff103ee0ae5a2d5a5a1e016e0110e0391f1005ff05ff1e5a05a08ee00e141e0d112107101be01100fbf0fbf100505a0bee02e1de01e78e0110b2f0b2f172e00a2e0d5e0441e0ea31e020e0d8e050e070e05e05ef11ee020d1ffcfc93e032e048e02f6ffcfc2e2d2e025e0990d1f0d1f23eab01091e07e40370f3e4abce42f5f112aff1eab9009440171f3e40cee03e4de02f4f112aef5e040e03e4d00e100ee0ea40038ff0e038bf0e0be21e55e2de30033ef3500ee20e09e502ee241e2da06e30e2ce02f3f1e20e02d116e24020e02e3225a5a550e03e2d300e32e01e2eb24eeb02022e05a05a4e0235a35a2eeb3e098f30033df5a75a5d55a7d5eeb221e022ebeb001e245a1e345a2f2f2f1f22b8f2adf22eeb2e2eb1e01e328e02e5a11d4e020eeb00e2443342f0f2acf0eeb3e05a05a3e00e2d5a0098f098f3001e203ee001ee4002ee15e06e401ee07e41e0ea41e0200118e0500997e016e020cee43e0ea08e48e02eff112e292e020e00e924e4ce2de4de01e28e0de502ee243e022e41e2ea42e201ee050e07ce02207ee46e02ea06e44e02eef1122e02e29e420fee033cf1105e24e126e07e10e020e0384f1e00bee103e3c05ee05e3a16e033bf3a3a0e02,0x41e5dc50055268fd55d5a550a005440174f3e4be2de42ce41e59e24de502ee2441e2022e41e2ea48e5d6e0a9e42e0c8fce45e5268f0e500e520e500e5ae46e5269f6e57e42e0a55e041e0da0a1dee02e13e0ea032e04048e01e51e050265f2e022e01bbf1e01106ef06ef56e0dc01ee0a04ee02c032e03a9f03a4e07106ef17e03a7f2e022e05075d51e01baf1e01106ef06ef50a0a50d2e0a1e0de4dce41e5266f0050a005440172f2e41e50d2e51e01e55e03e07bf00363f3e07bf100341f14e50e00e50e00e50e0de51e0265f0e51e020e51e040e530e5450e0be21e55e2ce3100340f11e5de20e05e50e2402ee241e29c06e30e2ce04c10020e10a211003a1f01e10e54c06ee14c0050a0053e15539ff3e15709ee11e01e700a1e02e70011e03a5f4c770020e712e0da1e713c270a003a0f0701e0a14c05ee3a137714c4c00222f4c1e70a000a1001712739ef3e3a14e00a7e00e0a1e00e0a04e90a09239df20a555e00e41e02923e9050d00e4c10d74c701091e003ee44cce471171e4c90095e42e4c12e02e91e099de425a260fdd5a2d0d10d701091e01e45e02e0adf1e40adf0adf8e47117263f00221f90095e42e05e0a6e04e0a6e00eee43e0ea000ee44e01e0a1e092e0200a1e00a0a05e4be2de42ce45ce27e44e502ee2ae40e21e7d55d77559d1c1c9771e577260fd1e1cdd990d0d9940e501ee42e077f1e44e0,0xa0a10d2e0a1e0de4dce41e526ef0050a0054e40e510d50220221e01e15e03e07cf00364f3e07cf100347f151e13e20e003ee51e026df5221e022111e01e130e5110e07e21e01e12e200372f00ce3100346f120e15e20e09e520e1be200055f2e2420e05e39e2000eee0a3e04200e25e0a2e2be071f112f00345f2a0dee207ee05e0ade00e0a29e02a0b3f0b3f222e0035f8e040e030e020e0d02ee010e0713ee00eef90eef97e0ea032e04044e017ee21e01e52e200371f00de300343f39e20e09e50e21be200da2e2420e05e3de22e07a03a6f5e01e080f2e23e080f300342f080f2210e2702ee21e040e230e2408ee216ee05e102ee03b4f11e0cb11e0200111e008ee12e0775e077de00e71be0224f01e74e0110b2f0b2f13b6f3e02e71e047ce03b3f3a1e02c31e020e03b1f5e0d10bee00a11e047e0ce1de0ea112e044e15e02e11e04e15e020e045e03e16e00aee100aee11e0d2e0200a2e05e10d10d701091e0de4dce4711726cf00223f90095e4be040e0ce4002ee15e06e404ee0ea1e100110e07e21e01e55e01e52ce15be20e08e5ae20e0de10e201e150d2e11e03e15e02e0c9f08ee11e0d0e11e0205ee1526bf007a7a0056e150e07e0ad0a0a3e010011e0dc01ee3a1dc5005575d50a0053a10175f2e3a5dc0a0020a0a501e0a0e04e3a0a0a530a0a520a0a53abf2e0a52edc0a2e02edc03ee0a0bee4dc06ee,0x2e0a003c3c0a1e070a6e03e0a00ee070a0a72c0300d010072a075f70a000a0070a0acaca000e7a723c0f20a000a01e10e01101070979d70770e10711dc1776e1dc4e1350f117117dc227f73cdf3bff7117df7110a113e00a0010e02004e121d20041e0da714ee07be02e1ea032e0404de034ff00eff07117d2e026e01c0f1e01106ef06ef10e00a11e07700d16e02e16e0d77e0776e01e73a06ef72c0300d01007106ef10034ef0872ccf2bbf7d0020226f73ccf3bef71bff0be21e55e201ee334cf3508ee2da51e2103ee240e205e34e2552e2555e2d72775577dd78e334bf754e2552277221e751e20a12e252201222b72e21001e35e28e2b72e5220a2c1f2b2b7255220d220d3e275570d4d0d4d1e2b2387f377f27eec334decec2e2b5eec334afec75255721e73e2b52e21bef217cf1e34e20e2b0e72d52b52550100ad0a221e57723bbf202027d72d7d773aef3aaf701017dd73eec313dd12b2b2eec349f0e722b2e72b5225f2b50e727726e0a07ee01e7be07a00e725e02a0b3f0b3f20a7e020e00e0abe00a0a000a0a0e02000a0a000e0a13e00e21e0da0a04ee01e035f09ee02e13e0ea032e04048e051121e05026df2e0200a5e011075f075f25e0220115e02e0a0bee02c032e03baf03a4e071075f17e03b8f2e022e05072d20a5e011075f075f2be0119e03e1002ee15e010e08e105ee0441e0ea11e0200110e0,0x714c4c0022ff4c0e7caca00ca10017127d3e3a17b771e27d720e7221e7b1e7238af37af22e7b7e08af383358f87b7b2222bf2720e73e21c6f2183f1e322cff7b770e23c21e7d077223a0e700e73a70e30e72b77555e2d3e27dd71e201ee3357f32e222ef0e2703ee2da2e20a0e22b7e23a0e205e33e23e2b2222afd2b2b0e22b3c4f2b0d220d3e27dd22dd220d3ad0d3ad1e2b7dd72389f379f23eec33ddecec2e2b9eec3356fec0e70e2b2222df2b22cf2772273e21c5f2182f1e32552e21e73e21e71e201ee3355f33e22e7be2293f20e7223c2e2d2e2d3a1e2d01e2d31e22c34e20e0a3d9f0a7713d2f10e0a16e091f0e1354f1753c4f50e0a515181f11cbcb1da2e0a6e1d1e0a123e0a1e20a0a0e71e0a770a1e057f77973d1f1e71e0a770a2e057f7e044f0cef2a0cef353f2a72e0a0e27a227a277223c2f7221c3f2180f22a0cef0cef23e0a3e25b76e0a2e203c0a2e035f0a05b72e00a075e03e5b00d5b2e035f0e5b00352f5b70a0a7d00d1e035f1c2f00127f1e5b003c0a00e700d0a035f0a0a6e04e0a003aff0a00e77e03d5f700e76e5b075f00d82e035f7e5b075f00351f8772cdf0a2bcf77caca00ca035f035f00228f035f773cef73c1f0e71c1f00126f8075f075f80e21e0da0a00ee03c3c3e0a11ee04e0aea032e04044e00a1e00a0a4e00e0a2d2e022e00a1e00a0a2e02a075f075f3e21e070a000a0a6e,0x200e520e5052210e5051e10e35117b1e52e215e51e17b5520e526e12e2112122e09e0a11e04ce02e14e0de17e0ea112e04ae15e011e08e12e23ddf57e21e15e2ce30e1360f1220e1ae217e521e0a19e20a2e2d2e2441e2d01e2441e2ea34e22e7b552113e21e17b2210e0a2e12e7b3e078f0e135ff10e0a5512e2752200e520e5052240e5051e10e31e5120e1227b1e52e215e522e0a2e0707ee01e7be0236f00e725e080b3f0b3f20a0e02005b8e03a0e030e020e0d0e00a0a2e057f73fdf3faf72e057f6e044f35ef044f057f057f22235f23f5f723edf3ecf21c9f2186f20e044f2e25b6e3c2e21e00e3c035f3d9f035f6e03fcf075b5b00d5b2e035f4e5b0035df5bd00d035f035f00234f035f73f3f3ebf71c8f00129f1e5b5e02e0aae00e3c00709ee02c032e0d03a3e01e5b73c1e03c3c4e0d2e022e0233f0723eaf23c1e03c3c2e00e5b2072e0775e07de01e7be0232f01e74e03a3a0b2f0b2f3a3b6f00e7003c2e0d5e0d3a1e02c31e020e0d0e00e12e0d0bd07dc1e3a071e0711e0dcde3a0035cf3a3a1dcdc00231fdc73f2f3e5f70b000b3a10184f2e3a1dc3a1e00a10e023a0e0ae3a123a3a1d3a215e03a3a003d2fbe0d00ee073e02c032e0d03a4e073a06ef76e035bf00eff0d2e022e0230f073f1f3e4f71e01c7f1e03a3a06ef06ef3a0e11e03e71e02e73e03a5f4c770e03c27700d02e3a714c05ee3a137,0x2e4c1e12e04c10e00e10a21100d04e14c06ee14c0050a0053e121d4e13a07ee11aee0cb112e0d11ce011e08e1007ee19e28e30e1362f17e2100ee20a2e2d2e2d11e2d01e2d11e2cb34e23ddf206ee522e7b2210e0a22e7b3e078f0e1361f17b52]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 331 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 228 [0xc8053126c8053124705316260531624762d0531247053124c0d74b053124741d0531247a1d053124705312491d70590d31247a905312470512d312470a05312470531b824706a312460731246880531247eb0531247053124f97f80531247680531247080531247ba05312470531db247d80531247ac053124705328124701d0531247]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 331) (nx := stop_x_8) (dH stop_P 290 2115 [0x151f212df12cf20e03bf2d2fadfa2ddda195f24b2173f2d24b24213efdd24d5e03bf4eda2dddada7a552e2d55d1eda2dd21e045f2eda6e045fd045f0e52195f2eda22188f216af2215df150f212bf12af20e045f2d5fa2fa5d2dad24b2180f2d24b24d14bf2dd423e045f42dada22d52dd0e4b2e29b59bd1e00e4bd4b23e050f22d4e050f9b9bd050f0e52d0e2d24b4b2169f4b4b215cf9b9b20e050f2ddd5fa2dfad5d2d2da2da2d24b169f2d4d9b14af2ddd9b42d4d4e050f424b4b22d7a2ddd9bfa2fa9bd2d2da2da2d24b4b2d4b2d1e4b2169f4b9b9b7a9bd1e0d249b13bf9b420e4b23e04af22dce04af9b9bd04af0e7a2d0e2d21e4b2d0e4b215bf9b9b20e04af2ebd1ebddd11072fdebeb072f0e4d44d2e4072f2e42e0bcfbe4d0e4d11ddebebd072fdd072f414ff6e4d0e4fa0e4d0e4da0e44b4b1e4ddce4ea441ad51add9b552e21a41a42e1a41a43e04df1a1ad3e04df0e4d40e52d21a1ad2e24d4129f1a440e04df4d5fa1afa5d1ad1ada1ada1ad1a4b2d1ad24b1aea129f1ad4d4e04df2e41add1add9b053f9b053f9b1a1a053fd1afadfa1addd1ada1ada1ad1a4b1ad9bd1a053f053f1ad4d1a4d0e1ad4053f1a41a053f4129f04df1a5eeadaeeadd2eea44ddea4dddddd1a1add053f9b9b053f2e4d1a4125f40eea42d52dd7a552e29e42e0c1fce40e56e22e4d2e4d0e4fa0e4d0e4da0e44b0e4dbe404df44,0xa0e4bd4b4bd2e4b0e41a41a4d0e1ad42e4b44b4b443ecc1a1a1fdf2ecc44ea1add8ecc441f0f1effcc41def0a0a1c4f1aaf1a1a199fd914af1a13bf1ad94b18cf1e4b41a1a40ecc43edad0b0fd0b0f1edad4d40eda40b0f4d4cb4cb4eaeacbcb4cb4d0e41eaf41ddf1d6f1cbf1c3f1eda0b0f18bf16df0b0f4153f136f44cbcb4abddabddd7cd7cdabab7cd4d4dabab47cd4dd4d4d4ddababd4d7c4dd4eaea41dcf1d5f1caf1c2f1a9fabab198f7c18af16cf7c161f4152f133f132f44dd47dfafad70a093ffafa093f0ad7b7b0a7fafa7d7b7bd0add0a5e03ffd6e03ffd03fffa1d4f0efa1c0f51a8f7b7b1e7a5160f5131f50e03ff503ef1c0f5d5da7da51a4f74b5175f7ad50a0a45142f7d54745ea7ea5473efa2d1efa2e21efad2210e0a23e06bf22d3e06bf0e1d1fad1efa6e212130f20e06bf20efad2da2da5e0afafa24fafa2dfa424fafa2eafa4203ef1efa5dafadafafa5da5dfad0efa55dde0a2b2b7ad1efa542efad2b2b10e0a7aeafaeafa45ea5dfa7e056fd3e056f0e1d1fa03ff3efa1c1f51a7f2b2b1e7a51512ff50e056f52d52d77a552e27557d22d2dd23e03ef22d6e03efd03ef1c0f50efad55e215ff212ef20e03ef203ffd5d2da2da2196f24b4bd2182f2ddd24b2d4dd14df2dddd42d4d4e03ef42fafa23edad2d2e2dddd1eda2dd21e03bf2eda6e03bfd03bfd2d21eda2195f22189f216bf2215ef,0xda3e079fcb9b9b1f5f079f1e2f0a0a2e24b22170f22164f9b9b2079fcbcb2d20a0afa2d9b0a0a0eda24220bf9bd249b42ea9bea249bd2173f2d2180f21adfafad71e0a9b1a1a0afa40efa442e1a41a43e04ef1a1a1fff3e04ef0e41f4f47fafa71aff1a1a19cf0a9b9b0a41a1a40e04ef1e4d1ada1ada1a224f1a0a0a20df1ad9b4b1a0efad4d3e04ef144d1142f1ad114df1a1efad6e0afabe42e0c2fce41efa1aefdcdc51e0a0e413af3e4fa44d0e4da5e0abe4d0e4d3e4da2efad2efad00ee0afa04ef3efa442e1a41a4eafaea2efadfa5e05af1a1a1fef3e05af0e41f3f4d2efad2efa1adf1a1a50e0a5163f41a139f1a40e05af47dfafad71e0ad4c4c0a440efa7e404ef44d0e4da0e44b4b1e4dd4e42e0a1f05ee477fafa71acf4c4c19bf0a18df16ff0a3e4d4d4e43eda9b05ef9b05ef1eda1a41a42eda41a1a215f4207f1a40e06cf42eda3e06cf0e41f2f41e1f1d7f1cdf1c7f1eda05ef9b9b05ef162f41a138f1a44cbcb4ddfa1afadd1a0e44b9b20bf1ad9b4b1a0edad4d3e06cfcb44dd13ef1add14bf1a3eda01191eda2e41eda2e4206f44d0e4fa0e4da444b0e4d7e4dace4ea4e41eaf0e41e0f111c6f1eda90090e4137f1e4d4d4e40d0a0add5e4b1e4d2e44b3e42e0a4fbe41f1f0e41dff0a0a1c5f1abf0019af1e4b5e4d0e4fa0e4d0e4da0e44bae4d0e4d0e41ad0a1addd1a0a0afa1ad9d1ada1ada1ad1,0x5eda0a218f210f0a2eda6e046f1fbf046f1eda0a190f178f0a168f156f146f128f1e046fda259fda1e0ad0ad0a046fcbcb0ad0ad0adada0e0a259f0adaae0a240f2e0a22ff0a1eda1e0a4e046f0a2eda3e046f0e11faf11e4f2e0a1c9f0a1eda1e0a15145f11cbcb51eda7e0a40e0ad0e0a40e0aea0e0ad0e0ad0e0ada259f2edadd3cdd3c1edadddd3c217f20ff3c2edaae2c1f9f2c1eda19efdadddd3c18ff177f3c167f155f144f127f1e2cdadad0a5eda0e0a24cf0a3c0a24af0a3c0a0eda0a244f74bd0a0adddd0a0a23ff7238f0a233f0a22ef71eda224f74ddd470a216f20ef0a4e2c72edade2ccb1f8f2c1e3f71d8f0a1cff0a1c8f71eda19dfda1a4f7dddd196f70a18ef176f0a166f154f143f126f1e2c0a0afafadde0a1e01e0a3e065f00201f4e065f9b9b1f7f065f1e0a1b1f007a1e0a165f9b9b7a0e065f7a2e0ada0e0a244f3e0a20df0e0a40e0aea0e0a40e0a175f0e0a182f0a0efada2efad2efad9e0a0e035f0a0ad2efa42efa9b19b10e0a209f0a0aeafaea2efadfa5e064f00200f3e064f19b9b1f6f1d2efad2efa1b0f0050e0a171f0a0a19b9b50e064f53eda0e0a21eda20a29b0a0a22df1eda0e4b208f4b21e079f2e]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 29 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x531246]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 29) (nx := stop_x_9) (dH stop_P 290 51 [0xdadddaddd4bd4bddada4bddddddadad4bdd4b5e052fd6e052fd052fddddddadad4bdd4bdddd1e052f]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 16927342173059219461
def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [0, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [13, 14]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 17) (p3 := 25) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129296__k13

theorem PEqualNP.Outside.V_meta_129296__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927342173059219461 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927342173059219461 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129296__k13.upper, PEqualNP.Outside.V_meta_129296__k13.lower⟩
