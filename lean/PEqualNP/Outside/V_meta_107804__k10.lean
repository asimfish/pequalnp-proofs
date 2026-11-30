import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

-- Pairs-BFS lower-bound engine (backward runs over row pairs, hashed state tables): adapted from sonuishaq67
-- (open-goat/pequalnp-proofs PR 78944), Apache License 2.0.
namespace PEqualNP.Outside.V_meta_107804__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffff8f8ff00f000) 64) 0xc8c8000000000000
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

-- 29 Nov (koolkao): parent/move and hash tables split into blocks of 64 entries (PT s b, HT s b) with a block index
-- HB s (first hash of each block), so each lookup shifts a ~2 kbit number instead of a whole level's table.
def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s (j / 64)) 28 (j % 64)
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NB HB : Nat → Nat) (HT : Nat → Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  let h := hk zs
  let b := bsr (HB s) 32 h 16 0 (NB s)
  b * 64 + bsr (HT s b) 32 h 8 0 64

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN NB HB : ℕ → ℕ) (HT PT : ℕ → ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NB HB HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def fw (c : List Nat) : Nat := List.foldl (fun a x => Nat.lor (Nat.shiftLeft a 64) x) 0 c
def fT : BFn 7 := fun x => (bigNat_0 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [50, 49, 50, 68, 35, 19, 12, 58, 52, 58, 69, 38, 22, 13, 98, 53, 72, 70, 39, 23, 14, 106, 57, 73, 71, 43, 27, 15, 60, 74, 80, 46, 30, 24, 61, 75, 81, 47, 31, 25, 97, 96, 82, 72, 67, 26, 105, 97, 83, 73, 68, 27, 98, 84, 74, 69, 28, 104, 85, 75, 70, 29, 105, 86, 96, 71, 30, 106, 87, 97, 75, 31, 98, 80, 35, 104, 81, 36, 105, 82, 37, 106, 83, 38, 84, 39, 85, 43, 86, 44, 87, 45, 46, 47, 48, 49, 50, 52, 53, 56, 51, 51, 54, 76, 51, 51, 76, 59, 54, 62, 77, 54, 54, 77, 99, 55, 76, 78, 55, 55, 78, 107, 59, 77, 79, 59, 59, 79, 62, 78, 88, 62, 62, 88, 63, 79, 89, 63, 63, 89, 99, 100, 90, 88, 99, 90, 107, 101, 91, 89, 100, 91, 102, 92, 90, 101, 92, 108, 93, 91, 102, 93, 109, 94, 112, 103, 94, 110, 95, 113, 107, 95, 114, 112, 99, 120, 113, 100, 121, 114, 101, 122, 115, 102, 116, 103, 117, 107, 118, 108, 119, 109, 110, 111, 112, 113, 114, 116, 117, 120]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x4a, 0xce554f26c8bd1fc0, 0xfece4b34ace554f2, 0x6c8bd1fc0fcca432], fw [0x13, 0x5ae85de9859756db, 0xf7edbb7135ae85de, 0x98593469af3e5ab5], fw [0x63, 0xf79209ef7b4826db, 0x99fbf4c63f792096, 0xb5a40065991ebd48], fw [0x83, 0xa8248dcef6b6cfff, 0xff326c883a8248cc, 0x6b4a68efbef122c0], fw [0xfc, 0x556dbb5ad6b2cf7d, 0x64c9bb7fc5549294, 0xa52924d7544893a7], fw [0xff, 0xfffff6b5294d3659, 0x66cdbb7ffaab6d29, 0x4210c3249264cb97], fw [0xff, 0xfffffffffffff9a6, 0x9b3644800556db7b, 0xdef7df1861a34408]]
def NN : ℕ → ℕ
  | 2 => 7
  | 3 => 42
  | 4 => 271
  | 5 => 838
  | 6 => 1825
  | 7 => 1183
  | 8 => 70
  | 9 => 1
  | _ => 0
def HTl2 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff8b61f21, 0xd0f37477891f94f8, 0x46f2b2f434322245, 0x303f4018160aefc8]]
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc30c0bdfa93faba, 0xec81ba5feb5e3726, 0xea70abdde56acda3, 0xd8c7b133d7836d43, 0xd475a28fcb465aa3, 0xc01ca711bb025663, 0xb7857ce9b77dc9aa, 0xb4cca888a5e856c1, 0xa1af55f99ffe8a82, 0x9e82be619610a274, 0x9347383586fc41e3, 0x825852d77e625a48, 0x79ae450569f803f9, 0x61fb464b60d0db75, 0x59dfc65b4a981278, 0x3fab760b3a71ce78, 0x338d92ee2eaabeca, 0x2a92264427044506, 0x23fe9c8b1f2a0ae3, 0x15c55921135f481f, 0x105dd5f4086b3074]]
def HTl4 : List ℕ := [fw [0x33ce612c32fa7cd3, 0x31cc438d318cbcf7, 0x2f9a297d2eba8fdb, 0x2d117f032cf3f856, 0x2cd02e7f2c58be8d, 0x2c3d4f952b6fad05, 0x299c0039291ed959, 0x265bda142373c3cb, 0x233775e623249f33, 0x2319a02320ca1e14, 0x205272172009709f, 0x1fe534221f640858, 0x1ca417791be93ebe, 0x1b33e2751b2bf85f, 0x17d0ca4d16fc6462, 0x16999e9c162240a7, 0x15f79dc7151a4bce, 0x13d671a713a5356d, 0x139f250013426edd, 0x12df71aa10645f1d, 0xfa1a5970f638cb9, 0xf0b53eb0ec58f20, 0xebc50dc0e563868, 0xe3fc1460db22e4b, 0xce122c20bc853f7, 0xb9c90190b5200e6, 0xa77c74b0979e2d3, 0x7c5d9a007bca0bc, 0x5c5bbb50537b5ad, 0x3c255f602764132, 0x163bb2b015f57bb, 0x123f38b000b7649], fw [0x6e83cf086cf85fc3, 0x6b05ebcb6a525803, 0x6993326a68142293, 0x67f42c8f6760d441, 0x675d022b670dd3f5, 0x65b4102765872079, 0x656cf1ad6453098d, 0x644aea25636b70e7, 0x6180dc7161770802, 0x60efeb875f3c17a2, 0x5e3e3aa55ca0df2b, 0x5c624ccf5b1bd829, 0x5abbd5955a176fe2, 0x59a557f7585fcc70, 0x57891ff454bfb5b5, 0x54a09d99531c8595, 0x522c14684fd61ce1, 0x4fd469354f9333f2, 0x4e4edeee4d8fd4fa, 0x4bf0a5c848867079, 0x466c792645948566, 0x453d419544c54067, 0x44aa0f8643d0d057, 0x439f5f874318d033, 0x420cd85d41eda8f5, 0x403d069d40390e61, 0x3fdad7c83f8be87b, 0x3d4df0733cffce62, 0x3a2911db39dc63de, 0x365d22a335c982c8, 0x355ee3a234e8a10c, 0x343a7d3233cf6405], fw [0xb5bfd605aff39c0c, 0xaf1f8eb4aeb2b18a, 0xae7315eaacd6b4a6, 0xabe9295da9e2b50a, 0xa97c0639a94149ff, 0xa925a3c6a6e34b23, 0xa54c723ca47d59c8, 0xa33caf18a1e02137, 0xa06a81fc9e67ed2a, 0x9ca646429c96368a, 0x9c023c259bfbd0b9, 0x9beb6b639bcfe12a, 0x9b92c2849b6c6a8b, 0x9b4bf25a9b13e875, 0x9a1722fe978f5bbc, 0x978bd6ef95ee200f, 0x95273c3294a7fb87, 0x93988a3c92ce53b5, 0x92392a5e9104873b, 0x8e797aba8e614931, 0x8e3e287e8d9a1e61, 0x8d7372fb8a250317, 0x86a2a231831b0974, 0x8160762580fe2064, 0x7e2b2b157c7ad3e3, 0x7c5f215d7c2a5bc3, 0x7b6e58f37a928e89, 0x79e738be79620a1f, 0x78c9bf6e768f2aa6, 0x7645260876223486, 0x754834a17341872f, 0x72cfdd5c713819b3], fw [0xf38fed28f360eff4, 0xf1191a43f0476851, 0xef049687ee2ac604, 0xeca84b42ec1fb40b, 0xea7a9ba2e9a6311b, 0xe92c13e7e87cc281, 0xe7a86e86e6d4a08b, 0xe6b72381e5771a06, 0xe11ab1cee0a4299a, 0xe0a2885ee07c2242, 0xdfbdb3cfde6d2ecb, 0xde0224d2dd5d5662, 0xdc9642a3dc4252cf, 0xda554250d961b2e9, 0xd6626674d4d7c59a, 0xd475a28fd27ab52e, 0xd269144fd1d6536f, 0xd163c87ccfee2cc6, 0xcf6c92d8cec888bb, 0xcebb9a7bcd8c7017, 0xcb4fdc3cca414718, 0xc9f67f3cc9e85b54, 0xc82c95d8c7af38b6, 0xc66fa7d6c58fbeb3, 0xc5147a8ec3b6eee7, 0xc38aff58c37e8543, 0xc35b18d0c25ede5f, 0xbed690cfbe8025b4, 0xbe021f90bda93e3d, 0xbd5ffc46bd568ece, 0xbce7be78bc8bff9f, 0xbbfee7cbba39039f], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff2a25fd, 0xfe1628d2fd97c7fa, 0xfcd3dce2fc40751d, 0xfc30c0bdfb258ded, 0xfad612bdfac3e5f5, 0xfa4478faf9d56af2, 0xf9766dc2f9603574, 0xf5061069f4041e01]]
def HTl5 : List ℕ := [fw [0x16343ca314adae38, 0x141b21ea13a491e8, 0x13125db312e5163b, 0x12c7ba9612588594, 0x124c775e1223b079, 0x11ee6968114e9a61, 0x1148f4ce11322102, 0xfff8eb70fd5829a, 0xfd1a1cc0f6a73c0, 0xf4adc270e3a214b, 0xe35d09d0d9d85ec, 0xd6923480d2cbd9e, 0xc6dd9df0c2dedce, 0xbd5ae3e0b79b917, 0xb6f71e00af7fb8d, 0xaa4bc5d09feedf9, 0x9306b6b086f6a74, 0x7e4f6a6078f12a8, 0x769b950070d02e6, 0x6d5db5806b5bf15, 0x68d3e7e06228d06, 0x5f5af44056a3bb5, 0x51867ce0517dd07, 0x4f5edc304c2797f, 0x4bec18204914db3, 0x4158665038555dd, 0x366267502fcb0fb, 0x2c7d7ce026dd7b5, 0x1cc264101b5841d, 0x1b18be1012c216d, 0x10465fb00f55e9b, 0xdb3d8400271685], fw [0x27ccdddd27870fd9, 0x2749dfa4272c8da7, 0x2713fe6c26e56f2d, 0x26a52370267ed55f, 0x2656ed2826021a54, 0x25cb870d25b9119c, 0x25529dc9253e0f02, 0x24e3ee6724856285, 0x241105f323e87af9, 0x23bc8b6a238559b9, 0x2381678e233775e6, 0x22f959f1227dbb9e, 0x22736a94224fb5eb, 0x2249f35a21be2475, 0x216dcafe216125e5, 0x210d815c20ef9027, 0x20b49522208bce3d, 0x206df87a2067d8dd, 0x205272171f9d7a8d, 0x1f8e66c51f116a99, 0x1eacec421e9b9646, 0x1e195cab1ddaca4f, 0x1d9bcb5e1d81cffb, 0x1d68847c1c9455a9, 0x1c3453151c119a18, 0x1b99368c1b8fed62, 0x19d849f019d78fa4, 0x1967a51319427eb5, 0x191cb4c518cefacb, 0x189db3ed187d3bbc, 0x18445ab317a146fb, 0x173219a016925bf3], fw [0x3b5fb63e3b31b188, 0x3b2ffeaa3affa9d4, 0x3ada879f3a87d830, 0x3a74b2bc3a14a4aa, 0x39bd490139ab36f5, 0x393c6ef93930312d, 0x391dbbb8391a84af, 0x3807a826379ab206, 0x37740073376a4d01, 0x370d283537028ce0, 0x36c0b221366a41dd, 0x35f3401535e6da4a, 0x34485adc33ba20a5, 0x3398cd243369b44c, 0x334dcfd732f11f67, 0x32e97f1632d1c96f, 0x32b33bf932b09733, 0x31e629213191f808, 0x311ab03230ec413b, 0x2ffc4c882f7db76b, 0x2f3ed6c02eeae97c, 0x2eba8fdb2e891ca6, 0x2e70dd432e6d59cc, 0x2df684892dbb5cbb, 0x2d94a9532d2559e3, 0x2c7e694b2c1418e4, 0x2be3faec2bd937b7, 0x2bad48282ba45f4c, 0x2b0bafea2b04416e, 0x2af36cd02a1f1591, 0x296caa0f29406135, 0x29070a9b28db1b0c], fw [0x4fbb57b14fb6a5fe, 0x4faeaaa24f9a5db1, 0x4f612eae4f18ca94, 0x4f129be14eebf07b, 0x4e5c52164df5dad0, 0x4d408aae4d1f7628, 0x4d09f1d54cb34139, 0x4c9ddc3a4c52ad42, 0x4c028c804be5d4d6, 0x4bc9bbe84baca0ed, 0x4ba61f084b9d8097, 0x4b97c5d94b27b16f, 0x4abdb97949a0ffde, 0x48f48897488e9171, 0x481b1fb14805bea1, 0x4670cf1b460485b8, 0x45b12c98457ba469, 0x456b89d5455ddf3a, 0x450e924844eab46a, 0x44a27a8e445cbf9a, 0x444ef80e435cb0a2, 0x42769de44273c96f, 0x4245c3f041ff956c, 0x41fab18b41715090, 0x403431de40096e93, 0x3fec7ffc3f9027c1, 0x3ef7dd103e4d7a21, 0x3e15107d3da2d943, 0x3d866fe63d6c31de, 0x3cf709113ce6d673, 0x3ca4bad53c72b077, 0x3c20340c3c07da31], fw [0x6407d96763d960e6, 0x63ad99d063589eb7, 0x61e2ff7c61c31146, 0x6180dc7161720837, 0x60df44f860bcd11f, 0x5f13a9835eca45ba, 0x5e2cda045dd572fc, 0x5dc94c725dbaf9e3, 0x5dad6ba45dab799b, 0x5d63e8e35ce4e80b, 0x5cc46fda5cc3d855, 0x5c8c65f55c624ccf, 0x5c4445725bdeeb16, 0x5b921bdc5b38fad1, 0x5aba7f995a638531, 0x59b7d3f95998a90b, 0x5989a8e659739c31, 0x595ca2d35904546f, 0x58db51805893dad2, 0x588ab565585ec5d6, 0x5845480557aa6a96, 0x57710693576ebbbd, 0x56abc461569fb9b2, 0x564d0ed455739286, 0x54c8aa2154698ef2, 0x53f83e2353b1a7de, 0x53adea625393afd6, 0x537ae1b85312ae53, 0x52894b0e5283a955, 0x527d04bb512ee876, 0x50d6969750bb7b94, 0x503614d34ff1f83a], fw [0x7d77654b7c6cd25c, 0x7c5b6f5f7c27a6cf, 0x7bc324ae7bb1811f, 0x7acdcc817ac9115c, 0x7a28b5107997ba03, 0x795870c478fa8973, 0x78a7d50f7856d74f, 0x778654537785d584, 0x7775c25c776634e5, 0x7706b45476a7b724, 0x76271990750ed9f7, 0x74b3a868746390b8, 0x744f42be737202d2, 0x735303cb72dfe5c7, 0x722571b07215b794, 0x716e7d85716c198c, 0x7135676370980c34, 0x6feb936a6f9518c6, 0x6f536e746e4a63a5, 0x6d78b1b36c8e76e4, 0x6c35dfe96c27dfda, 0x6bde20d06b5fa543, 0x6a9e214669d994a4, 0x690db7a1685bb1ca, 0x68016e0a6703b5dd, 0x66d77a7d66a9ea07, 0x665d5d4965c5ac8d, 0x65c5129865966b77, 0x6587fd3e654d7167, 0x64b52c9864a59e62, 0x64a1e7766453098d, 0x64483e7464162d59], fw [0x90249cde8f9d29ff, 0x8f84d8f58f186be8, 0x8f03fbb58eb67116, 0x8e6ef5088dcfde80, 0x8daaeb148d95a87a, 0x8d74e3618d61fd70, 0x8d3499ff8c983605, 0x8c3baa118c15dde4, 0x8bb7f64a8b8ee066, 0x8b8781c58b717a06, 0x8b7109668adda415, 0x8add00248a40b4bd, 0x8a126c1f89b4e054, 0x8978d7028952dc11, 0x89506566894bf7d3, 0x88f99d5488bb12ac, 0x88834a4387ecfd45, 0x87a910a887a5f695, 0x878011b3871550a0, 0x8644f53685fd515e, 0x8578dc46856bc872, 0x843d73c48425eeac, 0x83d75bdf8345de3a, 0x82fe8c82821b285b, 0x81f673b2815d6efa, 0x8153e06981259573, 0x8083a106807a1265, 0x804f0e4f8035d709, 0x7fa78a8f7f9bd5a0, 0x7ee7f4ec7ecf0c4e, 0x7eb8da197e7a9360, 0x7e603bf87e047d1f], fw [0xa3c880f9a39c916a, 0xa390df55a38d2371, 0xa3725733a29ba84a, 0xa2932f4ea21ca71a, 0xa136314fa11d1360, 0xa0e29f67a073be53, 0xa06a81fca055e890, 0xa02abcdba023ccc4, 0x9fe5ac4b9fbd7488, 0x9f822edc9f1f72fa, 0x9ed5d3e29e6958c2, 0x9dc716a29dbad04f, 0x9db64e229d83bb74, 0x9d3ab9fc9c9551b5, 0x9c92d7259a7dfba8, 0x991a881b98e5c6ff, 0x9879574798652bd2, 0x964eb6e59622c756, 0x9612fd4f95ee200f, 0x95d735d7959e925e, 0x959def1295488a08, 0x9512c180945f7894, 0x942dadbf93ff14e7, 0x93f5448393cae7f9, 0x9361c624935c10e3, 0x934ed11392f35d88, 0x926487439222a8b9, 0x9166aa4691412224, 0x911a11189104873b, 0x90e51058908f9908, 0x9087ccec9073b83a, 0x9041063b903417fb], fw [0xb9cb3bbab8ab240b, 0xb75a5b38b6f1d266, 0xb6b39a60b6170161, 0xb5c73640b5b01d0e, 0xb5802fdeb5086654, 0xb40985dab3b6a3f4, 0xb38e6c00b2facc25, 0xb29197c3b2902cff, 0xb22a9eadb1fa9ff4, 0xb1d23369b1cba2c0, 0xb19f0aa3b195c49b, 0xb16ffe82b16bc68f, 0xb0ffaa89b0a29a22, 0xb02bc630aff6d9e4, 0xaf5bc0feaf5200b9, 0xaebe0654ae856dc1, 0xae815545ae7b7c2f, 0xae5fb1d4ae20c8c2, 0xade63c60ad98318b, 0xad2320b4aca0434e, 0xabf31922abebd938, 0xab1eae9baaa49167, 0xaa913365aa2541b3, 0xaa08114eaa0177dc, 0xa9d6286da98cf702, 0xa920ec06a8e22513, 0xa8a0f662a7ae3146, 0xa73aa91ea6cd4996, 0xa67d2650a615d133, 0xa5a150c5a5473a99, 0xa521d64da4dc042a, 0xa4375332a3d8cfcc], fw [0xc944c35cc93e571b, 0xc9306907c9074e5a, 0xc825b89cc81c4a02, 0xc73e3930c729a127, 0xc6e33444c6b03328, 0xc6592f56c6541567, 0xc5ee282fc59c56fc, 0xc570676dc53ad371, 0xc524892ec4e90dad, 0xc4be4cbcc3c0abc3, 0xc3931445c2dddc12, 0xc2d7d536c2c5cec3, 0xc262990ec1f92ea6, 0xc1f689c4c1db58e3, 0xc183f3c4c166981f, 0xc10349d3c0da9de2, 0xc0d0a8e4c0c28e02, 0xc0a2a37dc08d5ee3, 0xc05e52d9c04af81b, 0xc04a1990c01343d2, 0xbffe728cbfb938c2, 0xbf8ea652bf2ffc1f, 0xbf1ef252bf10457a, 0xbf0ae311bef07ccf, 0xbedb6774be4881ca, 0xbdf29fd2bdee9b86, 0xbdb8f29dbda93e3d, 0xbd6e4ffabcb48e21, 0xbc9e0b6dbc5a5fde, 0xbc3c6375bc1ffa18, 0xbbbcf67abaeeeb42, 0xbad8b2f4b9eeb155], fw [0xd7701b42d748b93f, 0xd71ecb9cd67df30e, 0xd62c2a4cd61d24a8, 0xd59115cdd54eef22, 0xd51db2e8d51aa88e, 0xd517a27bd4baec58, 0xd46a9767d46185a2, 0xd45faef4d457ef25, 0xd4209c62d3081db2, 0xd26a797cd255796a, 0xd2487b72d1d1e6f6, 0xd16908a7d1549785, 0xd11d3387d11a2312, 0xd0dc0a34d0ca5c85, 0xd0a06991d08dfc4d, 0xd083d166d081873b, 0xd04dcef2d016755a, 0xcfceb5e3cfc15e6a, 0xcfb83ec1cf793e93, 0xcf6c92d8cf5d5dc5, 0xcf2aabc6cec888bb, 0xce59a03dce3c5816, 0xcddd7e1dcdbfd509, 0xcd73600acd589a93, 0xcd44483ecd40d172, 0xcd29ebd0cd150d94, 0xcd07663eccefe47c, 0xccca7e61ccc47d4f, 0xcbf044c6cbb6eae5, 0xcb80284bcb393b1f, 0xcb248725caf2604e, 0xcac11e57ca30cf2e], fw [0xe7d4578fe7ccff37, 0xe783a160e75b3e05, 0xe6b091d4e61fa0ea, 0xe607477ee4cd81ce, 0xe4a37eeee49d1cae, 0xe4921d9ee4905f62, 0xe42cc05ae3c5a9b5, 0xe3bf3241e37697a5, 0xe2e55984e29f5ecf, 0xe29e3b0ae2429b8f, 0xe202c67de1fb54b2, 0xe1f10fece1caef92, 0xe1a228ade197802b, 0xe1920232e18452ea, 0xe181ee1ae116c215, 0xe0c971c8e098520a, 0xe0651ebbdffef9d5, 0xdfcffeb1df882410, 0xdeb225cedeab6801, 0xde566ae2de1c94f4, 0xddc450b3dd90ea4a, 0xdd0f9764dcac5ff0, 0xdca475dadc6d60ff, 0xdc6b1124dc4252cf, 0xdbed1232dbded166, 0xdb7e362bdb6f8402, 0xdb0bf017dac38eec, 0xda41c749da38bc1e, 0xd9d22888d9d052fc, 0xd993962cd94947c8, 0xd91ee987d874e1dd, 0xd7ed1ef2d7dd726c], fw [0xfde0cd7bfd299a77, 0xfcff6607fcc7f308, 0xfc5aab6ffc429e2b, 0xfbb6a152fb54e159, 0xfb1537b5facf9632, 0xfab9e324fab9b6d0, 0xf9906abaf972edb0, 0xf96b436bf837700e, 0xf7d5a01ef7c3d7e6, 0xf7aa0592f7420043, 0xf6d7611df6926ada, 0xf6611e87f608b3e3, 0xf5b2faadf5a2a859, 0xf547e180f4b6cdf0, 0xf472fa4ef4722945, 0xf3c99669f3c07403, 0xf3829dadf3549bea, 0xf3518195f3501dee, 0xf32964a8f2ffdfc2, 0xf29753c1f2797dfe, 0xf1e8f297f13a920a, 0xf112a6f8f09c1e90, 0xf036f654f0102e19, 0xef751ec6eeb88c08, 0xee6c75d1ee48abfa, 0xedd13c08edb5cd10, 0xec59b013ec2313aa, 0xec1d7d18eb9a2511, 0xea0f71e1e9fe82fa, 0xe982bef0e94b4ffc, 0xe938bf37e91cdc57, 0xe8a94091e8373528], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffee09a8ffe69033, 0xff6fabe6fe7b4f6f, 0xfe784bddfe1628d2]]
def HTl6 : List ℕ := [fw [0xa6d84280a5a833a, 0xa070ef1097e3c21, 0x9773b8608c20edb, 0x8bcf989089c4cd9, 0x88e7826086b8cc6, 0x86432e6080eed77, 0x7eb340d07e6e801, 0x7d6e8a307d4de60, 0x796a349079358c2, 0x78db019077d0338, 0x725963406f421e9, 0x6e5a85506e40755, 0x6b06531069a13fa, 0x681aec8067d4135, 0x66d0615066386a4, 0x632abbe061af80e, 0x5d53d1a05ca1fbd, 0x5b8d3bd05531df5, 0x53fadf5050b6c08, 0x4e883a304d73ff7, 0x4b15b150476dc3d, 0x3865fa903763e98, 0x3732f0b0369c250, 0x364155f032df3a5, 0x2e9ce1002cc4810, 0x29b19ab0233208c, 0x21a333801e7c243, 0x1acaf5e0181ec13, 0x157380e014f3e3c, 0x146e1b4013ac0d0, 0x108a541009d20bb, 0x57234a002fd5e4], fw [0x12e64e0e12de58d9, 0x12cf387412a765f6, 0x12a583721279d36a, 0x126127c312494bdd, 0x1233f91411d096b5, 0x11a18a94118e1d36, 0x1154ef6610f1cf55, 0x10e6f23110d9ac2e, 0x10d63622109f6ffc, 0x106df23c1028e805, 0x1024a6ea10169693, 0x100db1730ffe0095, 0xfa192ff0f965e6b, 0xf95d0a50f897ebf, 0xf68221a0f39b829, 0xef603ce0e97f3a8, 0xe9041490e826f55, 0xe7e30200e726b86, 0xe35d09d0e2bbeb9, 0xe1659ba0dcc3755, 0xdc39a930d9d85ec, 0xd7b0a000d5e5256, 0xd5bda720d438abd, 0xd36ebf50d315493, 0xd16867e0cf60e3d, 0xcd97a9a0ccbaaf5, 0xcaf41980c7d2f5b, 0xc6e5dd50c6d33e1, 0xc687b610c49b54a, 0xc107ebf0ba03e6a, 0xb22ff7e0af35b81, 0xadc34760adb1e31], fw [0x1d9bcb5e1d7e5c4f, 0x1d5768961cf427fd, 0x1ceebdea1cb42366, 0x1c5dd34a1c39dbdb, 0x1c32fd191bfeb92e, 0x1b8cad541b861adb, 0x1b1059911b0d637f, 0x1b0226661aec19b1, 0x1ab60d2c1a2fec6b, 0x1a0c585219c42087, 0x19c1537319b5fe34, 0x19a6040019924752, 0x195a1b411939907c, 0x18e7393d18b17973, 0x186d51ee1853ff1d, 0x1819a4c317ce1cd0, 0x1780c3b7176118e4, 0x16ef265716ca7f17, 0x16c01a3616ad8b85, 0x166e1db2166dc338, 0x1662bc2516396898, 0x1634afe21628e2b3, 0x1626c41716171061, 0x160b3d5915e97553, 0x15df4c5715d8e033, 0x15c8e70d15b87b2a, 0x15a3a3301573de3f, 0x1569d649154777a7, 0x15156f2c14f35f38, 0x14992fb4146da54d, 0x13ad49dc1365f9dd, 0x13504a9f134446b1], fw [0x27007abe268a76ea, 0x267ed55f2666e63d, 0x262c597725ce27e2, 0x25cb870d25c59f27, 0x25b9119c258d4296, 0x25603874254145a0, 0x2532258625261750, 0x24fd506b24df7aa8, 0x2496692b246bf280, 0x24589f7323fda744, 0x23dcf9a423b1564d, 0x23770657236a393e, 0x230f682422fbfac6, 0x22f959f122f729cc, 0x22bd5c71225c4496, 0x224413b222354e9f, 0x22198f07220d4d8c, 0x2206a65621e69e43, 0x21bef0d421ac7b07, 0x21700e5f21689c94, 0x214cb5b221241a03, 0x210f708f210a192e, 0x2108b2c2210371ff, 0x20d051e320bb3be5, 0x20a3a0951fee350b, 0x1fd2669d1f999c49, 0x1f4df07c1f078dc0, 0x1ee398601edcfe5f, 0x1e84640e1e5f0c33, 0x1e5eda701e5de550, 0x1e4911d21ddd6b24, 0x1ddaca4f1dbcc2f2], fw [0x31eb0a8b31b9d251, 0x3151c609311461a7, 0x310d964630f8b2a0, 0x30e7ade73093a041, 0x30756b5030557d1a, 0x305175f0303dae93, 0x3013785a2fcce9c3, 0x2fc2e1252f6800be, 0x2f3083022f0ac1f8, 0x2e7387632dd945e9, 0x2da05d5a2d9da44f, 0x2d569e502cc18f8f, 0x2cbdc6dc2cb042c1, 0x2ca677ba2bf654b7, 0x2be61d002bb6b723, 0x2bb29ea72b7753df, 0x2b56dbae2b521224, 0x2b4d07582b37d038, 0x2b32e64e2b16f185, 0x2b0380dc2b0024e2, 0x2aa7805b2a5d112a, 0x2a3332cb2a0e6870, 0x2a0bb99229f28f1f, 0x29ecfd6829d42f4a, 0x29d18cb029872e69, 0x2979eb8a29070a9b, 0x28db1b0c287c335d, 0x2865f034284ff7fd, 0x282df7c627dde29c, 0x27d5dac927c2af8a, 0x2796c043275bf55f, 0x2714c926270ee8f7], fw [0x3a9bf38f3a813b8d, 0x3a7306f33a42da08, 0x3a20528f3a05a9d3, 0x39f8054f39f31e96, 0x39cf54cf39b1a156, 0x3970d20939308d1a, 0x38fed1d338fe5304, 0x38ee3fdc38ebdd93, 0x38d60f6338d5b84d, 0x38c0c62038a0f37a, 0x388516e6383c4985, 0x382034a437e580fa, 0x37e54d6c37337cb7, 0x36e69c9536d4e6a1, 0x36c0553b36875777, 0x3680cfea365db65e, 0x365b0780362c25e8, 0x3628e8bd35f34015, 0x35f289b835dc6d6d, 0x35dc0e38352f34c3, 0x34ff9e1134cb814b, 0x349311b433f89dd0, 0x33f2d17633e4e3c2, 0x339def303347986c, 0x3345b08533393ec6, 0x3323a30c33058422, 0x32f7d58b32f52318, 0x32c0cdac32c0c116, 0x32b91bea326e7394, 0x32537f71324450c3, 0x322ff16f32291975, 0x3221cc553214ed15], fw [0x43a49dfc436673ed, 0x434623d842ea6e15, 0x42a62206429e12f3, 0x427a46374277acd4, 0x424d01864240765c, 0x42376e62422b72ed, 0x421a570f41fc1e86, 0x41dc7d0a41ae5489, 0x4195d70e41820c5e, 0x417530f5412923fb, 0x4114532040fbea23, 0x40d5de4e4060726c, 0x4032e23640315799, 0x4016b9763ff7c197, 0x3f48391f3ec88d9a, 0x3e97e1813e8f61ab, 0x3e7dff3e3e786ead, 0x3e5abb9c3e349335, 0x3e1008013e0be744, 0x3e01edde3de7ae05, 0x3dd902633dd83c16, 0x3dd3ecdf3d7c417d, 0x3d739c933d348043, 0x3d26c4303d04b932, 0x3cea82243ce8f793, 0x3cbccf893cb6aadb, 0x3c8cfc813c418edc, 0x3c21c6313bd8e478, 0x3bb74eac3b7c4600, 0x3b4ba4d33b290b63, 0x3b23e9343b1580e9, 0x3b00a8253ac82c2a], fw [0x4c96e8f34c806722, 0x4c4abb964c3befc4, 0x4c09d11f4c031352, 0x4c01c37d4b8ae99f, 0x4b883cf44b682789, 0x4b2bd87d4b10581e, 0x4b0ec77f4af15482, 0x4af11e6b4add3652, 0x4a89e3f54a7591a0, 0x4a721ad44a43ecf3, 0x4a3a960b4a0a092f, 0x4a05432649fbc7c3, 0x49f3961149ee2703, 0x49dc2cd249c2ea81, 0x49bfd2df499344b4, 0x4970e03349657ac5, 0x49260c0c49218e28, 0x4916b2a148ded51e, 0x488dce204809eb44, 0x4770481a47621890, 0x46fe652b46f6143b, 0x46eb417d46c2c515, 0x46c047f24672d121, 0x4643c5004616c55e, 0x45ffc59445db77d0, 0x459e6c2c456b705d, 0x4534104b450a59ee, 0x44ec8e9e44cb2271, 0x44c1f38a44ac13b7, 0x44a3b137445aea89, 0x43e082c443d29261, 0x43c0457c43a80b6a], fw [0x5312ae5352e30e85, 0x52c5cbfb52b4bcf1, 0x52928e98527fa590, 0x527d04bb5273fda6, 0x5269c7b35255f7ec, 0x5208168851ec35ba, 0x51b556d651b3a73f, 0x51ab23b35190f856, 0x51563c525151e5c4, 0x514ad50f513bdc8c, 0x5129312751225eee, 0x5115a77f51159603, 0x50c146295090e968, 0x5046ea0d503c5d55, 0x503967144fe77288, 0x4fe64c3d4fe017d7, 0x4fdcd7054fd0a903, 0x4fbbf3254fb5c1db, 0x4f7e5ac74f79c4d4, 0x4f2368944f0122a1, 0x4ef0ff9f4eed60e1, 0x4ee17a234edbfe3b, 0x4edabc564eb1d456, 0x4eb024e14ead177f, 0x4e9a52094e5c4a12, 0x4e099e9c4dfeca5e, 0x4d8e5b644d65947f, 0x4d6178224d58a63f, 0x4d395c2d4d307ceb, 0x4d0104b64cffff45, 0x4cee449c4ce986e6, 0x4ccb14b44c9ddc3a], fw [0x5b114e825b012244, 0x5af59a155adf5e93, 0x5ad157e65a8672ec, 0x5a7c6f655a6ba5a7, 0x5a52a9d05a40e0c6, 0x59dda95259c08cd4, 0x597aca7d5968c25a, 0x592f9b5e592c994a, 0x590e3dc559005afd, 0x58ecbe6f58de25aa, 0x583d3979580f70d1, 0x57f4d84e57d36fa4, 0x57b1a29057a67e99, 0x577830da57365f8c, 0x57170fde57166c92, 0x57019c5e56f2cf33, 0x56dcee9856daafaf, 0x56ccefad56c10788, 0x56a99576569c7b1a, 0x56839d6c565a6c2e, 0x5636509456212584, 0x5610581e5605fc7f, 0x5600d82155f52332, 0x55b2f69755a62b3f, 0x55a1f5fd553930aa, 0x550ebbce55081e55, 0x55020ac854da43a4, 0x54d7610a54d48e63, 0x54d4517d5441e8a3, 0x540c762753d030ac, 0x53bf960853b574c1, 0x537ae1b8535ddbca], fw [0x62f1df0262a4e899, 0x626e4de4623acea0, 0x61e2ff7c61ce6610, 0x61b8cc6c619c4a44, 0x6180dc716135f208, 0x6129ad5760fefa83, 0x60fe955a60fcd033, 0x60f6f31760cb2466, 0x6082213c60654bac, 0x601fb1e65ffffe09, 0x5ff9161a5fd520ba, 0x5fd0a8315fb7bd92, 0x5fa970515f89dc8c, 0x5f777c2c5f5b047b, 0x5f52eae65f3531b7, 0x5f2ecba25f094998, 0x5efc38f45edc97d5, 0x5eca45ba5ec8c98d, 0x5ec34b945ec10023, 0x5eb3377c5eac78b3, 0x5e768be45e464ad7, 0x5e38f2445e2ccd67, 0x5e1007b95e0b54a5, 0x5dfabb2a5de59cf4, 0x5de37b9e5dc61b56, 0x5dc4b5135d9892d2, 0x5d6e9e325d0a3a8f, 0x5cdb31725cca3ae6, 0x5cb96d725c903b49, 0x5c75f7b75c4d4b57, 0x5bb052c65b63e28f, 0x5b6081fd5b37a312], fw [0x6c4d3c236c3642c5, 0x6be9d56a6baa5269, 0x6b9dbf336b79f55c, 0x6b518ab96b455706, 0x6b194ad86b0a3667, 0x6b0112346afff0ca, 0x6af6a7f36abcbfcf, 0x6aa75aa66a5aa293, 0x6a47aef86a162977, 0x69e29fb269b55e75, 0x6926aec66917a766, 0x68f2dc9468b3269e, 0x686f885d682ee518, 0x67f17afc67c91fab, 0x678e6a12678150aa, 0x66e8e69a66bfb819, 0x66b7278166b40852, 0x669bd8bb66920035, 0x668d2a7c6673e0ef, 0x666d4fc86669b491, 0x666748a2665481aa, 0x66457a4a66130bee, 0x65fb797a65afd0b2, 0x65a437e06596b611, 0x65407b0065404c06, 0x6505a0f164f8842e, 0x64cbf5b2649cc755, 0x6484ebeb640a215a, 0x63e1db3663978775, 0x63951b86638de791, 0x635ef2c7634807d1, 0x63105576630736d4], fw [0x782c17e078137986, 0x77fd413877a93716, 0x7788e4dd77598455, 0x773fb3c0773a43c7, 0x76d50c7676d1f788, 0x767d1a5676732f44, 0x7646db9075b75261, 0x75af49a07586e2df, 0x756c188875467f6a, 0x7525a00c7506e980, 0x74d81a31747349a5, 0x7408aa7f73ffca6c, 0x73eae2aa73dd0906, 0x73c3b43c739b0f27, 0x7394078e72e4440f, 0x721b17a27204c307, 0x71fd11b171e81752, 0x71a443b070fadfcb, 0x70c8e20b70b3e70f, 0x70af12ee7082caf7, 0x705aae0a70598918, 0x702eddb370216a7e, 0x6ff3f9af6fb62607, 0x6fa74d856f8c154a, 0x6f6f8b3e6f51d443, 0x6ed9d8496eb88b08, 0x6eb451b86ead7434, 0x6e86d2c56e18c0ce, 0x6df4c5006deb2724, 0x6dccf7c36d7209d5, 0x6d515b366d1968c3, 0x6c8d23ec6c623254], fw [0x8189edde81240397, 0x80ea9b6280976fd2, 0x807e8f458068fa4f, 0x8060d5247ffc637a, 0x7ff9212b7fcf621a, 0x7fca0fee7fbf83d9, 0x7f97f0eb7f7959b0, 0x7f6335c07f5904b4, 0x7f4a41137f3d0b87, 0x7ee6cd7a7eca641d, 0x7ec30bd97eb7c0c2, 0x7eb026157e8caa56, 0x7e866fb67e6524ed, 0x7e5b04fe7e41863c, 0x7e0c86e17dfaec5e, 0x7dd2dd5e7dc731c1, 0x7d9b173c7d2b1edd, 0x7d1823a77d17d995, 0x7cb334967ca0f548, 0x7c7813f77c75a5bf, 0x7c6cd25c7c34d3be, 0x7c2a9d5f7c09a49f, 0x7b8d7be97b8513b5, 0x7b83e1a37b3683f6, 0x7add80e17adb0dfc, 0x7acdcc817ac5d63e, 0x7a83576179e67103, 0x79c299b179b11a6f, 0x79993120798bf4d1, 0x7936fd3b78dc5cbc, 0x78ab1abe788176bc, 0x784859ae78468117], fw [0x899fcaa4899e361c, 0x89815716897c8921, 0x896b1ec88958bfa7, 0x895419b789206424, 0x89158c6c8906f79b, 0x8900b98288fae1ee, 0x88e97a9188d0ac80, 0x88b67b938890b6b0, 0x8861d0748816ee92, 0x87ea141087e879e9, 0x87dfd72587c51421, 0x8763b04b86fd3502, 0x8662e55f86618b2d, 0x862dcd0185de16f8, 0x85b70d7785a0b3d1, 0x853b7e1c84e00dbe, 0x84c05c058462c774, 0x8457fc47843e4c43, 0x8421e2e683dfe68d, 0x83d6ab1e83d4c16c, 0x83b54e238390345a, 0x837e19cd83558d80, 0x8353d663834229b4, 0x8341196383225c08, 0x82f2529882cd6cd2, 0x82c9ea4782b93347, 0x82899e4f825f61b5, 0x82531b628249b12b, 0x82492664822fabe7, 0x81f00adf81cd2488, 0x81c2971081a9e0af, 0x818f4a61818bc152], fw [0x91a58d36918ef2da, 0x91819094915490f2, 0x90f1bc1390e51058, 0x90d5db45908f9908, 0x9086e1919041063b, 0x902758ab8ff903f3, 0x8fa35cb08f9f9e53, 0x8f7dc0bb8f55fb9d, 0x8f350f518f251706, 0x8f0881358f03fbb5, 0x8ee95b4a8ebcc5be, 0x8ea269508ea05c61, 0x8e98fc6d8e7fe3be, 0x8e6ef5088e53a21d, 0x8e3eb1568e244994, 0x8e0098788db07831, 0x8da85faa8da2b14e, 0x8d56e5f08d556e86, 0x8d42c40d8d12ad94, 0x8d0201988cf6f879, 0x8cdccd058c772013, 0x8c64584b8c538432, 0x8c4b9e038c4b5e71, 0x8c3c45858c3baa11, 0x8c1248708c0055fa, 0x8b8175018b5460e8, 0x8b3077418b29b974, 0x8b1e6d3e8af1888b, 0x8abaa7058ab47506, 0x8a655fb68a4f624e, 0x8a399bd88a2f9924, 0x89ef0ca589d39708], fw [0x991f1c5598c136bf, 0x98b06cdf98a9499a, 0x989aebf1986ea56c, 0x9844c64d9834a675, 0x98349c0397fc4caf, 0x97d0625e97b28fe2, 0x975af13b97467460, 0x9729f6769709934d, 0x96f93df396d60971, 0x96a367229693260e, 0x9680b09d962f6e14, 0x95d82c7495a80d95, 0x959919e2957f6b1d, 0x95783fe4955a3212, 0x9547a2ae951cf095, 0x9519f86694fe11ea, 0x94f6c41e94d6f28a, 0x94d060f094ca7668, 0x94c3f6d0949e86d9, 0x9494a986946c7a9f, 0x946362fd943c66ad, 0x942710d793cd3f45, 0x93c79d8c93c0f8f2, 0x938bb38f93658600, 0x935f4ec3935d40f8, 0x935d30a89318c650, 0x92aecc2c92903dd4, 0x92812a81927e3e35, 0x9275759292737d66, 0x9258da07923c30bf, 0x9204c56e91dfa63a, 0x91d7a8ef91ac4db0], fw [0xa02a3a65a023e581, 0xa00e39f19fee5c89, 0x9f6e76089f6729d3, 0x9f5b9c4a9f3cce33, 0x9f0967ca9eef7dd6, 0x9eef6dd29ea67c5e, 0x9e926f429e8814e4, 0x9e7f062e9e6121b7, 0x9e4aaa959e4aa958, 0x9e3da37e9e20d984, 0x9df7606d9de5de7f, 0x9dbad04f9db97b93, 0x9d98ca539d83bb74, 0x9d7e9ceb9cf6b3ab, 0x9ceef2009cec456f, 0x9cec0c119cc11dae, 0x9cbfb0229c5240dd, 0x9c3c0c6c9c32e654, 0x9c118b5e9bf33b6a, 0x9bd33d469ba77968, 0x9b899bf89b777ed7, 0x9b5cea359b57b942, 0x9b4aa6089b438731, 0x9b35e08f9b0c13ac, 0x9b0840769aefaa4f, 0x9ac69d379a82b09a, 0x9a5abcff9a4fe666, 0x9a3e8a1099eef092, 0x99cea99c99c27b88, 0x99a561b399a2ba0d, 0x9984891799659c72, 0x9942e375992c4250], fw [0xa82b3488a8283e33, 0xa7f2ef2da788dd4f, 0xa74f55bea7188aa3, 0xa7074db1a6f77656, 0xa66fc2eca660b1c2, 0xa645ff4ea63b6616, 0xa63853f8a635b0d5, 0xa62b7210a62ae461, 0xa6236690a60c6469, 0xa55f5b3ea53e2735, 0xa521d64da4fe273a, 0xa4f8e5d3a4dc042a, 0xa4cfdecea4935b4c, 0xa45dd704a417dc4f, 0xa416b88aa415d32d, 0xa39d95d0a373d232, 0xa36938faa3553926, 0xa34d582ca33363b1, 0xa30ffdaba2fcd06a, 0xa2ef6e24a2e0670d, 0xa2c8fc87a298bd88, 0xa276c9f1a2742b20, 0xa26f585fa237a6ef, 0xa236c7aca22bd798, 0xa2285bb9a2219dec, 0xa1827221a1777755, 0xa13a91dea119c456, 0xa110dc63a106bb28, 0xa100a190a0edd4c7, 0xa0cb919ca0c1c8c5, 0xa08ba8afa08b8c4c, 0xa04c8cd5a02aa34e], fw [0xb2fd6cb6b2e6870a, 0xb2d788f1b2943898, 0xb26c6fc4b207755d, 0xb1d5f461b1964cd8, 0xb16b8f7db14833c1, 0xb1285a98b0ed9c46, 0xb0ed4685b0eb6a02, 0xb0a51ae9b07f1934, 0xb077e28cb05d5b66, 0xb04df2ecb0310988, 0xb02b761ab01459ee, 0xafece3beafe48556, 0xafcbe4ccaf5dec38, 0xaf17727eaec0b651, 0xae3b6b8cae36014b, 0xae1cead8addedd14, 0xadd2edcdadc6b233, 0xada206d1ad7aac9a, 0xad18e64dacd29db3, 0xacbcdc8bac61fbe3, 0xac4fef43ac356520, 0xac04e5ccabfbbec1, 0xabebd938abea635f, 0xab910415ab636288, 0xab3ecbc4ab33852d, 0xab30ceb6ab27cde6, 0xaaf5ca4caaeca618, 0xaada5b54aa21be11, 0xa9afb2a8a99fa2d8, 0xa98174b1a9456241, 0xa90a8114a8de9185, 0xa8930006a851e7f0], fw [0xba606eaaba5263ed, 0xb9bfc580b9afed8e, 0xb96b50bfb938f07f, 0xb93427bab91ba4d0, 0xb90501e0b8f7889c, 0xb8b149d1b89ac07b, 0xb87b349cb8796f9d, 0xb85cd8aab854a244, 0xb8449351b830f331, 0xb8044c28b801cb94, 0xb7ec2680b7dda07c, 0xb7a398ddb76c24b3, 0xb70d6088b6e90bb0, 0xb666c363b6584767, 0xb64f0515b63dbc5e, 0xb62f4b70b5ff5a5a, 0xb5cf99d2b5bffd01, 0xb5b4a01eb559f2c3, 0xb54213e9b538f183, 0xb50b7360b504b593, 0xb4a135deb49322cc, 0xb48facfdb48c13ea, 0xb4668e87b45d608f, 0xb45b98e1b4586d88, 0xb400bfa9b3fbef61, 0xb3f1fb7eb3ea37dc, 0xb3e3138eb3db6ce1, 0xb3da2458b3a1955d, 0xb38fc346b387de68, 0xb385accbb35f27ea, 0xb33fb6fdb32f8882, 0xb32798edb31823a7], fw [0xc3aabba1c37c3a14, 0xc3471b45c344a3bc, 0xc3056622c2ec30cd, 0xc2e275f5c2e0ebc2, 0xc2acedc6c29cd332, 0xc2602f99c23c6b46, 0xc1f92ea6c1f9205c, 0xc1d3c3ebc1bbd07c, 0xc1b5dbf2c1b512af, 0xc180416bc176faa6, 0xc1551c21c0e82966, 0xc0d465f4c0a9e41c, 0xc0a2068fc09c4304, 0xc09a94f8c08ab4b4, 0xc04b3d4fbff3ccef, 0xbfd481a8bf8ea652, 0xbf3e4d85bf30dec9, 0xbf1ad2afbeda125c, 0xbe85677ebe60339c, 0xbe407088be1a9f4d, 0xbe006062bdcfd973, 0xbd8e84b6bd7db19f, 0xbd6322f3bd21ff53, 0xbd1cf372bcfee1a5, 0xbcdc4fb8bcdb17ce, 0xbcc08998bc9d40da, 0xbc943bf0bc91f29c, 0xbc8db535bc7e4a87, 0xbb8281c5bb26cf60, 0xbb20f610bb19fff1, 0xbb06c216bb051fcb, 0xbac0d59cba9c64fb], fw [0xcc914386cc4a13f1, 0xcc23d8bccc1d39d8, 0xcc072112cb8d9b73, 0xcb5f2593cb29604a, 0xcaff15d7ca9213fd, 0xca8db187ca8af07e, 0xca71d40bca4a4801, 0xca19c195ca072276, 0xc9ff06e3c9e7e7ef, 0xc9729b5cc933d5dd, 0xc917a793c9171e33, 0xc915d00ec8d2cb90, 0xc8d1d267c88c6605, 0xc866bd0ec83bfa0d, 0xc8355f08c7e7ad57, 0xc79b2d5bc7728624, 0xc72d2c68c7237c38, 0xc71ca952c69ec249, 0xc6680bf2c65c8817, 0xc6373efdc618d990, 0xc5d46c17c59cf0a5, 0xc58e03e0c58cd611, 0xc569ccf1c55bfe4e, 0xc50984e5c4f7f145, 0xc4f38a5bc4c3c6ca, 0xc4abab6ec48dfd98, 0xc46d01b9c465fcae, 0xc4518ecac44a7c36, 0xc4456681c44539bc, 0xc44280b9c4319125, 0xc4136683c3e65530, 0xc3da4d54c3b342c5], fw [0xd5bbfec2d59f6eb5, 0xd5939f65d5900f33, 0xd552254ad53df537, 0xd52bfa9dd5299bfa, 0xd5136eccd4b4f8d5, 0xd4a0051ad4403811, 0xd3f973e2d3eac0c1, 0xd3d1030fd3b60b6e, 0xd3aa48d6d39c2df4, 0xd37e5831d3560d6b, 0xd3492912d343d2a4, 0xd323b982d321409a, 0xd31a1d08d3029aa8, 0xd2ece3c4d2dcd546, 0xd2c17249d2aa9e7d, 0xd2a4dbe3d2487b72, 0xd1f89244d1da8472, 0xd1ca1cc1d1bb51b9, 0xd19ad84fd19731a3, 0xd1780c32d15034b2, 0xd0e2f13bd0dc0044, 0xd0d0e1f6d0ac2b15, 0xd0aa65b5d047efec, 0xd036362ecfd8bde3, 0xcfae4e18cf91e4bb, 0xcf3b7ebbcf1c2914, 0xcef220d2ce8bb934, 0xce6031d3ce0b684d, 0xcda66b49cd44483e, 0xcd3d265dcd396e67, 0xccfbea81cce7ef5b, 0xcce4802bccb56e3d], fw [0xe0de1d5be0c2e1be, 0xe0ba9387e08a06a4, 0xe089e814e07e8600, 0xe01de830dfe10630, 0xdf9804b8df494ee7, 0xdf41bc37df1448d9, 0xdef45aa3dee55b27, 0xdee0de3edec04fdc, 0xdeb225ceddee1a7c, 0xddbacbaedd8a1793, 0xdcea46badc6591ae, 0xdb7af22adb6b7702, 0xdb3deaeadaff588e, 0xdae12844da953240, 0xda8ea05dda6ed3f2, 0xda163168da0b6afb, 0xd9f5b937d9c6cb85, 0xd9b8e3e8d9aaf522, 0xd993962cd988bc55, 0xd9758ecfd95f47ab, 0xd8fda91ad8c72542, 0xd8c36539d8b47ba1, 0xd859d652d7fe27b9, 0xd7e0535dd7ba6835, 0xd7b268a2d79007f9, 0xd74e9514d73bc4e3, 0xd6fcd82fd6fc2eee, 0xd6c9f268d6c9972b, 0xd6baf243d6a057c0, 0xd69439c0d68dec30, 0xd67c75f2d61a9b7f, 0xd6002c83d5cee0f5], fw [0xe8e2a798e890eea0, 0xe87cfe06e86ab5bf, 0xe81da0ebe8155422, 0xe7e34ec2e7cf6aa3, 0xe77a97cfe76e0563, 0xe76d4552e7497a3b, 0xe7250219e6b68c7d, 0xe6b091d4e68df0d0, 0xe67ba861e668a5d3, 0xe6679021e63dc5d3, 0xe5ea6e2de5cb9de8, 0xe5c3c14de5c2cb2b, 0xe5bb2e66e5ae829b, 0xe58cfb27e503c98f, 0xe4ab86e8e48f1e2a, 0xe43eb822e434ff3a, 0xe40ec22ce409fd6c, 0xe3ae76b3e39678b7, 0xe35c33c0e3481040, 0xe33a7b4ee3290cf8, 0xe30e5700e30c1ee5, 0xe30831c3e2f0154c, 0xe2d9a360e2a6db02, 0xe2811780e2694431, 0xe2680da2e252de85, 0xe236fdb7e2264a20, 0xe2087ca6e1e675f5, 0xe1caef92e1a228ad, 0xe18452eae115f808, 0xe113adace106e440, 0xe1014930e100c794, 0xe0fe09eae0dee32d], fw [0xf22a84bbf1ec6390, 0xf1e4f1c5f1ccc4a7, 0xf18bc5c0f18507f3, 0xf1737c69f16ce91b, 0xf13f7b46f0e7b644, 0xf06a8a3cf04ebbce, 0xf03903c3f036f654, 0xf0262555efd52572, 0xefbcd5e3efb66502, 0xefaaeeabef76b898, 0xef5b6cd3ef56bb0d, 0xef4700f1ee140dca, 0xee017449edf28d18, 0xedba0a25ed8c965f, 0xed8b672ded637512, 0xed53843ded44028d, 0xed34715ded1cdcc7, 0xed124c7fecf4864d, 0xeccdd3eeecc66223, 0xecb80082ecabc87a, 0xec6d361eec667851, 0xec492c16ec254587, 0xebff6d0ceb97930c, 0xeb956b82eb4bfa9a, 0xeb4052fceb302c2c, 0xeac6bee4ea93c9c0, 0xea225931e9ab1317, 0xe97c7b68e96667d1, 0xe9592937e94b4ffc, 0xe9455b58e943704a, 0xe939bd3de90f6a2d, 0xe9011dade900acbe], fw [0xfad1b5c2faa8aea8, 0xfa4fd03dfa3260d5, 0xfa0b64b2f9dab51b, 0xf9a5df79f9857dec, 0xf9793720f91bd5af, 0xf8e2ca7cf8e06d81, 0xf8a04f37f884447d, 0xf87b0a5bf7e28d90, 0xf7a7a08ff7a721c0, 0xf7918116f7857e72, 0xf75f57c5f74c2991, 0xf6f41145f6da01f2, 0xf655ccedf62bd2d0, 0xf5cae545f5bef976, 0xf5b498f1f5aac6e3, 0xf593881ff577dafc, 0xf5329e20f52c3665, 0xf4f62f1bf4ed77bb, 0xf4d4f4a4f4c64d52, 0xf4bf4045f4be90ac, 0xf4b79db0f4b71ee1, 0xf4b489b8f4a858de, 0xf4859b7cf479fc75, 0xf45df2dcf457350f, 0xf445d23df432eb6d, 0xf42bb974f3f518eb, 0xf3e54060f3e0c766, 0xf3c6613af35ea69c, 0xf33cb758f325d0a2, 0xf320e8eaf2ffdfc2, 0xf2d899c7f29753c1, 0xf266eed0f246bdec], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffcd3d1c, 0xffcb9ab6ffbd21dc, 0xff9b2c23ff9543a0, 0xff3fea3aff3d0e0f, 0xff369409fe8cf98e, 0xfe8529c6fe6f868c, 0xfe56ded0fe56327a, 0xfe1d3850fdfce0b6, 0xfdeb2df2fdd56243, 0xfdbed8d1fdabde92, 0xfd8057acfd672066, 0xfd63ee4ffccd1efd, 0xfcbd1931fcb03ab5, 0xfca87c25fc8a77b9, 0xfc7a8e62fc78274f, 0xfc0055abfb35c67c, 0xfb10d51afb0f2ff1]]
def HTl7 : List ℕ := [fw [0xe0a5f640db577ac, 0xd0c00cc0c8eb088, 0xc8744ff0c7c04a5, 0xc47f6d80c46a4ef, 0xc11ef250bee0f20, 0xbd79fe30bd1a5c3, 0xba6603a0ba03e6a, 0xb91209e0b7468f4, 0xb2230bb0afa6e84, 0xad9edbc0ab68f98, 0xab0a3470a882f52, 0xa636ac30a62ebf4, 0xa4544d40a3e3154, 0x9957a24099223c8, 0x915b200090572c7, 0x8aaa6f80815e2c6, 0x7913da70790bed8, 0x773eb8806e7e924, 0x69a13fa068a0909, 0x5a242a705531df5, 0x50a388705028820, 0x4fa1df304be91bc, 0x4310eac0424dffe, 0x3e8e89103e6e325, 0x392d48f037f7f56, 0x33d1498029ade86, 0x272ae0502722f36, 0x266b8df02305b04, 0x22fec9c02151200, 0x1f06b86012b0131, 0x7373160039944d, 0x2ada4200239bfa], fw [0x1b8cad541b2fe2e9, 0x1add40f61a912c0e, 0x1a1c090c1a071893, 0x1a04c59a19d007ae, 0x19ccdff119946c7b, 0x198480d61983c056, 0x196d55ce195b4eba, 0x19183d0418f95aa2, 0x18b6e3e2189744c6, 0x189289501885e9ec, 0x1873a4a117c73637, 0x1788d59e16fd4fdb, 0x16ef265716eb41e3, 0x16c01a3616a149f1, 0x1696198616851c83, 0x165271eb15a459e2, 0x157350c8156df8b2, 0x154777a7151c9403, 0x14f5091b146534d6, 0x143b9e221430d800, 0x140752d31402abe3, 0x13e595cc1358eaea, 0x13316f961312ed79, 0x130975d612ca6344, 0x1278ec10124588eb, 0x11307ec710f24254, 0x10bd7c941086bdce, 0x1040c05d0fc00ca4, 0xfbd731c0fa6bef4, 0xfa192ff0f786b01, 0xf6ae39d0ec3c36d, 0xec141f30e1659ba], fw [0x2ba2d1102b9298a4, 0x2b6cb4ee2b3d4f12, 0x2995ad7e28d3afb3, 0x28665f54282df7c6, 0x2825a07827ea45e8, 0x27b4ffe227ab3356, 0x277f30d727745783, 0x26e79460269249fb, 0x25d7b4e225d31266, 0x25a8d8662553735c, 0x25527c4e2527cc8d, 0x241b07cd23e52e62, 0x23e4465d23c50bbc, 0x23790fee22fbfac6, 0x22f959f122d45ef6, 0x226f7097224413b2, 0x2225a9db220d4d8c, 0x21f5825821681511, 0x214c0b78214925b1, 0x210f708f20cedf32, 0x20a554b020880184, 0x208340b3204b653d, 0x2041470d2034e3ba, 0x1fa8af3b1f385595, 0x1f2e67fd1f23553c, 0x1f1110521f0840fc, 0x1eedce481eb2fc1d, 0x1e79de5c1e31eaf2, 0x1dc738a11db5d468, 0x1d7e5c4f1c6e1795, 0x1c5359e61bd2d990, 0x1bb95e461b9c015d], fw [0x3ca2a16a3bc782b0, 0x3b8ce6a23af76ba2, 0x3aee8f8d3a344e11, 0x3a17bf8e39befe97, 0x39308d1a392681cc, 0x38891d9138098ce7, 0x37d5243337b91a9a, 0x379ed4c7378c9d00, 0x3745927237337cb7, 0x3714e871371469a2, 0x36be343036b0b374, 0x3576dfa93550a624, 0x35478b4e3522171f, 0x34f370a734e6ed7e, 0x34a40a4934644204, 0x34423c863404abee, 0x33f1e06433a9e38c, 0x3379bc9d336094d2, 0x3312bb0432735d4b, 0x3240b2dd322702d0, 0x31d5280a31b405ce, 0x31a3ca0431565654, 0x31561853314ee7a7, 0x30b128463097fdde, 0x30756b50305175f0, 0x2fdd6d5e2fc85ddc, 0x2f8d6a9e2f6fed95, 0x2f35f97c2f23ace4, 0x2f2352962e7b1f24, 0x2dc137762d6b35f3, 0x2d6252ea2c9dc079, 0x2c69a5b02bb673f8], fw [0x4e9fcea94e44565c, 0x4e1d6ed14e076f02, 0x4dfd89264dd6c07d, 0x4d76e2004d397f32, 0x4c96e8f34c7a89e1, 0x4c6359114c09d11f, 0x4be154024bc6f794, 0x4bb1785f4b3541e6, 0x4b20c9274a6ab7c9, 0x4a68952f4a51806f, 0x4a43ecf34a369141, 0x4a00edc049dc2cd2, 0x4990b0d0495be5b1, 0x4918d29748af7d60, 0x484164e447f45968, 0x47542d5d47193151, 0x46fcc7f446be83b4, 0x46818285464577df, 0x457f840944a80996, 0x447c4771441a2021, 0x438dd17943861971, 0x4368885f43038fdb, 0x425d13eb424322fc, 0x41d64452419ff412, 0x40d5de4e40b42991, 0x40a637d04065f5f4, 0x401d7a2f3fc46b27, 0x3f9a26b63f7d59be, 0x3f77a9a63f2c61c4, 0x3f2a69be3e1972c8, 0x3dec17fb3dc606e6, 0x3d4c527e3cab2ca2], fw [0x5e2ccd675e252fd4, 0x5de867715d76b8ea, 0x5d4f31925d34d524, 0x5d0ef8c95cc6073e, 0x5ca8f3045c6dce37, 0x5c615c775c216b43, 0x5bfa01635b9a39be, 0x5b3d33a95b012244, 0x5adf5e935abb60f5, 0x5a1b41ef59dbc59a, 0x59a76ebf594befd4, 0x58de25aa58cbb4ce, 0x58c9d7cf58495871, 0x5830a1f057c6241d, 0x577c1a8057365f8c, 0x56e0b6e756b3ad45, 0x566108e2565a6c2e, 0x56117d6454f3f701, 0x54d71e2654d4517d, 0x5410462b53ea8028, 0x53c81bab53b7b452, 0x534df03352e30e85, 0x52d1fbc252bda826, 0x5278793d5269c7b3, 0x52174a5552081688, 0x5171817351427940, 0x50fb3adf50e58736, 0x50deff4850777c2e, 0x4fea135d4fe64c3d, 0x4fd642394fd5675f, 0x4f99ce554efb6623, 0x4ee17a234ea70006], fw [0x696e3f16694453e5, 0x69233f8a68e9f810, 0x68b0aa656881597e, 0x686ec0c6682ee518, 0x68265a04678f6f33, 0x6756e03e67464c55, 0x6715c9ff66fdb2d2, 0x66c93d3c66c84056, 0x6676a4ba665481aa, 0x6615da7c65f7f629, 0x65f302d3659c93aa, 0x6596852c652591e2, 0x64bfb89d64abe131, 0x646a9848644020be, 0x642b85b663f6133a, 0x63e7d5df63e1db36, 0x63cb686e63c5e750, 0x63a038cd63951b86, 0x6319183462d11034, 0x62cc9a4c62bfb5f3, 0x6290a9e9625364c6, 0x624ca6f9614924ed, 0x61422d0761322942, 0x610dbe8460ba948d, 0x60890229607a9750, 0x603fa06260348bef, 0x60215eae6020f296, 0x601fb1e6600aecc2, 0x5fc9b4ea5f995704, 0x5f777c2c5f41c4b5, 0x5f0cf6145efc38f4, 0x5ee7d50d5e382da2], fw [0x76422e7e753c9207, 0x74ebbcd47490a127, 0x747a27167474969b, 0x7449785973fff23b, 0x73ac9da9739067be, 0x737df2d17353d9b4, 0x73445fe072fdc384, 0x72fc2ea772aa4823, 0x7266a22d72653a80, 0x7263e78271f796b4, 0x71a2697f715d02d6, 0x70f7aa9c70c8e20b, 0x70bf1feb70ae3734, 0x70a16723709594ae, 0x708feffe70812dfb, 0x707232c46fc0ae06, 0x6f9c31076f930d64, 0x6e8b36e16e71d81c, 0x6e5603726e33ee3b, 0x6e122a8a6dcf3a07, 0x6dc87c3a6d5597cc, 0x6d1a80b86cd2fe64, 0x6c83d9dd6c5a24b8, 0x6c4d3c236c37579b, 0x6c2ed76c6bbc252c, 0x6b891f7f6b772702, 0x6b53a3226b45572c, 0x6b3f7b8a6b2022c2, 0x6b0a18066ace7840, 0x6abddfc16abcb08f, 0x6a747dc26a692b83, 0x6a60a2666a38fcf0], fw [0x843106078425c0a8, 0x84256b46841550b2, 0x83d47fbd835bcd41, 0x834eafd5834c416b, 0x82f27b0a82e901aa, 0x82e68fd3829489ba, 0x827fbd6f823c29f3, 0x8195a27881422d4d, 0x8133ae3b8127b781, 0x81240397808c2d56, 0x8088387880693200, 0x8026273e7ffd916d, 0x7fdff7297fa327a2, 0x7f9eafd37f84bddd, 0x7f80081a7ef4db63, 0x7ec3755c7eb7c0c2, 0x7eb5f01b7e9dc0ac, 0x7e70946d7dfd32f5, 0x7dc801267cd464d4, 0x7ccea9f07cb33496, 0x7c8dfcb87c7813f7, 0x7c6b132e7c5e2d50, 0x7c59050f7b5774cc, 0x7adb0dfc7a8ea470, 0x7a61787879ee6293, 0x79b2437979a970b1, 0x79a4e5ba798cb143, 0x7936fd3b78c8a5f1, 0x78b429e5783671e8, 0x77f2849477bea1fe, 0x773f9dae77367def, 0x76d47bd2767e4bb3], fw [0x90fd3dff90b0aa3d, 0x8ffdb9a08fe6008d, 0x8fd8af538fab1b2f, 0x8f82d86d8f7a953a, 0x8f630efa8f4c5358, 0x8f350f518f043082, 0x8ed417a98ebcc5be, 0x8ea35ac58e9c9a76, 0x8e93c8a28e8a40c3, 0x8e0dd9f38df24e25, 0x8da2b14e8d94956b, 0x8d6c123b8cfd4c27, 0x8cd2dc5c8cc0e53a, 0x8c69c9328c544c55, 0x8c2fdd4c8bcce01c, 0x8b8175018b307741, 0x8b2021098b1ae5fe, 0x8aec59b28aac535d, 0x8a8f9bb3898ec833, 0x89875cc889815716, 0x88bd4bc4887e5d1d, 0x8842596287e879e9, 0x87b6c5588793e460, 0x8787b937877d65fa, 0x875ab9958744b794, 0x873ef9f7870c7633, 0x86fffde086e8e78f, 0x86e51de986a6acd9, 0x862d89bb860f16a8, 0x860e8b4b86019167, 0x858f739e8570c010, 0x84c1b7448477a1cb], fw [0x9f706bc59f6697fc, 0x9f4ad8649f16b82e, 0x9e6f41e69e634338, 0x9e5c49fd9e59717e, 0x9e1f25a99e09c23b, 0x9db97b939dad52ba, 0x9d703f359d52e4d1, 0x9cea714f9c2b212b, 0x9c154c1d9bd33d46, 0x9b5cea359b4c80df, 0x9b0c13ac9aee0c4f, 0x9adb259e9ac69d37, 0x9aaea5d79a9e1219, 0x9a82cc9e9a4d1cef, 0x9a0ed4fe99eef092, 0x99d0057999b593e7, 0x99ad923699063b58, 0x98f620c4987a53c3, 0x986da2da98336fc3, 0x982d117d979bd7ed, 0x968187879639b8c7, 0x961bcda1961aa414, 0x9618829a9607f2d1, 0x95fdc5e295c7405d, 0x95633e4194fe11ea, 0x94c9aad19456cf8e, 0x945554f6942710d7, 0x93c0f8f293af3080, 0x935d40f8935bc421, 0x92b82da99282a3c0, 0x927575929224a895, 0x91d70f9091044e6d], fw [0xad143fd5ac57abe6, 0xac4d7f92ac1c8367, 0xac190942abdbe9d4, 0xabb15b68ab8a0cd1, 0xab389c0eaaf952ac, 0xaad1a6b7aab124a3, 0xaa87e7adaa83f05b, 0xaa11fd3ba9d8d65d, 0xa9ce70eaa9a5400d, 0xa9662c8ea8e9adf6, 0xa8bc2150a8b7a9fb, 0xa830dde1a7b4729e, 0xa790319fa7762f5e, 0xa73d02efa70578a7, 0xa6fdf3c5a6daaa48, 0xa669e99ca63853f8, 0xa635b0d5a60c6469, 0xa5ad7cbaa54ce9cb, 0xa5422f2fa506cbbf, 0xa4b97f65a49f2613, 0xa48bfc08a3db1ac1, 0xa3c546a8a3a37015, 0xa39d95d0a37ad99f, 0xa36938faa342abc0, 0xa2fcd06aa2714bc0, 0xa267db48a25760ad, 0xa2481869a22ec1c0, 0xa1261449a0d57d45, 0xa0cbbbc8a0707ea4, 0xa02aa34ea00e39f1, 0x9ffe31a49ff5dd8e, 0x9f8d236f9f8c9be6], fw [0xb99cb593b9687ccc, 0xb91764b0b8df30bf, 0xb81b256db7dda07c, 0xb7d7c72cb7a45050, 0xb787e9fcb71ae5f7, 0xb7007291b6fd4915, 0xb6ea9ac9b6b00cbf, 0xb666c363b6301b30, 0xb62f9c61b60d03a3, 0xb5d94f90b597335a, 0xb548f851b544b4be, 0xb50b7360b4ea6459, 0xb447680eb445bc24, 0xb445620eb43ef45e, 0xb43e3c50b42d03ac, 0xb42409c4b3cca692, 0xb35d6f45b35c41a6, 0xb3582a87b2fd6cb6, 0xb2572c64b17d3332, 0xb16c0f34b105a3cc, 0xb0fa7976b0ee7401, 0xb0cf388db08334e0, 0xb05d5b66b055b82a, 0xb02a68afb01459ee, 0xafece3beafd2c69b, 0xafcedc61af995014, 0xaf06093daf03b2e4, 0xaeeeb083aebf946e, 0xae8fb62cae472026, 0xae3edfa3adf43f37, 0xadd48a22adc0d5b7, 0xad6ef7f0ad338e80], fw [0xc569ccf1c4c33f8c, 0xc4a5c19fc4a19177, 0xc4793c6ac46ab8c2, 0xc44d559bc4456681, 0xc4275d98c418b028, 0xc4089594c3c509f4, 0xc3815b2fc35b7266, 0xc358b926c3508a9b, 0xc33f864dc31fafb5, 0xc2cfb589c2be2548, 0xc29449d0c264853f, 0xc1f11270c1db062e, 0xc1bbd07cc1a69e49, 0xc0f7c52ac0ec54a7, 0xc097bd4abfcf5c50, 0xbfca63edbfbe5f03, 0xbfb276c9bf9c0650, 0xbf78a6babf68b7bf, 0xbf429eecbef12f4f, 0xbedf9de6bea67a52, 0xbe459c7dbe2a76d8, 0xbdd142c7bdcfd973, 0xbd4802d3bd45f59d, 0xbd07102ebcfee1a5, 0xbcd282cebca6799e, 0xbc99faf0bc8fac08, 0xbc1f0233bbe648b9, 0xbbd86ef6bb0fbc36, 0xbae73e95babb32b8, 0xbaa3cbd3ba8e4ccc, 0xba7d8555ba580d8d, 0xb9d39e06b9bfc580], fw [0xd4b4f8d5d4b02c62, 0xd4ad63ddd47f2e81, 0xd45cba87d4563781, 0xd447b5efd415c59d, 0xd40e2a4bd3f250e5, 0xd3c06df8d3aa48d6, 0xd3266c8fd323b982, 0xd2ec0690d2e63d84, 0xd2c600b4d218290a, 0xd217ed77d1f89244, 0xd1eb8612d10db30d, 0xd0ac2b15d09fb0d7, 0xd067fe16d057e382, 0xd047efecd031ad9c, 0xcfcbf435cfae4e18, 0xcf9fa5c8cf8ed43b, 0xcef46c68cddcc03f, 0xcdc232c5cd2f46c6, 0xcd18bbe5cc852062, 0xcc54b1f1cc335c65, 0xcba6fd94cb81799c, 0xcb504cf8cb10eb42, 0xcb106c73cb0a9323, 0xcac9884aca9f983f, 0xca82e095ca19d593, 0xc9b966e4c97c36af, 0xc941379ac8f479ac, 0xc84d4561c83e3f57, 0xc7fdfe8dc72b9d30, 0xc71f7060c6973710, 0xc5f1c399c5ec0381, 0xc5d46c17c5b0089f], fw [0xe1f98bf7e1ce7b01, 0xe1a228ade139d1c5, 0xe1358203e114a34c, 0xe0efb9fee08a06a4, 0xe07e2440e0459908, 0xe02e16e4e01de830, 0xdf59dcdedf1448d9, 0xdef54dd6def0c931, 0xdedfa2ebdec2eb41, 0xdeb225cede673b65, 0xde528b17ddf1bdbb, 0xdd9bb6a7dd77b56b, 0xdd0346acdcf859d6, 0xdcbe2a88dca709c7, 0xdc1b4223dc0d75cf, 0xdbf0be25dba02e31, 0xdb77cd46db3c9e02, 0xdaff588edae15131, 0xd998ebb0d9603bf9, 0xd9578b58d94beab9, 0xd907380ed8f8081f, 0xd8a692eed88f12c9, 0xd87ed88ed85939a3, 0xd858bad4d848a040, 0xd826b4a5d7e49056, 0xd7823890d77f90f9, 0xd7783278d71c20ab, 0xd6eee62dd6d22e83, 0xd6710fe8d660e4cc, 0xd60bc77cd5d710f4, 0xd59f6eb5d5868db8, 0xd577472cd5767324], fw [0xece9a4cdecdf4316, 0xecaf845aecabc87a, 0xec6d361eec66bf51, 0xec4f2ec1ec2a2468, 0xec1b11daebb81c22, 0xeba92acceba2acfd, 0xeb4a0a2beb26dfa2, 0xeac568e8eac4eb99, 0xea7b2c8fea4fb0ba, 0xea4bd228ea480b73, 0xea3e0915ea277d76, 0xea225931e9949235, 0xe9937bb1e9678c22, 0xe948e4bee9333913, 0xe8d320f7e8d23aac, 0xe86ab5bfe83b7fc4, 0xe8271456e7e7c4cc, 0xe7e22754e7d16fe9, 0xe7d0650fe779a50c, 0xe75bedb9e7309f1f, 0xe6f8bd89e657f823, 0xe6568579e5e46ffb, 0xe5a0c19ce590ae6d, 0xe56f56a3e55cfa5a, 0xe52b5e3be51882d9, 0xe4cca31be4b29a07, 0xe48f1e2ae4760293, 0xe4337736e40bfee1, 0xe3c34992e3a4931a, 0xe385cb07e2f0154c, 0xe2e11a0fe2a302d7, 0xe25b156ae205bcfc], fw [0xfb4decf3fb38c835, 0xfac5400dfab3fd76, 0xfaaf44f6fa8e3ded, 0xfa817273fa757a74, 0xf9e6ab9df9e0cc48, 0xf95004e4f915cfc2, 0xf8b018eaf8669b19, 0xf833ba44f7c1ea21, 0xf7a721c0f7979532, 0xf752cbe3f7143987, 0xf70e9f2cf6ca7a7d, 0xf64533baf6236012, 0xf622e143f5d479ae, 0xf5d00821f5a154c6, 0xf577dafcf55d613d, 0xf4d603eff4d4f4a4, 0xf479fc75f46b8d24, 0xf45df2dcf4317542, 0xf3c3c388f399e78a, 0xf371d766f350b427, 0xf348b4bef3480b77, 0xf3009c77f2d899c7, 0xf1f00f8af1ec6390, 0xf18bc5c0f18784bb, 0xf1871321f18507f3, 0xf174bd3af0c7ba6e, 0xf0c27d6ff06a8a3c, 0xf04ebbcef01d6e14, 0xef7f5fc3ef2b6af5, 0xef215bddeea9e913, 0xeea8eabeee5cda84, 0xee322485ee227277], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffde9471, 0xffd0dcfbffc2a132, 0xffa00215ff97fac5, 0xff948bbeff8464bf, 0xff46ac34ff04f645, 0xfed2e2c8febb373b, 0xfe65f38afe38e15f, 0xfe2ade94fd9a43ac, 0xfd8500abfd6b51dc, 0xfd55e5d8fd53f1d2, 0xfd4f748cfd1aed39, 0xfd11cb5dfc947f1d, 0xfc5df428fc4ab64d, 0xfc491402fc32c929, 0xfc223200fbe90a1f, 0xfbdb1d26fb9d81b6]]
def HTl8 : List ℕ := [fw [0xf45df2dcf18bc5c0, 0xf0c7ba6eec6d361e, 0xec4f2ec1e9949235, 0xe779a50ce385cb07, 0xe139d1c5e01de830, 0xdc0d75cfdbf0be25, 0xd5868db8d5767324, 0xd4ad63ddcb0a9323, 0xc3c509f4c1f11270, 0xbca6799ebc1f0233, 0xb7d7c72cb60d03a3, 0xb548f851b50b7360, 0xb16c0f34b0fa7976, 0xac1c8367a02aa34e, 0x987a53c394c9aad1, 0x8b20210984c1b744, 0x83d47fbd7ec3755c, 0x71a2697f707232c4, 0x6f930d646dcf3a07, 0x68e9f810642b85b6, 0x625364c65de86771, 0x5d4f319254f3f701, 0x50e5873646be83b4, 0x3cab2ca237459272, 0x34e6ed7e34423c86, 0x2c9dc0792553735c, 0x210f708f1f23553c, 0x1e79de5c1db5d468, 0x11307ec71040c05d, 0xfa6bef4090572c7, 0x7913da70790bed8, 0x4be91bc02305b04], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffa00215fc32c929, 0xfbe90a1ff95004e4, 0xf8669b19f70e9f2c]]
def NB : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | 4 => 5
  | 5 => 14
  | 6 => 29
  | 7 => 19
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 2 => 0x160aefc8
  | 3 => 0x86b3074
  | 4 => fw [0xf4041e01, 0xba39039f713819b3, 0x33cf6405000b7649]
  | 5 => fw [0xfe1628d2e8373528, 0xd7dd726cca30cf2e, 0xb9eeb155a3d8cfcc, 0x903417fb7e047d1f, 0x64162d594ff1f83a, 0x3c07da3128db1b0c, 0x16925bf300271685]
  | 6 => fw [0xfb0f2ff1, 0xf246bdece900acbe, 0xe0dee32dd5cee0f5, 0xccb56e3dc3b342c5, 0xba9c64fbb31823a7, 0xa851e7f0a02aa34e, 0x992c425091ac4db0, 0x89d39708818bc152, 0x784681176c623254, 0x630736d45b37a312, 0x535ddbca4c9ddc3a, 0x43a80b6a3ac82c2a, 0x3214ed15270ee8f7, 0x1dbcc2f2134446b1, 0xadb1e31002fd5e4]
  | 7 => fw [0xfb9d81b6, 0xee227277e205bcfc, 0xd5767324c5b0089f, 0xb9bfc580ad338e80, 0x9f8c9be691044e6d, 0x8477a1cb767e4bb3, 0x6a38fcf05e382da2, 0x4ea700063cab2ca2, 0x2bb673f81b9c015d, 0xe1659ba00239bfa]
  | 8 => 0xf70e9f2c02305b04
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 2 => HTl2.getD b 0
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl2 : List ℕ := [fw [0x1c213000e213000, 0x43100000212000a2, 0x100072200001230]]
def PTl3 : List ℕ := [fw [0x1120, 0x3002034100202030, 0x243200053313001, 0x521400a221400012, 0x34000023000e9204, 0x49224008e22400, 0x9820400a23300003, 0x231002d234003c22, 0x3004420400922310, 0x32331002e204003, 0x2321005220400112, 0x31008e2200071220, 0x30224008d34100, 0x121000083230001, 0x212008d313001b34, 0x3001333200492040, 0xd23200f0204000, 0x5232002922100102, 0x30002d2040063214]]
def PTl4 : List ℕ := [fw [0x1205022522400, 0x1b203014521401c2, 0x214005f210006f22, 0x4021222300cf2320, 0x1652040021213020, 0xb231012b214001f3, 0x4000ee351000c312, 0x67312005bb4302, 0x3031402ec2050037, 0x210014e214001121, 0x301e4223019d2140, 0x1aa31400f721501f, 0x3630003624001d32, 0x3500253040333230, 0x61230017c20302, 0xb8203002122402b5, 0x205009f30400ac31, 0x401b622400ce2230, 0x2a520502a1205006, 0xb22401a421301ad2, 0x340142723005d204, 0x1a722400d933201, 0x232150062204019d, 0x2340001203016520, 0x3003e20201652050, 0x1682140123214004, 0x12240086204003d2, 0x2401ef35101cf213], fw [0x99225009322500, 0x8d23502fd2310087, 0x2050019350008321, 0x5001635000972050, 0x1f321007c215024, 0x1210007a23500752, 0x5016d2040027230, 0x1201005631400, 0x6b22500372150034, 0x2140055225005420, 0x5002e220004f2250, 0x4c2240040331004, 0xb224003e33400f92, 0x4000412250154225, 0x3c225003421500, 0x1930202882150285, 0x2150025321002922, 0x30020235001d2350, 0x1a223001821500d, 0x7214001624100023, 0x23000f221000e231, 0xc235000b22500, 0x62230005215029b, 0x2210003205028832, 0x4005d230018d2310, 0x17d23000a8205009, 0xd305023023500793, 0x4000ee3320142613], fw [0xa2215016023501, 0x5e214008b2240088, 0x234024aa01001630, 0x3000120400956320, 0xca313007721300a, 0xb223006822400b82, 0x4005d2340058223, 0x26210004d23100, 0x4a234016622500f9, 0x2310014234004722, 0x4001432400572150, 0x452340026214005, 0xb632003e213017c2, 0x31011c2050005220, 0x38232006aa4001, 0x6d22000ff341002e, 0x2230007210010020, 0x500b932300232340, 0xf9235002121400e, 0xa20500e3205017c2, 0x400ca34100d5225, 0x1aa310012934200, 0x2531400c822400c4, 0x213010e20200bf21, 0x300bb215011b3400, 0xb12150016223001, 0xf331000f315006aa, 0x1300a72250079321], fw [0x1721301ca34101, 0x5a22400253500157, 0x235024aa04015221, 0x40123213003d2140, 0xa3350014b21300b, 0x21500332140296a, 0x2006aa2301fa334, 0x1f9205013223200, 0xb0214003c22401f7, 0x2350086231015931, 0x401eb23500eb2210, 0x1f232004d241010, 0xd2430041223003c2, 0x30142213006b223, 0xfa221006ab4300, 0xd3224003224100bd, 0x210002e203003123, 0x20001221012f2310, 0x121323003e203002, 0x5303001222300d32, 0x320111224003e205, 0xd3225008e22400, 0x8e3140010232016b, 0x20400cc213001e21, 0x501f622000ad2040, 0x3301017c20500b, 0xa223018123500b72, 0x3400b423500ae224], fw [0x17d23400, 0x2121201782130099, 0x224024b205024a20, 0x4017222400112200, 0xc0241016f23400a, 0xb240014e21501a53, 0x13022f334007c214]]
def PTl5 : List ℕ := [fw [0x265243034db5105, 0xfd20602bbb0300fa, 0x21304b420203f423, 0x4035a2160241a150, 0xf0205003e226023, 0x9a0405e320600bf6, 0x2405d92060154320, 0x39241034035200, 0xdd20303b22130000, 0x210004d221001f23, 0x203cc22400343050, 0xbfa2402b7e0303c, 0xc22101a121600112, 0x2605bc20603f6630, 0x3e563003a223100, 0xc0203039f2150015, 0x313039c22300fda5, 0x1000321205553210, 0xf9a5100a4214012, 0xe20401b522003872, 0x2503a52040370213, 0x2b7f43010a20400, 0xee2050469a31007c, 0x313008c21402fe23, 0x102fd243005b6130, 0x36d223011e224060, 0x8223034d723023f7, 0x2002b7f0401bb220], fw [0x2b7102017c21201, 0x7a21300f9a300363, 0x20401ba30402b7e3, 0x100ab20206782060, 0x2b710400a834200a, 0x122106ca20402b75, 0x4047e220015ca53, 0x64134003dd23503, 0xdd32503652040417, 0x223015c203000e10, 0x25022101582040, 0x1bb21300af226047, 0x521200a322102b75, 0x303b6305008b231, 0x2bba14015020404, 0xe832400582430241, 0x21504a8630024161, 0x504f0331020f2130, 0x2a8204012b340007, 0x5312006521001962, 0x5029821205d7212, 0x44223103e562303, 0x18205043e2260430, 0x2250204215069133, 0x2027a23104f03510, 0x410243007d20600b, 0xfa23011820301162, 0x13041722401a7225], fw [0x427320001122402, 0xa2302b750200b0, 0x3420269213020622, 0x4003433005ac3320, 0x28d312015ca03027, 0xd30603ba316053e2, 0x24051a21400b7241, 0xfdb4100ee20402, 0x3d304005ba4300f9, 0xb4101df204015831, 0x202417140560a130, 0x4f2234041d331023, 0xfa52024110106fe2, 0x1006132130278204, 0x24161402a123202, 0xb7e4302dd2040534, 0x224000534203f920, 0x4044c204005bb030, 0x31523102bb214045, 0x1216005e34000ba3, 0x3102bb61402f6215, 0x4bf232005134204, 0xc723404c4242056d, 0x206010cb43010bb4, 0x3007d2050357b230, 0x5c240069920302b, 0x7101003c34200da2, 0x6010c00000df302], fw [0x13235003faa2400, 0xfe21605be2210070, 0x21602b7f0202ba20, 0x5004531400c1a250, 0x5a6232037a226000, 0x215005e226005a2, 0x260059216003b313, 0x55246005424600, 0x33204030432400b7, 0x230003a33400eb20, 0x6001a21600343210, 0x41e2210005331003, 0xd206001b334003c2, 0x60270205002c216, 0x1c9312002a22600, 0x282420024232000c, 0x31200ba343002022, 0x6001f214056d2240, 0x4172140100221049, 0xd2040018216055e2, 0x150013216000f206, 0x9236000822603, 0x57a5300032060232, 0x20300c6352037024, 0x2001f235001d2240, 0x3692120269214033, 0x920504f034106192, 0x41021421403a2206], fw [0x23fb42000d35000, 0xf2216063b2230086, 0x204063323500e520, 0x500c634003242040, 0xe02360563331001, 0xd220061523200cb2, 0x26007021501ac212, 0x3f9225001f21306, 0x24224026220500c1, 0xa230357a510469a2, 0x400c122500c02460, 0xbd2260615224016, 0x432100b723204582, 0x420138226033d220, 0xb1231005ba1201, 0xba0200943320056, 0xa5000ad216044724, 0x2044424200893430, 0x5a6224034321300a, 0x5226059e340056a2, 0x1500f9a3502b7e02, 0x6da320007431502, 0xde205006f3140185, 0x2160417213006e31, 0x3004522004142420, 0xaf2240067314007, 0xc226005734000772, 0x602bf224004f334], fw [0x17f31600a620100, 0x5bb4202b7f010056, 0xb30016f324001b32, 0x18a20600513130, 0x3d420502d0206017, 0xd226017b20301772, 0x1401732260172246, 0x171226048821400, 0x24324016920303b6, 0x3300162226015e23, 0x6015921302da2030, 0x2b93310025331013, 0x2341015122600f22, 0x15065f203024a240, 0x2ba230039320502, 0x62204013b236046d, 0x330013121403b636, 0x36f21400343060, 0x12b2260129226047, 0x22320104314011e2, 0x6057d331010c720, 0x5ba53010a23101, 0x821602b22210105, 0x206003823104e621, 0x3010023600ff2160, 0xb622100f9a3103c, 0x2330004c21000f92, 0x35059f3400185215], fw [0x3b0206007d20405, 0x9e330004621400d7, 0x2100213203004422, 0x403b020400412350, 0x1942320216206002, 0x3204004a20302782, 0x60029330020b236, 0x42220501aa33000, 0x6521401153500202, 0x236003423502b922, 0x6001823201f82210, 0xa820301f220600c, 0x6303002521400242, 0x1501ed2260115312, 0x1e822601e020301, 0xde22600182250017, 0x21401db214001423, 0x5008a32404382040, 0x199204042f204000, 0x7232000321301a73, 0x300000224001a215, 0x1f2201064d20400, 0x2822101ba23601b2, 0x2360507204019331, 0x6008b33100182130, 0x10cb2001a8216045, 0xd21401a623202782, 0x502ba2400055321], fw [0x51215005130503, 0xa520202cd23600cf, 0x234034f34002a831, 0x500cb23103f6b410, 0x138313000b320050, 0x220500bf22402ba2, 0x3604fe20402b8236, 0x28a335006e21402, 0x3b23500aa232032a, 0x2050278221038a24, 0x1003c30102a12060, 0x29f216029923200c, 0xf22100ac215020b2, 0x3500343040092214, 0xa226027523604, 0xab63504c22150080, 0x21300f920204c120, 0x40263206007d2340, 0x6e2130155341006, 0x1213025022601493, 0x50001822403b6304, 0x24a23600d832103, 0xd9204006b2350065, 0x235035d210006022, 0x4005c245023b2360, 0x5b2130009210000, 0x722103ecb0202342, 0x2600032320208324], fw [0x1122500df23201, 0x8f22101d32240152, 0x23504abb41027d33, 0x2d021202463520, 0xc721303d234003b, 0x9205032c226032a2, 0x360131225022e360, 0x34da41059020402, 0x9034300d73030462, 0x320020c221034d73, 0x1032222603632060, 0x3212260269216046, 0xd323013822401a23, 0x24019c3140122231, 0x121215027621500, 0xa0216011e21403a0, 0x22400b720400b722, 0x1010f22400f9a020, 0x19c2100108224010, 0x5213055520402fb2, 0x1600513030000213, 0x54a20502f920401, 0x7220300ac2140318, 0x20600f024500ee22, 0x5027523500382210, 0x36520603c324102e, 0x2060053324006e2, 0x1000d824100d4231], fw [0x115303015620404, 0x7f20400eb20403be, 0x236023f730015620, 0x601c421503722040, 0x15920506d3204019, 0x62300397203012e2, 0x35012e32500b7205, 0xba32101b321300, 0x3a34103a023102d8, 0x2210499340037832, 0x4039c21403d0b520, 0xd223032c221005, 0xc231024a20201a12, 0x34019c235019a221, 0x38524303f6a2501, 0x9521405eb2030019, 0x2020194215038323, 0x2000021402903200, 0x28240000f301038, 0x2321037c226018a2, 0x1306bc2060189224, 0x5da224015ca5001, 0x8324102c3231034f, 0x335034d323036d21, 0x402c836001772250, 0x361206001f236001, 0xd2260171234010a2, 0x601f231302db204], fw [0x1db220029c20600, 0x84216001a21400ae, 0x341009e242029c20, 0x4040631600fdb230, 0x42c2060404335023, 0x4234019721500fd7, 0x10008b24100f7b42, 0x22e235022322301, 0x8821604bd2130007, 0x2310261213020f21, 0x502b03210056a240, 0x821303e1334031, 0x35000ba32504b12, 0x403df31502ee204, 0x1422103fe24602, 0x4234000f20500f9, 0x7120065215020022, 0x300bfb0303f6a210, 0x3f622501f8235024, 0x163201f321401f12, 0x24008421501ef235, 0x19a210002033101, 0x9a22400b72060000, 0x216029db3201e823, 0x4032921001de2340, 0x1c7214020f206004, 0xa242001020301e02, 0x15006b22101d8212], fw [0x5435006d020103, 0x18204026b212010a, 0x203026122403d0a4, 0x204b523600d43210, 0xf9a34015cb54020, 0xc243024d21302b12, 0x35028821302f3225, 0x4a5216024161304, 0xa3216047a3250594, 0x21404a0216040123, 0x2007023200012200, 0x29c2350238214005, 0xc232010a205013d3, 0x16004a212004f212, 0x2a7224031e22505, 0x8e30202872350007, 0x321027d305030532, 0x401de204027d2350, 0x29c205024171500c, 0x1a2402bb63200652, 0x16026123202b7621, 0x25922303c720204, 0x642060060215026b, 0x214026922403eca5, 0x202b922104532260, 0x2612250025232000, 0xf224009821502502, 0x35035a2140238231], fw [0xea20400d731303, 0xd7202005ba130346, 0x23401ce205005c20, 0x5019521203402130, 0x44a34200c8330054, 0x820403b6314015ca, 0x2403cc22502b7e41, 0x32c23501c423203, 0x63205032a2450329, 0x2260325212050533, 0x400a030500543210, 0x16524200f9602031, 0xe215031d23501f93, 0x2102b7403031e224, 0x2b7500010c70103, 0x18231012a2320317, 0x2250021210001c20, 0x3038533502793400, 0x1622200234204027, 0x1340011c2020560a, 0x502b7e2102fd213, 0x2fb223000922101, 0x562050216331012a, 0x242050f20402de24, 0x3012222101ed2200, 0xfda5302de235009, 0x6210005333402b92, 0x2002b7f4104c7226], fw [0x1f9325007, 0x8206035a23201a12, 0x1403f92300560205]]
def PTl6 : List ℕ := [fw [0x131221011a23203, 0x86312016fb24043c, 0xa50016f730012923, 0x10018a03008b2500, 0x391240019ca6103e, 0xde05025222002452, 0x1403f524000d6221, 0x1fb30300c031300, 0x9f21203623130158, 0x34101ae613005920, 0x400a3f5200173300, 0x1b0000032a23011, 0x5202009f32401c42, 0x2101a06130238214, 0x120253006c22401, 0x1f24200180000083, 0x204006a21403a5b0, 0x301a0a0504073060, 0xe221202cb312008, 0x120700dc21303d72, 0x4011a2420379221, 0x21871400a310100, 0xa0a6202a320401f1, 0x21400d7232004062, 0x301ed221036d2270, 0xf7b30005620400b, 0xf2040150b5300542, 0x13005220303a2a06], fw [0x13020501d022103, 0xa9713027b2310044, 0x230009ea210141a2, 0x50220704019cb540, 0x67a230065a2300a, 0x4a63014d21401783, 0x3003da350014ea15, 0xa0a51009ea2402, 0x1c370005da5203ed, 0xf040137a63017430, 0x6047420700450000, 0x1c820403a9a1500d, 0x23260391230009d2, 0x2044832003a2a04, 0x9b204028963104, 0x772060032b5303a2, 0x20601ae612004000, 0x96205012ba640, 0x14123100a3e3200a, 0x3e420128a63012d2, 0x21016fa620256330, 0x16fb3000ab20701, 0x3d242000f343011f, 0x23202c4b05000c30, 0x303b4b60018a2300, 0x39d2060085a23003, 0x2000049a20402553, 0x60009eb610204321], fw [0x3a9215008500001, 0x4e630046c330009e, 0xa2300ca2050169a6, 0x40367b1400a3f500, 0x3fdf300049221025, 0x6350015833102f23, 0x1200a350501d1b14, 0x162a1401d173001, 0xb8a0303de2070067, 0xb1301c420502c920, 0x50065b4303012040, 0x10e3200289b32028, 0x5350008571301232, 0x43023121302a8a21, 0x24b20500f632500, 0x670000350a410065, 0xc5204002f24, 0x30216a030154a640, 0x1a0a210300206016, 0xd2040254620028ab, 0x60010d2040150a63, 0x27c350025637000, 0x25350013c205009e, 0x624037fa0500b720, 0x5005d00002d73130, 0xa34010450330021, 0x6a06047720401df3, 0x13001920303ed100], fw [0x1b8a050367a0500, 0x8520302ce3400197, 0x30401b233100a3b3, 0x200eea5301283120, 0xa0a01012c360002, 0x5330027820601aea, 0x500f2204009eb53, 0x15d20503edf1400, 0xec22100b632101e5, 0x3200421b40027421, 0x5001920500b8a230, 0xa40000065320018, 0x5a61047f304019d2, 0x4100a000000a3404, 0x136221005721003, 0x1a31203e833000a4, 0xa04006b313001520, 0x503ede2301626030, 0x43312001222003e, 0xde03019524103532, 0x40141a3102db350, 0x3b9207019224102, 0xbc20501862120104, 0x20500cfa24003924, 0x3018a24101d1b300, 0x16fa64005224301a, 0xc350014d21600a4a, 0x62027221300a3f42], fw [0x371330005935002, 0xa8a0402a52120272, 0x6130216b1502d221, 0x2006023000a12100, 0x3832070086221030, 0x12140035220005a2, 0x520050325010fa24, 0x3d3204004f23000, 0x85b5101dc36001ae, 0x614020221602f322, 0x1010820404942030, 0x39c20402e5231037, 0x135002e521201042, 0x7010b30600ad206, 0xcfa230218b1403, 0x6b340047b340006e, 0x24302dd221022f34, 0xb8b4301ac3700, 0x33b2120128a6101d, 0x935002e521503422, 0x301c420401aea61, 0x9e101003c31401, 0xc525102832250283, 0x3150272b6102a320, 0x301ec36000583200, 0x2563600209b5400f, 0x7a2101cd20400f92, 0x4019ca6400a3f20], fw [0x134a64026163002, 0x89b52035a3120261, 0xb150016231034133, 0x48120500843250, 0xd1204007635000c, 0x830201ae71300a3f, 0x3200812040179312, 0xaf22400a920300, 0xb534000783600024, 0x204007a3030258b1, 0x600c030301ac3400, 0x822102e2205012, 0x720502e220402383, 0x4000a8221020f350, 0x2e521400a340204, 0x40330037f3130162, 0xa0302bd232005031, 0x2037d32401e72050, 0x2abb6100be20401f, 0xe2410333204009ea, 0x6101ae714036c314, 0x2b922100a0b4200, 0x96243003030301f6, 0x36002172160150a6, 0x2028830304732500, 0x3f32100ee720003, 0xf33001c733103323, 0x5001f032100eea52], fw [0x3c3b30007e31300, 0x17312001a20401b1, 0x313027261402e331, 0x2047420500cfa510, 0x17fa02005a343012, 0x6360000f20401ed2, 0x4016a2040359213, 0x37d2060141a2103, 0x1b2130018a520272, 0xa610150a51004d35, 0x3592120218a640, 0xa3e5002f433002e, 0xd216003130300602, 0x270040a16008a350, 0xad2050146a6202, 0x11a640182615007a, 0x35003ede130310b0, 0x3006a2040261a210, 0x1a07150275b53009, 0x32020141a6102e22, 0x60342214011c260, 0x23c230017fa0301, 0x37b400209a640301, 0x212026bb52003261, 0x258a2100373520, 0x223350013c214013, 0x7a520032634005b2, 0x40216a040203321], fw [0x1e212046137001, 0xa2312011a2170043, 0x30201d731500ca24, 0x7320602193030, 0x254a64009f206010, 0xa231003b20300203, 0x2501ec37001c8207, 0x3f2616003620702, 0x3833000bf20201e9, 0x2050280215027f22, 0x18820402003040, 0x1163300099a21014, 0x1a6301e92040170a, 0x230292212001a317, 0x37f7130040b4002, 0xdc31202952050050, 0x326027421600af21, 0x304883050045a500, 0x283b150134a63006, 0x6305010620701b12, 0x4004574000c8303, 0x5d72000ff31201, 0x4e62000643050487, 0x2300150a61015ea6, 0x40246231005c3510, 0x216a0500b4324008, 0x8202036120400803, 0x32027f2050056352], fw [0x218203015400003, 0x7fa610275a630182, 0x62400a4623004531, 0x401a0a1400a06010, 0x9221014e00001e, 0xa30402742170141b, 0x43031e2040051207, 0x477207003261503, 0xd3203015ea630078, 0x370026ba6203b920, 0x4012925004432040, 0x3e3140146a04023, 0x204009a321003d3, 0x160146000002d232, 0x1f832101c620502, 0x1c30500b33130371, 0x340004c207003931, 0x30261a2501c02160, 0x3731500f632001e, 0x53210141b010189a, 0x2300d23240034316, 0x354b50026060301, 0x85a2301902050182, 0xa24018b20401c620, 0x4027023201ba2160, 0x18a610258a26004, 0xa140343370014ea, 0x230065a030040216], fw [0x5b207017000000, 0x326160045a020128, 0xb410487240045463, 0x3fdf5000292120, 0x812270182a23032, 0x134001c9330020e2, 0x21001b603015eb53, 0x14434301ce20304, 0x5e204004d3210452, 0xb6001e4206007322, 0x1036420300b86310, 0xca343005a340009, 0x9b61005931500a3f, 0x1201a0a06006f321, 0x24e20503f8a6000, 0x63205005531300f9, 0x23003bc33003d920, 0x6002630202e52050, 0x15aa030069216013, 0xa30401c42060283a, 0x2501506100081206, 0x2920301e221601, 0xa0621018332000f4, 0x314014eb4301d520, 0x7029322100c23210, 0x1b220401b0214004, 0x8260003731302802, 0x1600a3a150114304], fw [0xa35002ec20700, 0x4a303028f21600a3, 0xa130182b5301fa20, 0x502aa20500a32150, 0x3ad22400aa360016, 0x4343038160303fdf, 0x400057216013a360, 0x46636003be30201, 0x8900001e87200051, 0x20500ce623009a22, 0x70381a5001ee2040, 0x2a8b06014d21001e, 0x8a13029934002393, 0x120083335021c304, 0x18021001fd22401, 0x62206003271601a0, 0xa13028372002dd20, 0x603c620400102430, 0xe622700b8a03015, 0xc3210216a02007e3, 0x16003430601e5205, 0x6a20701d234002, 0x39350008d20600b4, 0x3250218a6202b722, 0x1005c33200327150, 0x7520301c8206039, 0xc212005633100273, 0x3001d3320194204], fw [0x99a50028371500, 0xc320701e8a1200c3, 0x22500406030141b4, 0x10218a1302742140, 0x41322100b7343030, 0xa350007d23203d92, 0x4024e24000b3316, 0x3d9221046630401, 0x5aa0202dfa6301ae, 0xb430285204002320, 0x400af31501287120, 0xac3210431206020, 0x9a5103e430402c03, 0x3002d1a6100a7316, 0xc032101a0b5304, 0x762030375221001b, 0xb40008b30302e520, 0x4013c20700352430, 0xa5312027c204007, 0x834003df35000a23, 0x150085a030211b60, 0x54303002b21202, 0x5b36003fd50003c6, 0x20503eb206015d20, 0x7016622000327020, 0x1302070022221017, 0x3227001860302d72, 0x32009231301e8a60], fw [0xe83130258a1400, 0x2030302f5226012b, 0x603002a331008431, 0x2000d32101cd2120, 0x13c206030d205044, 0xd303019224000d12, 0x12006c21202e0626, 0x45a30024d20404, 0x4a63001fc2060252, 0x20501e3305005037, 0x2013020602482030, 0x2e422702b5b6001e, 0x8b420310a25025b3, 0x2101fc20500ad207, 0x1c220700dc20700, 0x7320700da2070158, 0x21003ed500027820, 0x503edf0300843430, 0x10e352000d33001e, 0x4204008120501523, 0x2501772140275a61, 0x47420401bb32001, 0x50b2102d1630006c, 0x20302ae6400220a6, 0xbc31301273210, 0x2d3720003c361044, 0x420402ec20402802, 0x1402e22120283625], fw [0x15634301a330304, 0x3e207027b3040112, 0x22500a3e15048620, 0x4028521404262310, 0x2fb350047323000c, 0xf710020030501133, 0x40020220005a302, 0x4f34303e634001, 0x20226011f2150058, 0x321014a32103c620, 0x7015730403612410, 0x1416310134b03016, 0x9a0303edf05036a2, 0x400fc3150045b32, 0x3c1203002020500, 0x3c32402782070037, 0x3200104227004632, 0x1011a21504632030, 0x26ba510431204015, 0xd2060134634018f2, 0x4002e3120128b02, 0x1b4204009420301, 0x6f33004772050129, 0x20302bf360017532, 0x5037136001323130, 0x406160022203035, 0x220402a2a0100186, 0x20032c21600f8207], fw [0xd52060272a1300, 0xe2202010d2050074, 0x303001a215024230, 0x502c733201723050, 0x3ede0400d4370043, 0xe20500b43620065a, 0x6001e72070150b61, 0x10e343001a20502, 0x5920401c73010134, 0xa6102bf32101d420, 0x403332210261a130, 0xf2130018b62015, 0xe634030223200327, 0x1400d23130298204, 0x1f13060258a1301, 0x5a6230120225011f, 0x21402ae602004730, 0x30455205031cb610, 0x28ea5203d326001a, 0xc360005033500032, 0x14043d2160347305, 0x215047f30602, 0x54a12028aa63014e, 0xa1603d920500a340, 0x35c24001152430, 0x3642050115207011, 0xa21402dd20403fde, 0x20022d603036d241], fw [0x7d2140272b4300, 0x65631020f321014e, 0xa14004022303f2b0, 0x3014e21602d02140, 0x2cf2040348306005, 0x721400c835000212, 0x40182a16003b215, 0x99b20029220602, 0x8aa6201622030209, 0xb300036214013231, 0x5003421200742050, 0x1826340032224026, 0x1b430287a2100602, 0x2101d93400240321, 0x18a50001730200, 0x2a214031220502c4, 0xa0303d021203b2b4, 0x43e20600833240, 0x64370047f305025, 0x8b53024c20602072, 0x4034330501d1330, 0xbe351018f20501, 0x163020123340001d, 0x301001d314019320, 0x302b42140254b320, 0x1b932102aea1201d, 0x520403d9207031ca, 0x2102ada5202ca204], fw [0x173224009322700, 0x5723204613400286, 0x226018f206014c22, 0x100b4334012c3400, 0x1e72060203360005, 0x1221033320500856, 0x301662430093225, 0x28ab42005723503, 0x4420401563450275, 0x6120287b31004571, 0x4001a21400502160, 0x15d20402d9304046, 0x1360004f23500153, 0x30128a52001f212, 0x322205006a20601, 0x8332502d363100fa, 0x22302dea1402a2a6, 0x6022501a0a020, 0x1452040090310043, 0x12050173225004c2, 0x120463a0301a0634, 0x260a60001221000, 0x7d21600f5231025e, 0x20701e921202e520, 0x60275a02000d2100, 0x175320010fa60016, 0xfa51005b20602a2a, 0x301fa220032c214], fw [0x275b41008432600, 0xd32001912320223, 0x34001b42210313b0, 0x1008421600932260, 0x313a240120202031, 0xa14018822700812, 0x3502d3a1400a1214, 0xc531402d1a2303, 0xfde30009e6140331, 0xb210182a1500a362, 0x11a21001fa2270, 0x18221602ac220006, 0x5720021436000676, 0x3001c620601b2324, 0x180227037137000, 0x732350309224005c, 0x2040442350005310, 0x1043120703433040, 0x22b2300143100035, 0xb21402f534002663, 0x21010d2320036213, 0x21b321003421400, 0x1a2100185b40036a, 0x212020f34000b8a6, 0x2c301000d2360, 0x204007d215000, 0xd326002633001042, 0x40032613030c312], fw [0x1c4207016974102, 0x96332007b2210111, 0x35000a123201d520, 0x6040c20402d3b540, 0x1b335002cfa0402d, 0x1b43004622600683, 0x102cb304015d212, 0x33c203003b20203, 0x3b20400a1235033a, 0x20401af2160331a5, 0x3009e224016f7400, 0x21c30602cfa20009, 0xa234036232404883, 0x3003d226032f225, 0x58210025634003, 0x6c30401a62160093, 0x21600da324025124, 0x102ac22704613500, 0x16d22100ad204016, 0x2a6201a1227021d2, 0x501c22040075260, 0x195204044ea0303, 0x2320300dc225002c, 0x221002a2360150a3, 0x1021874000882160, 0x2a326018d20402b, 0xc20402ac22500b02, 0x300132500000302], fw [0x2b202011331403, 0x78a5200a4b120404, 0x602037e20400ab20, 0x50169a0204552040, 0x331a51014736200a, 0x3e20006436001ed2, 0x3702d020401ec217, 0x116312000020301, 0x7534300c3213035f, 0x3400113210007222, 0x601ea22703422040, 0x10622401e3237003, 0xa34000bd221047f3, 0x702cb330031ca51, 0x2c6204022f35000, 0xe622602703500071, 0x2300284204035d20, 0x3023a22600133200, 0x150a41000121200b, 0x221018221500e62, 0x2401d62040471205, 0x313a23010320501, 0x3c22101802260310, 0xa130340621003733, 0xa3f4001fc2040, 0x52040045b6001c, 0x5237004f246004f3, 0x2600f43240340a14], fw [0x24b20401c023202, 0xa520200a3e400128, 0xa400018610023f21, 0x201bd35000b02070, 0x3be325027a22601b, 0xa23200c73040275a, 0x5000763210393225, 0x14c206020c22702, 0x472040128b120052, 0x220009b225007fa1, 0x2001333001062120, 0x2f220006c202012, 0x3226001a30701d17, 0x4000dc2150078330, 0x31cb31002631202, 0xda340022074100a3, 0x403001bb25002633, 0x200d23250340a130, 0x3e8340026bb30016, 0x2a05031432500a23, 0x30020221401d4207, 0xc6304015237200, 0x18b5400e62250312, 0x2040384224018f20, 0x7015533003363040, 0xa730602db34001d, 0x420503852040313b, 0x53010532101fc227], fw [0x71350038320501, 0x52335022a32501c6, 0x207010b215015eb6, 0x12221009e6130, 0x327130224313023, 0xa24303bf203000d2, 0x41023822701d8321, 0x3b2a1301d733201, 0xea321015474001d5, 0x2050104231016120, 0x4016fa3102982250, 0x29620401e223203a, 0x330301833720040a, 0x1302853210218314, 0x272a260449b6001, 0x34a05024c2050025, 0x3400137a600045b1, 0x402ada20037fa010, 0x42100429b03014, 0xe616015f20601382, 0x2102272060031302, 0xf6321005120300, 0xe220401bb34300f1, 0x3040340b5300f821, 0x302c4b41017fa050, 0x33aa04039e213040, 0xd33000b630400b02, 0x400bf21202e2207], fw [0x6a22103edf0203, 0xef2230085b2403ee, 0x22402aba26003c33, 0x20286225016a2050, 0x3183300034242031, 0x2207018261602a86, 0x34001ba6500f1303, 0x63213012021300, 0x2c241025c2370065, 0xa62025b237025464, 0x18a6402143500, 0x1a0a0400d721701b, 0x236200d521600d32, 0x1301e420301d2360, 0x1022003fde4001, 0x3c20403fde500383, 0x206011723200a3f4, 0x301d1a5201a23020, 0x3d12240067b2403d, 0x22400602200162b, 0x32031ca500215304, 0x33234003cc20401, 0x5130301e53430101, 0x204030b250015731, 0x4013020403733010, 0xc52120289a06024, 0xc204024b207005db, 0x530150a500203350], fw [0x105246013120202, 0x8532501053260063, 0x242043c603041e22, 0x400d434000aa3030, 0x9b2210293237014, 0xd234010d20700572, 0x15010420603bc340, 0x1ab21003fdf4202, 0xcfa2600543020198, 0x3130207212015f20, 0x20045a6401973140, 0x19a2230051204019, 0x3204027c3150289a, 0x403ede020289206, 0x4b30200d436001, 0x4223503042050050, 0x3430018a14027031, 0x5015010100a0b530, 0x1c8205015f212005, 0x73120018623002c2, 0x200002130268313, 0x4c24202c463101, 0xb214007e326030a, 0x340027a243027b22, 0x701857100272a240, 0x27222602b563100a, 0x231203c62060040a, 0x150134b2101cc362], fw [0x3fd403032133000, 0x5da12008030101ec, 0x3300375226003420, 0x2005120600b02050, 0xd4350007835000a, 0x131201fc2070189a, 0x60017e2260034204, 0x3221002be22702, 0xea22100a3e5201ec, 0x3200445224015d21, 0x300b332604303500, 0x132232017061301e, 0xc35003343030067a, 0x6403b920600b8a01, 0x2aba240170a6000, 0xa0a5003fd50502ab, 0x22600c831202aa23, 0x7043721401e87300, 0x5da6301a0a03018, 0xc22602b230303bfa, 0x300ca3210341340, 0x381a0301aa32100, 0x6d212022da60018c, 0x225010d20603aca5, 0x381b2100321010, 0x47120303fdf20009, 0xeb0101ab313014d2, 0x3202443020450324], fw [0x3e3320008122103, 0xfde5201ba21000a3, 0xe3002ec205029033, 0xf7b2400a31040, 0x31312000020501b, 0xa21403fdf5400a35, 0x401a021403d8360, 0xb4313000920400, 0x5b20503da3400030, 0x34002e722300a0a6, 0x301ac33000c73500, 0x1d315009ea0101d, 0x322602e52070099a, 0x63012c3300032712, 0x1113300463a2300, 0x3a321049920400ca, 0x3260103204048d36, 0x27c312018d2120, 0x136243043e204015, 0x623200a3503002b2, 0x130082203029f203, 0x18621300a121500, 0xcfb03003b221044e, 0xa6001ea31400a3a1, 0x400a020102cf2260, 0x16f724034330600a, 0x3e1401ba215042e3, 0x300085a640057217], fw [0xab206007b20203, 0x1f20703e43050000, 0x2010106202022333, 0x20218a0302b23210, 0x3fd100019221000d, 0xe210016b21303812, 0x301c42320083221, 0x1e7204000a22400, 0x9214010c2030167, 0x243009e71500a121, 0x600a3105024b2060, 0x11b304022622401c, 0x524101c422501762, 0x303546340168206, 0x46360303b920502, 0x8421201fa22103a6, 0x2260305237019731, 0x20029202000a2200, 0x1bb32503fde2102a, 0x8a030150b5100a31, 0x39734001d3225, 0x19ca1201c322602, 0x78204047420601c0, 0x2100318340002c20, 0x403fd102009e6150, 0x1a022100a310200b, 0x206006a20502f32, 0x3701c02150211b32], fw [0x1a4213008432702, 0x272120032a2400e2, 0x20501c42240354a5, 0x2020136002206210, 0x35203012bb24021, 0xd213006430401523, 0x2000f825300f6241, 0x29224002820302, 0xec206036e33000a3, 0xf13019024300f633, 0xa475100fc2030, 0x33820701f1215041, 0x6220036420402522, 0x2501062030021301, 0x1ed224001ba2301, 0xd42060288360001e, 0x20300a3501016fb6, 0x103d0205009e7130, 0x32f2070154a12004, 0x23600043304009c2, 0x10000920101e5325, 0x17220300e921200, 0xa3e1300cfa610018, 0xa53034f32001e921, 0x500a3e4301fa2250, 0x32822401ee22501a, 0x213019d21000182, 0x3030f7200016204], fw [0xab204, 0x387204004f20501, 0xd9321007d2170066, 0x3120312206003262, 0x403ba2030146b640, 0x732050362207010, 0x923201ec34001042, 0x2102aa2400085a61, 0x315203047c20601, 0x20227009e714011f, 0x2170032612004571, 0x200f7a640040a230, 0x61360039125000a, 0x350200732040137b, 0x530383204011a216]]
def PTl7 : List ℕ := [fw [0x12615000aa5200, 0x9a730018b040016, 0xb71000be400008a6, 0x40030a500007a230, 0x15b050004b43002, 0x36070003a7000246, 0x6000ea32000ea52, 0x6a63002f60400, 0x2a030018704000e, 0xb500005a130002b4, 0x10002b010037a700, 0x12a710031a60003, 0x4100000d70400040, 0x77030036500, 0x1b400001b3000, 0x1ab030029b400020, 0x203001d6070027b7, 0x22313000ea420, 0xb13000eb72000, 0x1000000b505002f6, 0x300126040004a63, 0x14b750030b5000, 0x56140030a700003, 0xa610002a61003ff3, 0x331000, 0x25b500012704002, 0x26050011a6000047, 0x30011a710012b60], fw [0x6221000da2400, 0x1da0700377040041, 0x7030037603000aa5, 0x1001d10000206030, 0x3ce300011703001, 0x31000024f060009a, 0x72000b5060033b50, 0xbe300008a6300, 0x2cb300002b520014, 0xa25003ff60002410, 0x1000e72100102040, 0x326060036740000, 0x56050021b700003a, 0x50003aa60001d715, 0x11a70003060300, 0x1e2210007b030002, 0xb700013a75001ea6, 0x386040038a070, 0x7b13000ca24003, 0xf50000197100006b, 0x43000bf530018b75, 0x5b53002f60500, 0x70000017b64000b, 0x5010002100000600, 0x5100001e1000, 0x5000000ba51003, 0xab30001b60600056, 0x4002eb500024a02], fw [0x35b60003cf3000, 0xbf510011a63002e, 0x603000b1030011b5, 0x13350000cb530, 0xbe630007a50001, 0x8a25000da23001b6, 0x3000a103000bf65, 0x10a240017a7400, 0x3b60000c0000010, 0x7060037604002110, 0xd7060004a600, 0x3b603000fa63001, 0x83210024213000ea, 0x610038a050021330, 0x7b61003820700, 0x273120016a210009, 0xb420024e02000b00, 0x15a750026b300, 0x8b530000a50000, 0xb404001db76000ca, 0x230044b500016100, 0x12b70000a00000, 0x1cb5300141000031, 0xb4000076030005b2, 0x1bb750008a700, 0x8000003cb30001, 0xab760036f30000eb, 0x520024f05000db06], fw [0x1ea70003260300, 0x1c1060037b600011, 0xb10000bf400010b1, 0x30021b6400432030, 0x1a6140004631001, 0x87600016621000fb, 0x420037a500011a62, 0x10000000022100, 0x36130002613001c, 0x10100106060021b3, 0x12a6400326050, 0x1da26001c104000, 0x6020029b20001ab, 0x7000016020019106, 0x1ca63001b60500, 0x25b400020b26001b, 0xa25001fb640027a7, 0x10a2300206070, 0x6340031b70001, 0x8a500033b70001aa, 0x260045b400027a50, 0x38205000822100, 0x3603000fa620008, 0xa21000db53001910, 0x1000ea62001a6030, 0x86050013b40001, 0x9105001eb64000d0, 0x19a64000be32], fw [0x21a74000ea7000, 0x23606003ff400009, 0x6230018603000810, 0x863400022210, 0x16a740043603001, 0xa3050015a030013a, 0x2300257030002b50, 0x11b70000eb6000, 0x28f500031a400010, 0x203001ea03002770, 0x3000ba210012b530, 0x3aa700000604003, 0x4b400020a760033b, 0x30001fa740023b75, 0x23a07000fa5000, 0x43605000d1000004, 0x6040023a05000ea3, 0x29b500043a030, 0x13a710022b65004, 0x36040040605001ea, 0x74003aa400012a63, 0x7350000763400, 0x47040030b60001b, 0x60700066310039a5, 0x11b4200136100, 0x4b710005634002, 0x4f030030b700014b, 0x500000704000f100], fw [0x14321001ba7400, 0x970500106030005, 0xb100017a62000ea3, 0x10031a300010a040, 0x3ab20001aa74000, 0xbe540023a250027a, 0x600027a02003c740, 0x366200024e6200, 0x36f400026b400026, 0xb70002eb60000732, 0x10031b600016a730, 0x22a750015a02001, 0x4b430031213000bb, 0x610004b600042b50, 0x45b70001d20600, 0xdb700009603000b, 0xe53000d321000d72, 0x1003165000166050, 0x13b43002f100002, 0xf22100166040018a, 0x740011604003f602, 0x307020024a0300, 0x38a03003cf60003b, 0x6050013000001cb0, 0x100391000018b210, 0x253210003b50001, 0x4a73002b70200386, 0x70023206000a612], fw [0x116030034b5000, 0x126030019000001a, 0xa73001da03003fe0, 0x2000c3210018b500, 0x14b40000d705003, 0x6f5000321000018b, 0x13000bf52003fe40, 0x24102003671400, 0x2f62100401000022, 0x6210002603002fa0, 0x30017b32000b1000, 0x24105000b403004, 0x4b7000096040002a, 0x5000245050028b60, 0x31212000b40000, 0x2060400042210025, 0x7210004a21003070, 0x3003ab4000236040, 0x4601001a704002, 0xe7040027b50001d6, 0x40022a050016b53, 0x1d703000775000, 0x21b60001da740015, 0xb420022624004535, 0x2450400026210, 0x26b620038203002, 0xd7400018a730024a, 0x50006a210024e05], fw [0xbe43002260400, 0x27a740024f040026, 0xa72001db53003470, 0x3000be2000086210, 0x56030033b40002, 0xa24001cb210007b, 0x600022a600038603, 0x1fa63001bb1300, 0x24f1200245000009, 0x7060024e040044b6, 0x312500010b700, 0x19104001ab53002, 0x7b600024e54001da, 0x4001c0000027604, 0x25a25000970400, 0x6a70003ce60001b, 0xa0500457500036e2, 0x9606001ab040, 0x13b410008b60001, 0xb704001da730014a, 0x40000ba500028f04, 0xb5030019b3100, 0x13b500018614001c, 0xa510024106004310, 0x2fb7000317300, 0x167070024e53002, 0x8f60001ba73000eb, 0x710012100001da05], fw [0x7b50002cb5000, 0x33b620024f620000, 0x6010022a640025a6, 0x10024501002b1060, 0x3c100001ea40000, 0xd6160035100003cf, 0x2001eb230010704, 0x14a60002a10600, 0x183030035703001b, 0xb61000be51002810, 0x100241000034b700, 0x20a230028e53000, 0xa60000ea6000317, 0x200017b300013321, 0x1fa62000570500, 0xeb700028e50000b, 0xe600025b21003770, 0x3003fa500023a030, 0x5321001d605000, 0xd603002a10100281, 0x2000ba410000a21, 0x3ce02000bf5000, 0x13a410024502001e, 0xa630028105000420, 0x300285050013b600, 0x1c103000e100002, 0x8e03003ce500023a, 0x40036e500018a60], fw [0x3c5000004a0300, 0x10a030002a600024, 0x5030022a63001170, 0x40006b60000c1000, 0xb70000bb20004, 0xa070026b500024a, 0x130000a700039a60, 0x21b50002850200, 0xea510021b230006, 0x2030030604000bf6, 0x30003a60000b4050, 0x28e020004603000, 0x6621003a750001ca, 0x500040204001a303, 0x17a300014b2100, 0x2b6010024e420024, 0xe520007a51000770, 0x4004020700406070, 0x23100000d604003, 0x133000106040020b, 0x5300137500003703, 0x457030028f6200, 0x25b600013b710004, 0xb700041b600039a7, 0x1fb02000c7040, 0x1e6210020a04002, 0x1a63001a7060028e, 0x540015706000be61], fw [0x28e52002440500, 0x16607000bf620011, 0x602001a703003cf4, 0x310000306020, 0xa1020023205003, 0xfe30003ff02000be, 0x640028100003aa50, 0x21b52003132000, 0x272020023b430024, 0xa120024f520002a4, 0x1d2070025a730, 0x2703000cb70000, 0x46050011b6000183, 0x40020a03001d606, 0x2e1000033a7200, 0x28f120009703000b, 0x1050024506002850, 0x60022b13000a1050, 0x2eb030045100004, 0x36060024f230007b, 0x70002c1000031a20, 0x38a04000322100, 0x1fb5000187030029, 0xa20003a350001332, 0x5000be62002f2030, 0x23a73003fe50001, 0x4b60000521400244, 0xb4010040a04], fw [0x285010006a0300, 0x27a620001a700022, 0x1000026a630037b5, 0xc721002da620, 0x28f230038615001, 0x3a610024f13003b6, 0x400276030003b70, 0x16603000da7100, 0x5b21001d7070036, 0x1000041705000362, 0x1002ba50001ea210, 0xb5000041b70003, 0x8a710025a71002cb, 0x70002ba510005226, 0xe321000530600, 0x24f61003ba700036, 0xe300021a40002850, 0x3002aa520039a300, 0x29a630028500000, 0x6a500028a630045b, 0x500038204003ff50, 0x24b42000660400, 0xeb300038a060018, 0xa610020703000bf6, 0x4000660300347400, 0x2b600015305002, 0x32070027a63000b1, 0x10028e420013a51], fw [0x30a62000eb2100, 0x27702002ab310029, 0xb420028b42002b00, 0x4b65002da610, 0x20605002ca63000, 0x6100000570700076, 0x400343400003b62, 0x2b64002a00000, 0xeb400040a050029, 0x18721000920, 0x5001eb7100284050, 0x11702000bf54001, 0x4a500027b120037b, 0x700031a500026b43, 0x1b640025b7000, 0xb402003b203002f, 0xa230032604000a50, 0x10100000f6030, 0x2aa510000b62002, 0xea6400382060006b, 0x700029a620040205, 0x28a620000b5000, 0x28f5200386060031, 0xb20000be500002a7, 0x10014a6100276020, 0xbf210024e12000, 0xbf600004a70003ba, 0x30033b600029b70], fw [0x18360002eb1300, 0x18b600007b210033, 0xa40002d104000bf4, 0x200343210005b060, 0x33a630032a73000, 0x1b600034b210039a, 0x4000381000028e60, 0x31a130028e6200, 0x24e0300386050012, 0x6050045b60001fa5, 0x29a50001a3210, 0x37b02001a721002, 0x9b60000db210007b, 0x250028f030026100, 0x41615002b10300, 0x2db310028f630040, 0xa06002cb430006b6, 0x2002fa210005b160, 0x2f703002a104002, 0x2205002cb60003cf, 0x500032b61001e203, 0x2ea63002d00000, 0x1ea50000c7030017, 0xa500028400002173, 0x3ba600030a600, 0x30704000be21002, 0x8f160012a70003ab, 0x700029a400040206], fw [0x183130007a7500, 0x1510000201000004, 0x62100441000024f0, 0x2002fa70000c7050, 0xcb210006a72002, 0x22210005a2600402, 0x300057030022a21, 0x3ce400042a6000, 0x36f140037302000b, 0xf2000376020024a0, 0x6000d7150033a610, 0x32a710023204001, 0xe6030013101000bb, 0x5300206060031a12, 0x14721000210100, 0xab530034b600009, 0xb750004a750008b6, 0x10035b5000136300, 0x1000036e40000, 0x3a720002a7400011, 0x1a1000035a63, 0x34a63002510000, 0x2cb4000006210025, 0xa50000aa01001ab0, 0x50001a74000bf610, 0x8a600014b70000, 0x2b610000b600030a, 0x61002e3030000a72], fw [0x9a050011a5000, 0x3f20200171000008, 0xa710023605000b50, 0x2000d306000be310, 0x411000044b40001, 0x321000364050024a, 0x400056170021b40, 0x2a210002a5100, 0x242060038a23001a, 0x70500127030028f0, 0x20031a7000166060, 0xea50000c604002, 0x2a700037a620001a, 0x300001a50000ea72, 0x1b100000db2600, 0x36a120036f520035, 0xb40003aa200036f6, 0x29a60002e7030, 0xca600040a03001, 0xea5100181000003a, 0x210002a410002b71, 0x36506000c60300, 0x3ab500031b420034, 0x72100137250035a6, 0x10034a61001da060, 0x237030013b31003, 0x2a0500232030001a, 0x4000277040001b70], fw [0xcb600008b7000, 0x10a7000443300015, 0x202003ab420001b5, 0xb106003fe600, 0x43a70003c405000, 0xbe410011b6100077, 0x210013b700036e43, 0x13b21003b10000, 0x27130029a30000a, 0x1060000603001d20, 0x5000910000056260, 0x57060002a70000, 0xea40000ca7100236, 0x3001d2030005721, 0x196400002a7200, 0x36104002f6060019, 0x1020001702003ab6, 0x3ba610036e640, 0x38b530040603001, 0xb250036f61000b1, 0x4000a101000bf30, 0x37702000360400, 0xb5040026b60000b, 0xa63003aa720036f2, 0x37b3200326070, 0xa104000fb60003, 0x6b32000eb64000aa, 0x630039a62001b604], fw [0x5607003fe6300, 0x10a75002eb700021, 0xa50000e102003c40, 0x10605001b7060, 0x3ff65003e103002, 0x37070031b3000096, 0x50007100000ea74, 0x3fa020004a6100, 0x44730003ce430009, 0x707003cf120029a7, 0x3a630002a630, 0x7a600023a06001, 0x3b3000073030012b, 0x610028e040002203, 0x16221000570400, 0x2301003c1040018, 0xb03003db420011a1, 0x1a62000eb620, 0x3ce640018b70002, 0x204003cf6100322, 0x500002010007a71, 0x31b50001a30400, 0xbe4200046020000, 0xa64001d204001b20, 0x5000da7600137210, 0x86030002b51001, 0xab21000d703003aa, 0x300036e120004100], fw [0x44b3000, 0x56060007a240001, 0xa600004705000070, 0x30013b2500197200, 0x3fe310006a61003, 0xff5200086040005a, 0x1400226030024e06, 0x6a60001270500, 0x36e60003f1000014, 0xb3000406060000a6, 0x30037a600029b300, 0x417040040604000, 0xf604003f10300157, 0x30035b70001d603]]
def PTl8 : List ℕ := [fw [0xb20000000000, 0x4040000a500000, 0xf4000005060000f0, 0x10000f5300005010, 0xa510000e20000, 0xe400000e300000f, 0x6000005050000500, 0xf500000e4200, 0x1060000e410000, 0x1000000104000050, 0x40000a6300005020, 0xe310000e60000, 0xb530000f610000f, 0x420000e210000f54, 0x4020000f2100, 0xf6400001010000, 0xf620000e64000010, 0x50000e6200004010, 0xf630000405000, 0xe610000e510000e, 0x4300005030000f52, 0x4030000e0100, 0xe540000e530000, 0x6010000102000040, 0x60000f430000e520, 0xf310000e65000, 0xf410000f300000f, 0x2000004000000f32], fw [0xe50000, 0xe320000f5100001, 0x30000e630000f65]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 2 => PTl2.getD b 0
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 100 (Sgen 100 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_2_0_7 : span (Z 2) 7 0 = true := by decide +kernel
theorem z_2 : span (Z 2) 7 0 = true := h_2_0_7
set_option maxRecDepth 1000000 in
theorem h_3_0_12 : span (Z 3) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_12_12 : span (Z 3) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_24_12 : span (Z 3) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_36_6 : span (Z 3) 6 36 = true := by decide +kernel
theorem j_3_0_24 : span (Z 3) 24 0 = true := @span_join (Z 3) 12 0 12 h_3_0_12 h_3_12_12
theorem j_3_24_18 : span (Z 3) 18 24 = true := @span_join (Z 3) 12 24 6 h_3_24_12 h_3_36_6
theorem j_3_0_42 : span (Z 3) 42 0 = true := @span_join (Z 3) 24 0 18 j_3_0_24 j_3_24_18
theorem z_3 : span (Z 3) 42 0 = true := j_3_0_42
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_36_12 : span (Z 4) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_48_12 : span (Z 4) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_60_12 : span (Z 4) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_72_12 : span (Z 4) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_84_12 : span (Z 4) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_96_12 : span (Z 4) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_108_12 : span (Z 4) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_120_12 : span (Z 4) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_132_12 : span (Z 4) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_144_12 : span (Z 4) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_156_12 : span (Z 4) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_168_12 : span (Z 4) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_180_12 : span (Z 4) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_192_12 : span (Z 4) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_204_12 : span (Z 4) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_216_12 : span (Z 4) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_228_12 : span (Z 4) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_240_12 : span (Z 4) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_252_12 : span (Z 4) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_264_7 : span (Z 4) 7 264 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_24 : span (Z 4) 24 96 = true := @span_join (Z 4) 12 96 12 h_4_96_12 h_4_108_12
theorem j_4_120_24 : span (Z 4) 24 120 = true := @span_join (Z 4) 12 120 12 h_4_120_12 h_4_132_12
theorem j_4_144_24 : span (Z 4) 24 144 = true := @span_join (Z 4) 12 144 12 h_4_144_12 h_4_156_12
theorem j_4_168_24 : span (Z 4) 24 168 = true := @span_join (Z 4) 12 168 12 h_4_168_12 h_4_180_12
theorem j_4_192_24 : span (Z 4) 24 192 = true := @span_join (Z 4) 12 192 12 h_4_192_12 h_4_204_12
theorem j_4_216_24 : span (Z 4) 24 216 = true := @span_join (Z 4) 12 216 12 h_4_216_12 h_4_228_12
theorem j_4_240_24 : span (Z 4) 24 240 = true := @span_join (Z 4) 12 240 12 h_4_240_12 h_4_252_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_144_48 : span (Z 4) 48 144 = true := @span_join (Z 4) 24 144 24 j_4_144_24 j_4_168_24
theorem j_4_192_48 : span (Z 4) 48 192 = true := @span_join (Z 4) 24 192 24 j_4_192_24 j_4_216_24
theorem j_4_240_31 : span (Z 4) 31 240 = true := @span_join (Z 4) 24 240 7 j_4_240_24 h_4_264_7
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_96 : span (Z 4) 96 96 = true := @span_join (Z 4) 48 96 48 j_4_96_48 j_4_144_48
theorem j_4_192_79 : span (Z 4) 79 192 = true := @span_join (Z 4) 48 192 31 j_4_192_48 j_4_240_31
theorem j_4_0_192 : span (Z 4) 192 0 = true := @span_join (Z 4) 96 0 96 j_4_0_96 j_4_96_96
theorem j_4_0_271 : span (Z 4) 271 0 = true := @span_join (Z 4) 192 0 79 j_4_0_192 j_4_192_79
theorem z_4 : span (Z 4) 271 0 = true := j_4_0_271
set_option maxRecDepth 1000000 in
theorem h_5_0_12 : span (Z 5) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_12_12 : span (Z 5) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_24_12 : span (Z 5) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_36_12 : span (Z 5) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_48_12 : span (Z 5) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_60_12 : span (Z 5) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_72_12 : span (Z 5) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_84_12 : span (Z 5) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_96_12 : span (Z 5) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_108_12 : span (Z 5) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_120_12 : span (Z 5) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_132_12 : span (Z 5) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_144_12 : span (Z 5) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_156_12 : span (Z 5) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_168_12 : span (Z 5) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_180_12 : span (Z 5) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_192_12 : span (Z 5) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_204_12 : span (Z 5) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_216_12 : span (Z 5) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_228_12 : span (Z 5) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_240_12 : span (Z 5) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_252_12 : span (Z 5) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_264_12 : span (Z 5) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_276_12 : span (Z 5) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_288_12 : span (Z 5) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_300_12 : span (Z 5) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_312_12 : span (Z 5) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_324_12 : span (Z 5) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_336_12 : span (Z 5) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_348_12 : span (Z 5) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_360_12 : span (Z 5) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_372_12 : span (Z 5) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_384_12 : span (Z 5) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_396_12 : span (Z 5) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_408_12 : span (Z 5) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_420_12 : span (Z 5) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_432_12 : span (Z 5) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_444_12 : span (Z 5) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_456_12 : span (Z 5) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_468_12 : span (Z 5) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_480_12 : span (Z 5) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_492_12 : span (Z 5) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_504_12 : span (Z 5) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_516_12 : span (Z 5) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_528_12 : span (Z 5) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_540_12 : span (Z 5) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_552_12 : span (Z 5) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_564_12 : span (Z 5) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_576_12 : span (Z 5) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_588_12 : span (Z 5) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_600_12 : span (Z 5) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_612_12 : span (Z 5) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_624_12 : span (Z 5) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_636_12 : span (Z 5) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_648_12 : span (Z 5) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_660_12 : span (Z 5) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_672_12 : span (Z 5) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_684_12 : span (Z 5) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_696_12 : span (Z 5) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_708_12 : span (Z 5) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_720_12 : span (Z 5) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_732_12 : span (Z 5) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_744_12 : span (Z 5) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_756_12 : span (Z 5) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_768_12 : span (Z 5) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_780_12 : span (Z 5) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_792_12 : span (Z 5) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_804_12 : span (Z 5) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_816_12 : span (Z 5) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_828_10 : span (Z 5) 10 828 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_144_24 : span (Z 5) 24 144 = true := @span_join (Z 5) 12 144 12 h_5_144_12 h_5_156_12
theorem j_5_168_24 : span (Z 5) 24 168 = true := @span_join (Z 5) 12 168 12 h_5_168_12 h_5_180_12
theorem j_5_192_24 : span (Z 5) 24 192 = true := @span_join (Z 5) 12 192 12 h_5_192_12 h_5_204_12
theorem j_5_216_24 : span (Z 5) 24 216 = true := @span_join (Z 5) 12 216 12 h_5_216_12 h_5_228_12
theorem j_5_240_24 : span (Z 5) 24 240 = true := @span_join (Z 5) 12 240 12 h_5_240_12 h_5_252_12
theorem j_5_264_24 : span (Z 5) 24 264 = true := @span_join (Z 5) 12 264 12 h_5_264_12 h_5_276_12
theorem j_5_288_24 : span (Z 5) 24 288 = true := @span_join (Z 5) 12 288 12 h_5_288_12 h_5_300_12
theorem j_5_312_24 : span (Z 5) 24 312 = true := @span_join (Z 5) 12 312 12 h_5_312_12 h_5_324_12
theorem j_5_336_24 : span (Z 5) 24 336 = true := @span_join (Z 5) 12 336 12 h_5_336_12 h_5_348_12
theorem j_5_360_24 : span (Z 5) 24 360 = true := @span_join (Z 5) 12 360 12 h_5_360_12 h_5_372_12
theorem j_5_384_24 : span (Z 5) 24 384 = true := @span_join (Z 5) 12 384 12 h_5_384_12 h_5_396_12
theorem j_5_408_24 : span (Z 5) 24 408 = true := @span_join (Z 5) 12 408 12 h_5_408_12 h_5_420_12
theorem j_5_432_24 : span (Z 5) 24 432 = true := @span_join (Z 5) 12 432 12 h_5_432_12 h_5_444_12
theorem j_5_456_24 : span (Z 5) 24 456 = true := @span_join (Z 5) 12 456 12 h_5_456_12 h_5_468_12
theorem j_5_480_24 : span (Z 5) 24 480 = true := @span_join (Z 5) 12 480 12 h_5_480_12 h_5_492_12
theorem j_5_504_24 : span (Z 5) 24 504 = true := @span_join (Z 5) 12 504 12 h_5_504_12 h_5_516_12
theorem j_5_528_24 : span (Z 5) 24 528 = true := @span_join (Z 5) 12 528 12 h_5_528_12 h_5_540_12
theorem j_5_552_24 : span (Z 5) 24 552 = true := @span_join (Z 5) 12 552 12 h_5_552_12 h_5_564_12
theorem j_5_576_24 : span (Z 5) 24 576 = true := @span_join (Z 5) 12 576 12 h_5_576_12 h_5_588_12
theorem j_5_600_24 : span (Z 5) 24 600 = true := @span_join (Z 5) 12 600 12 h_5_600_12 h_5_612_12
theorem j_5_624_24 : span (Z 5) 24 624 = true := @span_join (Z 5) 12 624 12 h_5_624_12 h_5_636_12
theorem j_5_648_24 : span (Z 5) 24 648 = true := @span_join (Z 5) 12 648 12 h_5_648_12 h_5_660_12
theorem j_5_672_24 : span (Z 5) 24 672 = true := @span_join (Z 5) 12 672 12 h_5_672_12 h_5_684_12
theorem j_5_696_24 : span (Z 5) 24 696 = true := @span_join (Z 5) 12 696 12 h_5_696_12 h_5_708_12
theorem j_5_720_24 : span (Z 5) 24 720 = true := @span_join (Z 5) 12 720 12 h_5_720_12 h_5_732_12
theorem j_5_744_24 : span (Z 5) 24 744 = true := @span_join (Z 5) 12 744 12 h_5_744_12 h_5_756_12
theorem j_5_768_24 : span (Z 5) 24 768 = true := @span_join (Z 5) 12 768 12 h_5_768_12 h_5_780_12
theorem j_5_792_24 : span (Z 5) 24 792 = true := @span_join (Z 5) 12 792 12 h_5_792_12 h_5_804_12
theorem j_5_816_22 : span (Z 5) 22 816 = true := @span_join (Z 5) 12 816 10 h_5_816_12 h_5_828_10
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_288_48 : span (Z 5) 48 288 = true := @span_join (Z 5) 24 288 24 j_5_288_24 j_5_312_24
theorem j_5_336_48 : span (Z 5) 48 336 = true := @span_join (Z 5) 24 336 24 j_5_336_24 j_5_360_24
theorem j_5_384_48 : span (Z 5) 48 384 = true := @span_join (Z 5) 24 384 24 j_5_384_24 j_5_408_24
theorem j_5_432_48 : span (Z 5) 48 432 = true := @span_join (Z 5) 24 432 24 j_5_432_24 j_5_456_24
theorem j_5_480_48 : span (Z 5) 48 480 = true := @span_join (Z 5) 24 480 24 j_5_480_24 j_5_504_24
theorem j_5_528_48 : span (Z 5) 48 528 = true := @span_join (Z 5) 24 528 24 j_5_528_24 j_5_552_24
theorem j_5_576_48 : span (Z 5) 48 576 = true := @span_join (Z 5) 24 576 24 j_5_576_24 j_5_600_24
theorem j_5_624_48 : span (Z 5) 48 624 = true := @span_join (Z 5) 24 624 24 j_5_624_24 j_5_648_24
theorem j_5_672_48 : span (Z 5) 48 672 = true := @span_join (Z 5) 24 672 24 j_5_672_24 j_5_696_24
theorem j_5_720_48 : span (Z 5) 48 720 = true := @span_join (Z 5) 24 720 24 j_5_720_24 j_5_744_24
theorem j_5_768_48 : span (Z 5) 48 768 = true := @span_join (Z 5) 24 768 24 j_5_768_24 j_5_792_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_384_96 : span (Z 5) 96 384 = true := @span_join (Z 5) 48 384 48 j_5_384_48 j_5_432_48
theorem j_5_480_96 : span (Z 5) 96 480 = true := @span_join (Z 5) 48 480 48 j_5_480_48 j_5_528_48
theorem j_5_576_96 : span (Z 5) 96 576 = true := @span_join (Z 5) 48 576 48 j_5_576_48 j_5_624_48
theorem j_5_672_96 : span (Z 5) 96 672 = true := @span_join (Z 5) 48 672 48 j_5_672_48 j_5_720_48
theorem j_5_768_70 : span (Z 5) 70 768 = true := @span_join (Z 5) 48 768 22 j_5_768_48 j_5_816_22
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_192 : span (Z 5) 192 576 = true := @span_join (Z 5) 96 576 96 j_5_576_96 j_5_672_96
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_0_838 : span (Z 5) 838 0 = true := @span_join (Z 5) 768 0 70 j_5_0_768 j_5_768_70
theorem z_5 : span (Z 5) 838 0 = true := j_5_0_838
set_option maxRecDepth 1000000 in
theorem h_6_0_12 : span (Z 6) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_12_12 : span (Z 6) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_24_12 : span (Z 6) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_36_12 : span (Z 6) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_48_12 : span (Z 6) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_60_12 : span (Z 6) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_72_12 : span (Z 6) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_84_12 : span (Z 6) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_96_12 : span (Z 6) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_108_12 : span (Z 6) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_120_12 : span (Z 6) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_132_12 : span (Z 6) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_144_12 : span (Z 6) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_156_12 : span (Z 6) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_168_12 : span (Z 6) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_180_12 : span (Z 6) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_192_12 : span (Z 6) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_204_12 : span (Z 6) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_216_12 : span (Z 6) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_228_12 : span (Z 6) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_240_12 : span (Z 6) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_252_12 : span (Z 6) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_264_12 : span (Z 6) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_276_12 : span (Z 6) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_288_12 : span (Z 6) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_300_12 : span (Z 6) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_312_12 : span (Z 6) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_324_12 : span (Z 6) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_336_12 : span (Z 6) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_348_12 : span (Z 6) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_360_12 : span (Z 6) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_372_12 : span (Z 6) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_384_12 : span (Z 6) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_396_12 : span (Z 6) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_408_12 : span (Z 6) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_420_12 : span (Z 6) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_432_12 : span (Z 6) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_444_12 : span (Z 6) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_456_12 : span (Z 6) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_468_12 : span (Z 6) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_480_12 : span (Z 6) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_492_12 : span (Z 6) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_504_12 : span (Z 6) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_516_12 : span (Z 6) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_528_12 : span (Z 6) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_540_12 : span (Z 6) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_552_12 : span (Z 6) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_564_12 : span (Z 6) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_576_12 : span (Z 6) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_588_12 : span (Z 6) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_600_12 : span (Z 6) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_612_12 : span (Z 6) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_624_12 : span (Z 6) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_636_12 : span (Z 6) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_648_12 : span (Z 6) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_660_12 : span (Z 6) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_672_12 : span (Z 6) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_684_12 : span (Z 6) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_696_12 : span (Z 6) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_708_12 : span (Z 6) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_720_12 : span (Z 6) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_732_12 : span (Z 6) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_744_12 : span (Z 6) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_756_12 : span (Z 6) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_768_12 : span (Z 6) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_780_12 : span (Z 6) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_792_12 : span (Z 6) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_804_12 : span (Z 6) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_816_12 : span (Z 6) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_828_12 : span (Z 6) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_840_12 : span (Z 6) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_852_12 : span (Z 6) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_864_12 : span (Z 6) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_876_12 : span (Z 6) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_888_12 : span (Z 6) 12 888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_900_12 : span (Z 6) 12 900 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_912_12 : span (Z 6) 12 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_924_12 : span (Z 6) 12 924 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_936_12 : span (Z 6) 12 936 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_948_12 : span (Z 6) 12 948 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_960_12 : span (Z 6) 12 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_972_12 : span (Z 6) 12 972 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_984_12 : span (Z 6) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_996_12 : span (Z 6) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1008_12 : span (Z 6) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1020_12 : span (Z 6) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1032_12 : span (Z 6) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1044_12 : span (Z 6) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1056_12 : span (Z 6) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1068_12 : span (Z 6) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1080_12 : span (Z 6) 12 1080 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1092_12 : span (Z 6) 12 1092 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1104_12 : span (Z 6) 12 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1116_12 : span (Z 6) 12 1116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1128_12 : span (Z 6) 12 1128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1140_12 : span (Z 6) 12 1140 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1152_12 : span (Z 6) 12 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1164_12 : span (Z 6) 12 1164 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1176_12 : span (Z 6) 12 1176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1188_12 : span (Z 6) 12 1188 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1200_12 : span (Z 6) 12 1200 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1212_12 : span (Z 6) 12 1212 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1224_12 : span (Z 6) 12 1224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1236_12 : span (Z 6) 12 1236 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1248_12 : span (Z 6) 12 1248 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1260_12 : span (Z 6) 12 1260 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1272_12 : span (Z 6) 12 1272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1284_12 : span (Z 6) 12 1284 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1296_12 : span (Z 6) 12 1296 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1308_12 : span (Z 6) 12 1308 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1320_12 : span (Z 6) 12 1320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1332_12 : span (Z 6) 12 1332 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1344_12 : span (Z 6) 12 1344 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1356_12 : span (Z 6) 12 1356 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1368_12 : span (Z 6) 12 1368 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1380_12 : span (Z 6) 12 1380 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1392_12 : span (Z 6) 12 1392 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1404_12 : span (Z 6) 12 1404 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1416_12 : span (Z 6) 12 1416 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1428_12 : span (Z 6) 12 1428 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1440_12 : span (Z 6) 12 1440 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1452_12 : span (Z 6) 12 1452 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1464_12 : span (Z 6) 12 1464 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1476_12 : span (Z 6) 12 1476 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1488_12 : span (Z 6) 12 1488 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1500_12 : span (Z 6) 12 1500 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1512_12 : span (Z 6) 12 1512 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1524_12 : span (Z 6) 12 1524 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1536_12 : span (Z 6) 12 1536 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1548_12 : span (Z 6) 12 1548 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1560_12 : span (Z 6) 12 1560 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1572_12 : span (Z 6) 12 1572 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1584_12 : span (Z 6) 12 1584 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1596_12 : span (Z 6) 12 1596 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1608_12 : span (Z 6) 12 1608 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1620_12 : span (Z 6) 12 1620 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1632_12 : span (Z 6) 12 1632 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1644_12 : span (Z 6) 12 1644 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1656_12 : span (Z 6) 12 1656 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1668_12 : span (Z 6) 12 1668 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1680_12 : span (Z 6) 12 1680 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1692_12 : span (Z 6) 12 1692 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1704_12 : span (Z 6) 12 1704 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1716_12 : span (Z 6) 12 1716 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1728_12 : span (Z 6) 12 1728 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1740_12 : span (Z 6) 12 1740 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1752_12 : span (Z 6) 12 1752 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1764_12 : span (Z 6) 12 1764 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1776_12 : span (Z 6) 12 1776 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1788_12 : span (Z 6) 12 1788 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1800_12 : span (Z 6) 12 1800 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1812_12 : span (Z 6) 12 1812 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1824_1 : span (Z 6) 1 1824 = true := by decide +kernel
theorem j_6_0_24 : span (Z 6) 24 0 = true := @span_join (Z 6) 12 0 12 h_6_0_12 h_6_12_12
theorem j_6_24_24 : span (Z 6) 24 24 = true := @span_join (Z 6) 12 24 12 h_6_24_12 h_6_36_12
theorem j_6_48_24 : span (Z 6) 24 48 = true := @span_join (Z 6) 12 48 12 h_6_48_12 h_6_60_12
theorem j_6_72_24 : span (Z 6) 24 72 = true := @span_join (Z 6) 12 72 12 h_6_72_12 h_6_84_12
theorem j_6_96_24 : span (Z 6) 24 96 = true := @span_join (Z 6) 12 96 12 h_6_96_12 h_6_108_12
theorem j_6_120_24 : span (Z 6) 24 120 = true := @span_join (Z 6) 12 120 12 h_6_120_12 h_6_132_12
theorem j_6_144_24 : span (Z 6) 24 144 = true := @span_join (Z 6) 12 144 12 h_6_144_12 h_6_156_12
theorem j_6_168_24 : span (Z 6) 24 168 = true := @span_join (Z 6) 12 168 12 h_6_168_12 h_6_180_12
theorem j_6_192_24 : span (Z 6) 24 192 = true := @span_join (Z 6) 12 192 12 h_6_192_12 h_6_204_12
theorem j_6_216_24 : span (Z 6) 24 216 = true := @span_join (Z 6) 12 216 12 h_6_216_12 h_6_228_12
theorem j_6_240_24 : span (Z 6) 24 240 = true := @span_join (Z 6) 12 240 12 h_6_240_12 h_6_252_12
theorem j_6_264_24 : span (Z 6) 24 264 = true := @span_join (Z 6) 12 264 12 h_6_264_12 h_6_276_12
theorem j_6_288_24 : span (Z 6) 24 288 = true := @span_join (Z 6) 12 288 12 h_6_288_12 h_6_300_12
theorem j_6_312_24 : span (Z 6) 24 312 = true := @span_join (Z 6) 12 312 12 h_6_312_12 h_6_324_12
theorem j_6_336_24 : span (Z 6) 24 336 = true := @span_join (Z 6) 12 336 12 h_6_336_12 h_6_348_12
theorem j_6_360_24 : span (Z 6) 24 360 = true := @span_join (Z 6) 12 360 12 h_6_360_12 h_6_372_12
theorem j_6_384_24 : span (Z 6) 24 384 = true := @span_join (Z 6) 12 384 12 h_6_384_12 h_6_396_12
theorem j_6_408_24 : span (Z 6) 24 408 = true := @span_join (Z 6) 12 408 12 h_6_408_12 h_6_420_12
theorem j_6_432_24 : span (Z 6) 24 432 = true := @span_join (Z 6) 12 432 12 h_6_432_12 h_6_444_12
theorem j_6_456_24 : span (Z 6) 24 456 = true := @span_join (Z 6) 12 456 12 h_6_456_12 h_6_468_12
theorem j_6_480_24 : span (Z 6) 24 480 = true := @span_join (Z 6) 12 480 12 h_6_480_12 h_6_492_12
theorem j_6_504_24 : span (Z 6) 24 504 = true := @span_join (Z 6) 12 504 12 h_6_504_12 h_6_516_12
theorem j_6_528_24 : span (Z 6) 24 528 = true := @span_join (Z 6) 12 528 12 h_6_528_12 h_6_540_12
theorem j_6_552_24 : span (Z 6) 24 552 = true := @span_join (Z 6) 12 552 12 h_6_552_12 h_6_564_12
theorem j_6_576_24 : span (Z 6) 24 576 = true := @span_join (Z 6) 12 576 12 h_6_576_12 h_6_588_12
theorem j_6_600_24 : span (Z 6) 24 600 = true := @span_join (Z 6) 12 600 12 h_6_600_12 h_6_612_12
theorem j_6_624_24 : span (Z 6) 24 624 = true := @span_join (Z 6) 12 624 12 h_6_624_12 h_6_636_12
theorem j_6_648_24 : span (Z 6) 24 648 = true := @span_join (Z 6) 12 648 12 h_6_648_12 h_6_660_12
theorem j_6_672_24 : span (Z 6) 24 672 = true := @span_join (Z 6) 12 672 12 h_6_672_12 h_6_684_12
theorem j_6_696_24 : span (Z 6) 24 696 = true := @span_join (Z 6) 12 696 12 h_6_696_12 h_6_708_12
theorem j_6_720_24 : span (Z 6) 24 720 = true := @span_join (Z 6) 12 720 12 h_6_720_12 h_6_732_12
theorem j_6_744_24 : span (Z 6) 24 744 = true := @span_join (Z 6) 12 744 12 h_6_744_12 h_6_756_12
theorem j_6_768_24 : span (Z 6) 24 768 = true := @span_join (Z 6) 12 768 12 h_6_768_12 h_6_780_12
theorem j_6_792_24 : span (Z 6) 24 792 = true := @span_join (Z 6) 12 792 12 h_6_792_12 h_6_804_12
theorem j_6_816_24 : span (Z 6) 24 816 = true := @span_join (Z 6) 12 816 12 h_6_816_12 h_6_828_12
theorem j_6_840_24 : span (Z 6) 24 840 = true := @span_join (Z 6) 12 840 12 h_6_840_12 h_6_852_12
theorem j_6_864_24 : span (Z 6) 24 864 = true := @span_join (Z 6) 12 864 12 h_6_864_12 h_6_876_12
theorem j_6_888_24 : span (Z 6) 24 888 = true := @span_join (Z 6) 12 888 12 h_6_888_12 h_6_900_12
theorem j_6_912_24 : span (Z 6) 24 912 = true := @span_join (Z 6) 12 912 12 h_6_912_12 h_6_924_12
theorem j_6_936_24 : span (Z 6) 24 936 = true := @span_join (Z 6) 12 936 12 h_6_936_12 h_6_948_12
theorem j_6_960_24 : span (Z 6) 24 960 = true := @span_join (Z 6) 12 960 12 h_6_960_12 h_6_972_12
theorem j_6_984_24 : span (Z 6) 24 984 = true := @span_join (Z 6) 12 984 12 h_6_984_12 h_6_996_12
theorem j_6_1008_24 : span (Z 6) 24 1008 = true := @span_join (Z 6) 12 1008 12 h_6_1008_12 h_6_1020_12
theorem j_6_1032_24 : span (Z 6) 24 1032 = true := @span_join (Z 6) 12 1032 12 h_6_1032_12 h_6_1044_12
theorem j_6_1056_24 : span (Z 6) 24 1056 = true := @span_join (Z 6) 12 1056 12 h_6_1056_12 h_6_1068_12
theorem j_6_1080_24 : span (Z 6) 24 1080 = true := @span_join (Z 6) 12 1080 12 h_6_1080_12 h_6_1092_12
theorem j_6_1104_24 : span (Z 6) 24 1104 = true := @span_join (Z 6) 12 1104 12 h_6_1104_12 h_6_1116_12
theorem j_6_1128_24 : span (Z 6) 24 1128 = true := @span_join (Z 6) 12 1128 12 h_6_1128_12 h_6_1140_12
theorem j_6_1152_24 : span (Z 6) 24 1152 = true := @span_join (Z 6) 12 1152 12 h_6_1152_12 h_6_1164_12
theorem j_6_1176_24 : span (Z 6) 24 1176 = true := @span_join (Z 6) 12 1176 12 h_6_1176_12 h_6_1188_12
theorem j_6_1200_24 : span (Z 6) 24 1200 = true := @span_join (Z 6) 12 1200 12 h_6_1200_12 h_6_1212_12
theorem j_6_1224_24 : span (Z 6) 24 1224 = true := @span_join (Z 6) 12 1224 12 h_6_1224_12 h_6_1236_12
theorem j_6_1248_24 : span (Z 6) 24 1248 = true := @span_join (Z 6) 12 1248 12 h_6_1248_12 h_6_1260_12
theorem j_6_1272_24 : span (Z 6) 24 1272 = true := @span_join (Z 6) 12 1272 12 h_6_1272_12 h_6_1284_12
theorem j_6_1296_24 : span (Z 6) 24 1296 = true := @span_join (Z 6) 12 1296 12 h_6_1296_12 h_6_1308_12
theorem j_6_1320_24 : span (Z 6) 24 1320 = true := @span_join (Z 6) 12 1320 12 h_6_1320_12 h_6_1332_12
theorem j_6_1344_24 : span (Z 6) 24 1344 = true := @span_join (Z 6) 12 1344 12 h_6_1344_12 h_6_1356_12
theorem j_6_1368_24 : span (Z 6) 24 1368 = true := @span_join (Z 6) 12 1368 12 h_6_1368_12 h_6_1380_12
theorem j_6_1392_24 : span (Z 6) 24 1392 = true := @span_join (Z 6) 12 1392 12 h_6_1392_12 h_6_1404_12
theorem j_6_1416_24 : span (Z 6) 24 1416 = true := @span_join (Z 6) 12 1416 12 h_6_1416_12 h_6_1428_12
theorem j_6_1440_24 : span (Z 6) 24 1440 = true := @span_join (Z 6) 12 1440 12 h_6_1440_12 h_6_1452_12
theorem j_6_1464_24 : span (Z 6) 24 1464 = true := @span_join (Z 6) 12 1464 12 h_6_1464_12 h_6_1476_12
theorem j_6_1488_24 : span (Z 6) 24 1488 = true := @span_join (Z 6) 12 1488 12 h_6_1488_12 h_6_1500_12
theorem j_6_1512_24 : span (Z 6) 24 1512 = true := @span_join (Z 6) 12 1512 12 h_6_1512_12 h_6_1524_12
theorem j_6_1536_24 : span (Z 6) 24 1536 = true := @span_join (Z 6) 12 1536 12 h_6_1536_12 h_6_1548_12
theorem j_6_1560_24 : span (Z 6) 24 1560 = true := @span_join (Z 6) 12 1560 12 h_6_1560_12 h_6_1572_12
theorem j_6_1584_24 : span (Z 6) 24 1584 = true := @span_join (Z 6) 12 1584 12 h_6_1584_12 h_6_1596_12
theorem j_6_1608_24 : span (Z 6) 24 1608 = true := @span_join (Z 6) 12 1608 12 h_6_1608_12 h_6_1620_12
theorem j_6_1632_24 : span (Z 6) 24 1632 = true := @span_join (Z 6) 12 1632 12 h_6_1632_12 h_6_1644_12
theorem j_6_1656_24 : span (Z 6) 24 1656 = true := @span_join (Z 6) 12 1656 12 h_6_1656_12 h_6_1668_12
theorem j_6_1680_24 : span (Z 6) 24 1680 = true := @span_join (Z 6) 12 1680 12 h_6_1680_12 h_6_1692_12
theorem j_6_1704_24 : span (Z 6) 24 1704 = true := @span_join (Z 6) 12 1704 12 h_6_1704_12 h_6_1716_12
theorem j_6_1728_24 : span (Z 6) 24 1728 = true := @span_join (Z 6) 12 1728 12 h_6_1728_12 h_6_1740_12
theorem j_6_1752_24 : span (Z 6) 24 1752 = true := @span_join (Z 6) 12 1752 12 h_6_1752_12 h_6_1764_12
theorem j_6_1776_24 : span (Z 6) 24 1776 = true := @span_join (Z 6) 12 1776 12 h_6_1776_12 h_6_1788_12
theorem j_6_1800_24 : span (Z 6) 24 1800 = true := @span_join (Z 6) 12 1800 12 h_6_1800_12 h_6_1812_12
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_48 : span (Z 6) 48 192 = true := @span_join (Z 6) 24 192 24 j_6_192_24 j_6_216_24
theorem j_6_240_48 : span (Z 6) 48 240 = true := @span_join (Z 6) 24 240 24 j_6_240_24 j_6_264_24
theorem j_6_288_48 : span (Z 6) 48 288 = true := @span_join (Z 6) 24 288 24 j_6_288_24 j_6_312_24
theorem j_6_336_48 : span (Z 6) 48 336 = true := @span_join (Z 6) 24 336 24 j_6_336_24 j_6_360_24
theorem j_6_384_48 : span (Z 6) 48 384 = true := @span_join (Z 6) 24 384 24 j_6_384_24 j_6_408_24
theorem j_6_432_48 : span (Z 6) 48 432 = true := @span_join (Z 6) 24 432 24 j_6_432_24 j_6_456_24
theorem j_6_480_48 : span (Z 6) 48 480 = true := @span_join (Z 6) 24 480 24 j_6_480_24 j_6_504_24
theorem j_6_528_48 : span (Z 6) 48 528 = true := @span_join (Z 6) 24 528 24 j_6_528_24 j_6_552_24
theorem j_6_576_48 : span (Z 6) 48 576 = true := @span_join (Z 6) 24 576 24 j_6_576_24 j_6_600_24
theorem j_6_624_48 : span (Z 6) 48 624 = true := @span_join (Z 6) 24 624 24 j_6_624_24 j_6_648_24
theorem j_6_672_48 : span (Z 6) 48 672 = true := @span_join (Z 6) 24 672 24 j_6_672_24 j_6_696_24
theorem j_6_720_48 : span (Z 6) 48 720 = true := @span_join (Z 6) 24 720 24 j_6_720_24 j_6_744_24
theorem j_6_768_48 : span (Z 6) 48 768 = true := @span_join (Z 6) 24 768 24 j_6_768_24 j_6_792_24
theorem j_6_816_48 : span (Z 6) 48 816 = true := @span_join (Z 6) 24 816 24 j_6_816_24 j_6_840_24
theorem j_6_864_48 : span (Z 6) 48 864 = true := @span_join (Z 6) 24 864 24 j_6_864_24 j_6_888_24
theorem j_6_912_48 : span (Z 6) 48 912 = true := @span_join (Z 6) 24 912 24 j_6_912_24 j_6_936_24
theorem j_6_960_48 : span (Z 6) 48 960 = true := @span_join (Z 6) 24 960 24 j_6_960_24 j_6_984_24
theorem j_6_1008_48 : span (Z 6) 48 1008 = true := @span_join (Z 6) 24 1008 24 j_6_1008_24 j_6_1032_24
theorem j_6_1056_48 : span (Z 6) 48 1056 = true := @span_join (Z 6) 24 1056 24 j_6_1056_24 j_6_1080_24
theorem j_6_1104_48 : span (Z 6) 48 1104 = true := @span_join (Z 6) 24 1104 24 j_6_1104_24 j_6_1128_24
theorem j_6_1152_48 : span (Z 6) 48 1152 = true := @span_join (Z 6) 24 1152 24 j_6_1152_24 j_6_1176_24
theorem j_6_1200_48 : span (Z 6) 48 1200 = true := @span_join (Z 6) 24 1200 24 j_6_1200_24 j_6_1224_24
theorem j_6_1248_48 : span (Z 6) 48 1248 = true := @span_join (Z 6) 24 1248 24 j_6_1248_24 j_6_1272_24
theorem j_6_1296_48 : span (Z 6) 48 1296 = true := @span_join (Z 6) 24 1296 24 j_6_1296_24 j_6_1320_24
theorem j_6_1344_48 : span (Z 6) 48 1344 = true := @span_join (Z 6) 24 1344 24 j_6_1344_24 j_6_1368_24
theorem j_6_1392_48 : span (Z 6) 48 1392 = true := @span_join (Z 6) 24 1392 24 j_6_1392_24 j_6_1416_24
theorem j_6_1440_48 : span (Z 6) 48 1440 = true := @span_join (Z 6) 24 1440 24 j_6_1440_24 j_6_1464_24
theorem j_6_1488_48 : span (Z 6) 48 1488 = true := @span_join (Z 6) 24 1488 24 j_6_1488_24 j_6_1512_24
theorem j_6_1536_48 : span (Z 6) 48 1536 = true := @span_join (Z 6) 24 1536 24 j_6_1536_24 j_6_1560_24
theorem j_6_1584_48 : span (Z 6) 48 1584 = true := @span_join (Z 6) 24 1584 24 j_6_1584_24 j_6_1608_24
theorem j_6_1632_48 : span (Z 6) 48 1632 = true := @span_join (Z 6) 24 1632 24 j_6_1632_24 j_6_1656_24
theorem j_6_1680_48 : span (Z 6) 48 1680 = true := @span_join (Z 6) 24 1680 24 j_6_1680_24 j_6_1704_24
theorem j_6_1728_48 : span (Z 6) 48 1728 = true := @span_join (Z 6) 24 1728 24 j_6_1728_24 j_6_1752_24
theorem j_6_1776_48 : span (Z 6) 48 1776 = true := @span_join (Z 6) 24 1776 24 j_6_1776_24 j_6_1800_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_96 : span (Z 6) 96 480 = true := @span_join (Z 6) 48 480 48 j_6_480_48 j_6_528_48
theorem j_6_576_96 : span (Z 6) 96 576 = true := @span_join (Z 6) 48 576 48 j_6_576_48 j_6_624_48
theorem j_6_672_96 : span (Z 6) 96 672 = true := @span_join (Z 6) 48 672 48 j_6_672_48 j_6_720_48
theorem j_6_768_96 : span (Z 6) 96 768 = true := @span_join (Z 6) 48 768 48 j_6_768_48 j_6_816_48
theorem j_6_864_96 : span (Z 6) 96 864 = true := @span_join (Z 6) 48 864 48 j_6_864_48 j_6_912_48
theorem j_6_960_96 : span (Z 6) 96 960 = true := @span_join (Z 6) 48 960 48 j_6_960_48 j_6_1008_48
theorem j_6_1056_96 : span (Z 6) 96 1056 = true := @span_join (Z 6) 48 1056 48 j_6_1056_48 j_6_1104_48
theorem j_6_1152_96 : span (Z 6) 96 1152 = true := @span_join (Z 6) 48 1152 48 j_6_1152_48 j_6_1200_48
theorem j_6_1248_96 : span (Z 6) 96 1248 = true := @span_join (Z 6) 48 1248 48 j_6_1248_48 j_6_1296_48
theorem j_6_1344_96 : span (Z 6) 96 1344 = true := @span_join (Z 6) 48 1344 48 j_6_1344_48 j_6_1392_48
theorem j_6_1440_96 : span (Z 6) 96 1440 = true := @span_join (Z 6) 48 1440 48 j_6_1440_48 j_6_1488_48
theorem j_6_1536_96 : span (Z 6) 96 1536 = true := @span_join (Z 6) 48 1536 48 j_6_1536_48 j_6_1584_48
theorem j_6_1632_96 : span (Z 6) 96 1632 = true := @span_join (Z 6) 48 1632 48 j_6_1632_48 j_6_1680_48
theorem j_6_1728_96 : span (Z 6) 96 1728 = true := @span_join (Z 6) 48 1728 48 j_6_1728_48 j_6_1776_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_192 : span (Z 6) 192 1152 = true := @span_join (Z 6) 96 1152 96 j_6_1152_96 j_6_1248_96
theorem j_6_1344_192 : span (Z 6) 192 1344 = true := @span_join (Z 6) 96 1344 96 j_6_1344_96 j_6_1440_96
theorem j_6_1536_192 : span (Z 6) 192 1536 = true := @span_join (Z 6) 96 1536 96 j_6_1536_96 j_6_1632_96
theorem j_6_1728_97 : span (Z 6) 97 1728 = true := @span_join (Z 6) 96 1728 1 j_6_1728_96 h_6_1824_1
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_1536_289 : span (Z 6) 289 1536 = true := @span_join (Z 6) 192 1536 97 j_6_1536_192 j_6_1728_97
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_0_1825 : span (Z 6) 1825 0 = true := @span_join (Z 6) 1536 0 289 j_6_0_1536 j_6_1536_289
theorem z_6 : span (Z 6) 1825 0 = true := j_6_0_1825
set_option maxRecDepth 1000000 in
theorem h_7_0_12 : span (Z 7) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_12_12 : span (Z 7) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_24_12 : span (Z 7) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_36_12 : span (Z 7) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_48_12 : span (Z 7) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_60_12 : span (Z 7) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_72_12 : span (Z 7) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_84_12 : span (Z 7) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_96_12 : span (Z 7) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_108_12 : span (Z 7) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_120_12 : span (Z 7) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_132_12 : span (Z 7) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_144_12 : span (Z 7) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_156_12 : span (Z 7) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_168_12 : span (Z 7) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_180_12 : span (Z 7) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_192_12 : span (Z 7) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_204_12 : span (Z 7) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_216_12 : span (Z 7) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_228_12 : span (Z 7) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_240_12 : span (Z 7) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_252_12 : span (Z 7) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_264_12 : span (Z 7) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_276_12 : span (Z 7) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_288_12 : span (Z 7) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_300_12 : span (Z 7) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_312_12 : span (Z 7) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_324_12 : span (Z 7) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_336_12 : span (Z 7) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_348_12 : span (Z 7) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_360_12 : span (Z 7) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_372_12 : span (Z 7) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_384_12 : span (Z 7) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_396_12 : span (Z 7) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_408_12 : span (Z 7) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_420_12 : span (Z 7) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_432_12 : span (Z 7) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_444_12 : span (Z 7) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_456_12 : span (Z 7) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_468_12 : span (Z 7) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_480_12 : span (Z 7) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_492_12 : span (Z 7) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_504_12 : span (Z 7) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_516_12 : span (Z 7) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_528_12 : span (Z 7) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_540_12 : span (Z 7) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_552_12 : span (Z 7) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_564_12 : span (Z 7) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_576_12 : span (Z 7) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_588_12 : span (Z 7) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_600_12 : span (Z 7) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_612_12 : span (Z 7) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_624_12 : span (Z 7) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_636_12 : span (Z 7) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_648_12 : span (Z 7) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_660_12 : span (Z 7) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_672_12 : span (Z 7) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_684_12 : span (Z 7) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_696_12 : span (Z 7) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_708_12 : span (Z 7) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_720_12 : span (Z 7) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_732_12 : span (Z 7) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_744_12 : span (Z 7) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_756_12 : span (Z 7) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_768_12 : span (Z 7) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_780_12 : span (Z 7) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_792_12 : span (Z 7) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_804_12 : span (Z 7) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_816_12 : span (Z 7) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_828_12 : span (Z 7) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_840_12 : span (Z 7) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_852_12 : span (Z 7) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_864_12 : span (Z 7) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_876_12 : span (Z 7) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_888_12 : span (Z 7) 12 888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_900_12 : span (Z 7) 12 900 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_912_12 : span (Z 7) 12 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_924_12 : span (Z 7) 12 924 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_936_12 : span (Z 7) 12 936 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_948_12 : span (Z 7) 12 948 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_960_12 : span (Z 7) 12 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_972_12 : span (Z 7) 12 972 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_984_12 : span (Z 7) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_996_12 : span (Z 7) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1008_12 : span (Z 7) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1020_12 : span (Z 7) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1032_12 : span (Z 7) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1044_12 : span (Z 7) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1056_12 : span (Z 7) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1068_12 : span (Z 7) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1080_12 : span (Z 7) 12 1080 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1092_12 : span (Z 7) 12 1092 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1104_12 : span (Z 7) 12 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1116_12 : span (Z 7) 12 1116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1128_12 : span (Z 7) 12 1128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1140_12 : span (Z 7) 12 1140 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1152_12 : span (Z 7) 12 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1164_12 : span (Z 7) 12 1164 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1176_7 : span (Z 7) 7 1176 = true := by decide +kernel
theorem j_7_0_24 : span (Z 7) 24 0 = true := @span_join (Z 7) 12 0 12 h_7_0_12 h_7_12_12
theorem j_7_24_24 : span (Z 7) 24 24 = true := @span_join (Z 7) 12 24 12 h_7_24_12 h_7_36_12
theorem j_7_48_24 : span (Z 7) 24 48 = true := @span_join (Z 7) 12 48 12 h_7_48_12 h_7_60_12
theorem j_7_72_24 : span (Z 7) 24 72 = true := @span_join (Z 7) 12 72 12 h_7_72_12 h_7_84_12
theorem j_7_96_24 : span (Z 7) 24 96 = true := @span_join (Z 7) 12 96 12 h_7_96_12 h_7_108_12
theorem j_7_120_24 : span (Z 7) 24 120 = true := @span_join (Z 7) 12 120 12 h_7_120_12 h_7_132_12
theorem j_7_144_24 : span (Z 7) 24 144 = true := @span_join (Z 7) 12 144 12 h_7_144_12 h_7_156_12
theorem j_7_168_24 : span (Z 7) 24 168 = true := @span_join (Z 7) 12 168 12 h_7_168_12 h_7_180_12
theorem j_7_192_24 : span (Z 7) 24 192 = true := @span_join (Z 7) 12 192 12 h_7_192_12 h_7_204_12
theorem j_7_216_24 : span (Z 7) 24 216 = true := @span_join (Z 7) 12 216 12 h_7_216_12 h_7_228_12
theorem j_7_240_24 : span (Z 7) 24 240 = true := @span_join (Z 7) 12 240 12 h_7_240_12 h_7_252_12
theorem j_7_264_24 : span (Z 7) 24 264 = true := @span_join (Z 7) 12 264 12 h_7_264_12 h_7_276_12
theorem j_7_288_24 : span (Z 7) 24 288 = true := @span_join (Z 7) 12 288 12 h_7_288_12 h_7_300_12
theorem j_7_312_24 : span (Z 7) 24 312 = true := @span_join (Z 7) 12 312 12 h_7_312_12 h_7_324_12
theorem j_7_336_24 : span (Z 7) 24 336 = true := @span_join (Z 7) 12 336 12 h_7_336_12 h_7_348_12
theorem j_7_360_24 : span (Z 7) 24 360 = true := @span_join (Z 7) 12 360 12 h_7_360_12 h_7_372_12
theorem j_7_384_24 : span (Z 7) 24 384 = true := @span_join (Z 7) 12 384 12 h_7_384_12 h_7_396_12
theorem j_7_408_24 : span (Z 7) 24 408 = true := @span_join (Z 7) 12 408 12 h_7_408_12 h_7_420_12
theorem j_7_432_24 : span (Z 7) 24 432 = true := @span_join (Z 7) 12 432 12 h_7_432_12 h_7_444_12
theorem j_7_456_24 : span (Z 7) 24 456 = true := @span_join (Z 7) 12 456 12 h_7_456_12 h_7_468_12
theorem j_7_480_24 : span (Z 7) 24 480 = true := @span_join (Z 7) 12 480 12 h_7_480_12 h_7_492_12
theorem j_7_504_24 : span (Z 7) 24 504 = true := @span_join (Z 7) 12 504 12 h_7_504_12 h_7_516_12
theorem j_7_528_24 : span (Z 7) 24 528 = true := @span_join (Z 7) 12 528 12 h_7_528_12 h_7_540_12
theorem j_7_552_24 : span (Z 7) 24 552 = true := @span_join (Z 7) 12 552 12 h_7_552_12 h_7_564_12
theorem j_7_576_24 : span (Z 7) 24 576 = true := @span_join (Z 7) 12 576 12 h_7_576_12 h_7_588_12
theorem j_7_600_24 : span (Z 7) 24 600 = true := @span_join (Z 7) 12 600 12 h_7_600_12 h_7_612_12
theorem j_7_624_24 : span (Z 7) 24 624 = true := @span_join (Z 7) 12 624 12 h_7_624_12 h_7_636_12
theorem j_7_648_24 : span (Z 7) 24 648 = true := @span_join (Z 7) 12 648 12 h_7_648_12 h_7_660_12
theorem j_7_672_24 : span (Z 7) 24 672 = true := @span_join (Z 7) 12 672 12 h_7_672_12 h_7_684_12
theorem j_7_696_24 : span (Z 7) 24 696 = true := @span_join (Z 7) 12 696 12 h_7_696_12 h_7_708_12
theorem j_7_720_24 : span (Z 7) 24 720 = true := @span_join (Z 7) 12 720 12 h_7_720_12 h_7_732_12
theorem j_7_744_24 : span (Z 7) 24 744 = true := @span_join (Z 7) 12 744 12 h_7_744_12 h_7_756_12
theorem j_7_768_24 : span (Z 7) 24 768 = true := @span_join (Z 7) 12 768 12 h_7_768_12 h_7_780_12
theorem j_7_792_24 : span (Z 7) 24 792 = true := @span_join (Z 7) 12 792 12 h_7_792_12 h_7_804_12
theorem j_7_816_24 : span (Z 7) 24 816 = true := @span_join (Z 7) 12 816 12 h_7_816_12 h_7_828_12
theorem j_7_840_24 : span (Z 7) 24 840 = true := @span_join (Z 7) 12 840 12 h_7_840_12 h_7_852_12
theorem j_7_864_24 : span (Z 7) 24 864 = true := @span_join (Z 7) 12 864 12 h_7_864_12 h_7_876_12
theorem j_7_888_24 : span (Z 7) 24 888 = true := @span_join (Z 7) 12 888 12 h_7_888_12 h_7_900_12
theorem j_7_912_24 : span (Z 7) 24 912 = true := @span_join (Z 7) 12 912 12 h_7_912_12 h_7_924_12
theorem j_7_936_24 : span (Z 7) 24 936 = true := @span_join (Z 7) 12 936 12 h_7_936_12 h_7_948_12
theorem j_7_960_24 : span (Z 7) 24 960 = true := @span_join (Z 7) 12 960 12 h_7_960_12 h_7_972_12
theorem j_7_984_24 : span (Z 7) 24 984 = true := @span_join (Z 7) 12 984 12 h_7_984_12 h_7_996_12
theorem j_7_1008_24 : span (Z 7) 24 1008 = true := @span_join (Z 7) 12 1008 12 h_7_1008_12 h_7_1020_12
theorem j_7_1032_24 : span (Z 7) 24 1032 = true := @span_join (Z 7) 12 1032 12 h_7_1032_12 h_7_1044_12
theorem j_7_1056_24 : span (Z 7) 24 1056 = true := @span_join (Z 7) 12 1056 12 h_7_1056_12 h_7_1068_12
theorem j_7_1080_24 : span (Z 7) 24 1080 = true := @span_join (Z 7) 12 1080 12 h_7_1080_12 h_7_1092_12
theorem j_7_1104_24 : span (Z 7) 24 1104 = true := @span_join (Z 7) 12 1104 12 h_7_1104_12 h_7_1116_12
theorem j_7_1128_24 : span (Z 7) 24 1128 = true := @span_join (Z 7) 12 1128 12 h_7_1128_12 h_7_1140_12
theorem j_7_1152_24 : span (Z 7) 24 1152 = true := @span_join (Z 7) 12 1152 12 h_7_1152_12 h_7_1164_12
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_288_48 : span (Z 7) 48 288 = true := @span_join (Z 7) 24 288 24 j_7_288_24 j_7_312_24
theorem j_7_336_48 : span (Z 7) 48 336 = true := @span_join (Z 7) 24 336 24 j_7_336_24 j_7_360_24
theorem j_7_384_48 : span (Z 7) 48 384 = true := @span_join (Z 7) 24 384 24 j_7_384_24 j_7_408_24
theorem j_7_432_48 : span (Z 7) 48 432 = true := @span_join (Z 7) 24 432 24 j_7_432_24 j_7_456_24
theorem j_7_480_48 : span (Z 7) 48 480 = true := @span_join (Z 7) 24 480 24 j_7_480_24 j_7_504_24
theorem j_7_528_48 : span (Z 7) 48 528 = true := @span_join (Z 7) 24 528 24 j_7_528_24 j_7_552_24
theorem j_7_576_48 : span (Z 7) 48 576 = true := @span_join (Z 7) 24 576 24 j_7_576_24 j_7_600_24
theorem j_7_624_48 : span (Z 7) 48 624 = true := @span_join (Z 7) 24 624 24 j_7_624_24 j_7_648_24
theorem j_7_672_48 : span (Z 7) 48 672 = true := @span_join (Z 7) 24 672 24 j_7_672_24 j_7_696_24
theorem j_7_720_48 : span (Z 7) 48 720 = true := @span_join (Z 7) 24 720 24 j_7_720_24 j_7_744_24
theorem j_7_768_48 : span (Z 7) 48 768 = true := @span_join (Z 7) 24 768 24 j_7_768_24 j_7_792_24
theorem j_7_816_48 : span (Z 7) 48 816 = true := @span_join (Z 7) 24 816 24 j_7_816_24 j_7_840_24
theorem j_7_864_48 : span (Z 7) 48 864 = true := @span_join (Z 7) 24 864 24 j_7_864_24 j_7_888_24
theorem j_7_912_48 : span (Z 7) 48 912 = true := @span_join (Z 7) 24 912 24 j_7_912_24 j_7_936_24
theorem j_7_960_48 : span (Z 7) 48 960 = true := @span_join (Z 7) 24 960 24 j_7_960_24 j_7_984_24
theorem j_7_1008_48 : span (Z 7) 48 1008 = true := @span_join (Z 7) 24 1008 24 j_7_1008_24 j_7_1032_24
theorem j_7_1056_48 : span (Z 7) 48 1056 = true := @span_join (Z 7) 24 1056 24 j_7_1056_24 j_7_1080_24
theorem j_7_1104_48 : span (Z 7) 48 1104 = true := @span_join (Z 7) 24 1104 24 j_7_1104_24 j_7_1128_24
theorem j_7_1152_31 : span (Z 7) 31 1152 = true := @span_join (Z 7) 24 1152 7 j_7_1152_24 h_7_1176_7
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_96 : span (Z 7) 96 384 = true := @span_join (Z 7) 48 384 48 j_7_384_48 j_7_432_48
theorem j_7_480_96 : span (Z 7) 96 480 = true := @span_join (Z 7) 48 480 48 j_7_480_48 j_7_528_48
theorem j_7_576_96 : span (Z 7) 96 576 = true := @span_join (Z 7) 48 576 48 j_7_576_48 j_7_624_48
theorem j_7_672_96 : span (Z 7) 96 672 = true := @span_join (Z 7) 48 672 48 j_7_672_48 j_7_720_48
theorem j_7_768_96 : span (Z 7) 96 768 = true := @span_join (Z 7) 48 768 48 j_7_768_48 j_7_816_48
theorem j_7_864_96 : span (Z 7) 96 864 = true := @span_join (Z 7) 48 864 48 j_7_864_48 j_7_912_48
theorem j_7_960_96 : span (Z 7) 96 960 = true := @span_join (Z 7) 48 960 48 j_7_960_48 j_7_1008_48
theorem j_7_1056_96 : span (Z 7) 96 1056 = true := @span_join (Z 7) 48 1056 48 j_7_1056_48 j_7_1104_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_192 : span (Z 7) 192 960 = true := @span_join (Z 7) 96 960 96 j_7_960_96 j_7_1056_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_384 : span (Z 7) 384 768 = true := @span_join (Z 7) 192 768 192 j_7_768_192 j_7_960_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_415 : span (Z 7) 415 768 = true := @span_join (Z 7) 384 768 31 j_7_768_384 j_7_1152_31
theorem j_7_0_1183 : span (Z 7) 1183 0 = true := @span_join (Z 7) 768 0 415 j_7_0_768 j_7_768_415
theorem z_7 : span (Z 7) 1183 0 = true := j_7_0_1183
set_option maxRecDepth 1000000 in
theorem h_8_0_12 : span (Z 8) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_12_12 : span (Z 8) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_24_12 : span (Z 8) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_36_12 : span (Z 8) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_48_12 : span (Z 8) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_60_10 : span (Z 8) 10 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_22 : span (Z 8) 22 48 = true := @span_join (Z 8) 12 48 10 h_8_48_12 h_8_60_10
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_70 : span (Z 8) 70 0 = true := @span_join (Z 8) 48 0 22 j_8_0_48 j_8_48_22
theorem z_8 : span (Z 8) 70 0 = true := j_8_0_70
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 100 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (50 : ℕ).testBit i.val, fun i => (51 : ℕ).testBit i.val, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_9 i (Nat.zero_le i) hi
    )

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_107804__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_107804__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282224389165748674433634095255781376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282224389165748674433634095255781376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107804__k10.upper, PEqualNP.Outside.V_meta_107804__k10.lower⟩
