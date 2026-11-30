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
namespace PEqualNP.Outside.V_meta_107525__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffcfffcffcc0000) 64) 0xf000a00000000000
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
def rowsT : List ℕ := [44, 80, 41, 37, 44, 13, 18, 46, 81, 43, 39, 46, 15, 19, 84, 56, 52, 66, 28, 22, 85, 57, 53, 67, 29, 23, 96, 58, 54, 70, 30, 24, 97, 59, 55, 71, 31, 25, 112, 96, 80, 72, 66, 26, 113, 97, 81, 73, 67, 27, 112, 84, 74, 68, 28, 113, 85, 75, 69, 29, 96, 76, 70, 30, 97, 77, 71, 31, 112, 78, 72, 34, 113, 79, 73, 35, 74, 36, 75, 37, 76, 38, 77, 39, 78, 40, 79, 41, 84, 42, 85, 43, 44, 46, 50, 51, 52, 53, 54, 55, 45, 82, 45, 45, 60, 45, 82, 47, 83, 47, 47, 62, 47, 83, 86, 60, 60, 82, 60, 86, 87, 61, 61, 83, 61, 87, 98, 62, 62, 86, 62, 88, 99, 63, 63, 87, 63, 89, 114, 100, 88, 88, 98, 90, 115, 101, 89, 89, 99, 91, 116, 92, 90, 100, 92, 117, 93, 91, 101, 93, 104, 92, 102, 94, 105, 93, 103, 95, 120, 94, 104, 98, 121, 95, 105, 99, 106, 100, 107, 101, 108, 102, 109, 103, 110, 104, 111, 105, 116, 106, 117, 107, 108, 110, 114, 115, 116, 117, 118, 119]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xa8, 0xccccf0f0f83f03f0, 0x3f037ada8ccccf0f, 0xf83f03f03f0372c], fw [0xce, 0xa5a5aacc2131c5f7, 0xe9a7fc2cea5a5aac, 0xc2130c1e7a8a3ec0], fw [0xf3, 0x55fa22eedec209e7, 0xb7ddebdf355fa22e, 0xed68001c735d5cb9], fw [0x3, 0xaf5577bbb5acb36d, 0x9659ebd03af5566a, 0xaa528a32c9249ab5], fw [0xfc, 0x500033aabdedb7ef, 0xbffe952fc5000118, 0x89ce5976db7de142], fw [0xff, 0xffffdd554a534d75, 0xd659ebdffaaaa991, 0x108430c71c618e9d], fw [0xff, 0xfffffffffffffe9a, 0x69a6142005555777, 0x77bdf7c924924102]]
def NN : ℕ → ℕ
  | 2 => 1
  | 3 => 25
  | 4 => 157
  | 5 => 754
  | 6 => 2189
  | 7 => 1353
  | 8 => 72
  | 9 => 1
  | _ => 0
def HTl2 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffc5ca22c5]]
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff1808554, 0xe4cbe842e2abf2a2, 0xe0204e19d9d9990a, 0xd80483d7d16b3927, 0xc23ad17bac5811e1, 0xaa6afcc39f352a8f, 0x96df194794924592, 0x91e9b59f886d00b6, 0x81f5777e7721359e, 0x716a8b9163b0e1a0, 0x58ba493a5261cfff, 0x5174c5404e2d3b46, 0x3bd828d3375237db]]
def HTl4 : List ℕ := [fw [0x6b9c2d3768e937ab, 0x5f1162215eba1e64, 0x5e7f42d15e5349c5, 0x5e49952b5daf24ba, 0x5d7bf4835cb531e5, 0x5bc20f9c5b29100e, 0x56c7b01c54c0eb47, 0x53c09faa51c97d13, 0x5179eff2508c3d68, 0x506fa7234fe13134, 0x4d9fcf914be230ee, 0x4a413c3c48b5af8a, 0x488c13a148362c20, 0x47d0029f4696a5b5, 0x45f7b77445c35ccb, 0x454316094368650a, 0x42f9f43641fd901d, 0x40a3bbd03f71ca6f, 0x3d17cda73b05683c, 0x3556218b2ea9a36b, 0x2ab7069925b8d6a1, 0x25b63bf9255029ab, 0x22c19e6a21cd841a, 0x1ef3e50d1ecf773a, 0x1e8df7b21a8ebd7c, 0x1855c29218166e7a, 0x15810c2514ad5489, 0x14a67467130f8302, 0xf8643250d83e113, 0xd3e4c2b0bf13a50, 0xbc2b2d608470408, 0x840bf2b05401eef], fw [0xd2965abed1f91fca, 0xd0e92d89d037b4e6, 0xcd1267c4cc91ef24, 0xc9503f76c61d1f4a, 0xc59082b5c549d660, 0xc496a587c38d4840, 0xc28dc96dc080b693, 0xbe976809bdf8ba09, 0xbdb38821bcfcbf59, 0xb832d648b59a81d9, 0xb48e4f2ab1a0a919, 0xb119af41af6c8e69, 0xaf590a73af01e5f1, 0xac446b16aad7627d, 0xa369e785a2d7982d, 0x9f64696f9e51aa8c, 0x9dda2a0a9d727604, 0x9b9d1fe59ac5bfec, 0x9a732de59977ec8d, 0x9354930d92cdaa28, 0x909656b3906419d9, 0x9058c6308ddf9c0b, 0x8d354eb78bf3b605, 0x8acf2bd1895b96b0, 0x891d288687bf080f, 0x853b995e82c24c00, 0x7f82cb527e9fe9cd, 0x7e3917c87ccce03b, 0x7c5a5f5b7c071ec4, 0x7b849aea7408f188, 0x7391e4546ffa9006, 0x6c3cf4f66bf39a64], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc90118, 0xff844e1afc6f273f, 0xfbfe2150f68f7cca, 0xf2fbee12f17bc459, 0xee1e31c1edec5f47, 0xed9788dfed68bc66, 0xed2f3ba7ed01ea61, 0xe962be11e882c6f6, 0xe47097efe44e323d, 0xdf4746c5df09edf0, 0xdd264db6dc349e32, 0xdc1c04e7db78699e, 0xdb3c7f83da4fface, 0xd6a9875ad5e5b265, 0xd4387165d2ef08d8]]
def HTl5 : List ℕ := [fw [0x14e32e8e14d591e5, 0x14b9a47e14ac78cb, 0x147ff098140fd8f7, 0x13594e8f133806f4, 0x127d09e6127b7b5b, 0x127b565712457e73, 0x124259df12403fa2, 0x121ad0131216a19a, 0x11a9e866116eed02, 0x1011313d0fc1ec85, 0xfaa5c9e0f4f1d0a, 0xed3075c0e662675, 0xd8b1e190cf50bb1, 0xc2787740bd4d906, 0xbced55e0b57373a, 0xb1ca06e0b0fdf8c, 0xae8e8d70adc9588, 0xa888af209493784, 0x8a279ed08773ac1, 0x8568760078bc06e, 0x72a5171070eb660, 0x64f2d290617fe20, 0x5cb8da905c8d998, 0x5b8f6a2053eb0c2, 0x517b283042a902e, 0x3c4fe2e02d102cb, 0x2bf0fda02ae2ad9, 0x25eece0025debf2, 0x23a9a6402330684, 0x22f693d01df8469, 0x1bd243301235299, 0x10d3627002d7ad2], fw [0x2aef3e432ad4eb73, 0x2a78fc0e2a299ae4, 0x2a0c276728de647c, 0x28c274782877520c, 0x27cb7256279562b0, 0x26ffa5fe26af6d3f, 0x2658077926059096, 0x2515def42477b50b, 0x23b1d4b923207108, 0x22d1c94521f96a43, 0x21899ff72178dd8f, 0x215d8f1220f022cd, 0x20a697102087b735, 0x1feb4c561f3e1f82, 0x1f24893b1ef2d205, 0x1edf57531ed68595, 0x1de92f9c1d9407cf, 0x1d8ccec71d4aad3d, 0x1d1145371cf34010, 0x1c7c139c1c70c505, 0x1c6a983d1ba58ef6, 0x1b84680e1b76c27d, 0x1b491bdf1b0ff078, 0x1afb9b881a5c5d67, 0x1a489bc41a404a84, 0x1999055f193698d4, 0x192dac07190defb1, 0x190a71e318af2f6c, 0x17de7013174cc1b9, 0x16c6510b16160e55, 0x15eb5dfa15abaa6f, 0x1555bf7c15158f16], fw [0x3ee9b9e23e336c9e, 0x3e1601693deeb911, 0x3d10c7593c263eaa, 0x3c0793493c05f4fd, 0x3b33a0293b318f6b, 0x3abbff4a3a8206c7, 0x3a22090c38f033f9, 0x38b3053038567421, 0x38269bdd37fb13d5, 0x37e8dcbb37b2db61, 0x374d7342369f6d9c, 0x364ec53d36408126, 0x3613ac8735e89e12, 0x3585606b356be3b8, 0x353a1ed435156374, 0x350511b334f553eb, 0x34938fbe34545ff1, 0x34205c7233742154, 0x3372271e334adf09, 0x32d318af325094d5, 0x321fe22c321c26e1, 0x314725393143d7e0, 0x312cccd8310a5924, 0x3104399930f825cf, 0x309424e12e97ff6a, 0x2e2d149d2e157b90, 0x2e0fc7cb2e03bb45, 0x2dc2b4202db17234, 0x2d8a65e22d3e4ba2, 0x2cf972762cdbadc3, 0x2c8ba4dc2c822670, 0x2ba2dbd52b0350db], fw [0x510cb11650ae9f0f, 0x500356aa4f8ffe53, 0x4f4ad8654eee7759, 0x4edf3e224edb16d4, 0x4e84070c4e53cd44, 0x4e2498bc4dccb1e9, 0x4d7f6be84d4e46a1, 0x4d2604134cf432be, 0x4cf2d2174c776ba4, 0x4c58ee884bcd5768, 0x4bbb78d54b89425a, 0x4b7f2c024b729cdd, 0x4aa459994a95f40f, 0x4a748d044a22fb60, 0x4963c644495417a9, 0x494b0f8a4762509e, 0x471b607a46e067e6, 0x4696a5b5466bc489, 0x45a2918e4580f229, 0x457a016f45563aa1, 0x4502f68344ab95f6, 0x44161bc7440148a2, 0x43e8225843b638d6, 0x43273759430ba301, 0x42bfaff042a9c61b, 0x421cd03b41da22a2, 0x41bac1d341b7681c, 0x4189462e416391a8, 0x4111279140b4ac51, 0x407315f73fea68ba, 0x3fa3d9ac3f71ca6f, 0x3f631cb13eeec167], fw [0x69d5b35669cccc42, 0x692ad1fd690fffd4, 0x68c35099681aa723, 0x67032b5366f194b2, 0x663888546617e8c4, 0x65e56203655a0afa, 0x655134e665096bf2, 0x640597a663d5353a, 0x63a5d16563a10a94, 0x631065016270c21a, 0x61e84da761c53503, 0x616f015a60ca6d12, 0x60b01d4c6058f8ca, 0x6044995e600416cf, 0x5fdc67a35f12cee3, 0x5ed3ecc65ea13c39, 0x5e5d2f735e22240b, 0x5e17b1055dfddf22, 0x5dbfc1f05c2a052e, 0x5be2e2035b72d23f, 0x5b6acd5c5b6a7f75, 0x5accd7685a5b8b39, 0x5a35e17059f2dea6, 0x59bae18a58fba076, 0x57fd27c857ca70ec, 0x57a845dc5727f9ee, 0x5586558c54f7ecd7, 0x54efac4a54d13f71, 0x54b85f0554a99045, 0x54486793543e6fef, 0x5419b10552c37d3b, 0x51823bf2510d5833], fw [0x8338964082e3284b, 0x82b8317382080975, 0x81fb93e281b5e2d2, 0x8167342980a70138, 0x802d9e4b7fa3486a, 0x7f9c00987f83b50d, 0x7f71405f7effa770, 0x7e62f9e57e07f874, 0x7de901fd7dd0bd1d, 0x7da4e8dc7c5bd697, 0x7b6e87397ac6419e, 0x7a918eeb7a4fdf86, 0x7a13463078e4bd58, 0x784f424e77ec6e93, 0x77de57ff7794e3c2, 0x77400d5a773c71ef, 0x768e3c9b7667a3de, 0x764b82df75683dc1, 0x750832ba74e45b19, 0x7481c93b73e4dc46, 0x73c8b94473c48b47, 0x732e6c527255952e, 0x71f3f57171d9e765, 0x7129e5eb7128ff39, 0x7125b3d670a67b5f, 0x704f56dd701337f6, 0x6fe9d24e6fde5e60, 0x6f4fa96a6f0a9afa, 0x6e09cc486cede52c, 0x6cc58bcc6cb87031, 0x6bb550986aa461f4, 0x6a2320536a04e4e3], fw [0x95cee79395cd8241, 0x95a545169534f388, 0x94c0023493f0a204, 0x93738b0193354ebd, 0x931e66ca92fb2c17, 0x92f501c192945679, 0x924463899243428a, 0x923c2b25919dea46, 0x917da5de9178ff94, 0x90eb0e86909e599e, 0x9050e854902a0931, 0x8f48661a8e7d8638, 0x8e3119708e1be07d, 0x8dd0d0028d8bb10b, 0x8d354eb78d1197ae, 0x8cb073c68c0e14f4, 0x8be2d5c68b164d41, 0x8b0c5fce8ad734e0, 0x8ac57bb28ac337f7, 0x8a6e618f8a41c01c, 0x89fb7cf9895803a8, 0x89378eb88927c15f, 0x8920df5588f7d89c, 0x88f513b388bea70b, 0x88009a33879f4d70, 0x87663acf86e4a5ce, 0x85b83728857f4f6a, 0x852e042c851dcad2, 0x84b4309384461bb1, 0x83ed6d9783e038d2, 0x83de61af83aa3d40, 0x83983384835032a3], fw [0xb238b4f3b16e5370, 0xb16a1ab4b15a46d5, 0xb158381bb125e1c5, 0xb12279b8b0ced9eb, 0xaff95a34af849a37, 0xae9e0362ae976f8a, 0xae8f01f6ae2fe6e7, 0xae1c5fc0ae03ec48, 0xaded6774ad72f8dc, 0xacb6e98fab5e8669, 0xaacec796aace4b80, 0xaaa2ceb4aa7db631, 0xaa6d2015aa1524d6, 0xa992a0fca93079f9, 0xa90b83d9a7fa3579, 0xa6f6a88aa6d980b6, 0xa67e1e6ea6715288, 0xa5c8a463a59ee4dd, 0xa597c193a48e6ede, 0xa46382caa434b651, 0xa3cde44ca317ff0b, 0xa2a6ea9da216f79a, 0xa1f3d8b4a16744d1, 0x9f9d53d79dc72dd7, 0x9d6a8fda9d4de18f, 0x9c4c0e039bf9319d, 0x9b4abccc9a44b9f9, 0x992b1114984bb719, 0x9832044797cb0099, 0x97c31b92978233bc, 0x9765987a96cf4e7a, 0x96aa7c5a96840974], fw [0xc230ee82c2303fb0, 0xc21bbcedc1d891ba, 0xc1847039c1456eb5, 0xc1445194c0d7fd90, 0xc097a126c07db726, 0xc03b25e6c0039e5c, 0xbff8deb4bfdb42d5, 0xbf93eb3fbee99646, 0xbee0bf2ebedaf3e7, 0xbea45cc5be1da368, 0xbdc4aef2bdaf0fa0, 0xbd29ea5abcda0937, 0xbc5a78babc0c18d5, 0xbb7e71a4bb767a57, 0xbb75bd27bb72d894, 0xbb4b9457bafb8d2d, 0xbad19395bac5dea1, 0xbab2632aba88ef52, 0xba4f47ecba0fdf2b, 0xb9dadd3ab9ca955e, 0xb98e0a70b8e73685, 0xb8717834b857ae87, 0xb8579264b83aa5ba, 0xb827da21b7dcedb6, 0xb7c64ad6b7b314b5, 0xb6c450ecb694fb03, 0xb6622478b59adbca, 0xb59a81d9b5497042, 0xb525899cb514dc04, 0xb50d1624b4b66226, 0xb3bd9c82b3a75279, 0xb359dec8b2ca1b3b], fw [0xd90813fcd901e12b, 0xd8f1b9f5d8997e00, 0xd81e8714d7b0b134, 0xd7acad5bd767b077, 0xd70fe975d647c187, 0xd5deccadd4a20a1e, 0xd457b906d456e400, 0xd43009dad3f82829, 0xd2b0db0cd235a5ac, 0xd21c0e28d1a99255, 0xd1265f33d0f3e4c0, 0xd09bed29d04af7e1, 0xd02880c4d01bf172, 0xcff68398cff51962, 0xcf6924abcf0db92f, 0xcee9a896ce890008, 0xcdfd8c22cd671f97, 0xccc7fc64cc5fb09e, 0xcbe5d050cbcbac29, 0xcba0469acb807c16, 0xcb31f79ccb0e98e5, 0xcabecb7bca9bf5ee, 0xca978ab2c9c458db, 0xc8c3aecec8351294, 0xc817a488c7d69afe, 0xc6d81ef9c6be1725, 0xc5fd873bc5cd3316, 0xc59dff9dc597e108, 0xc517a95fc4e2d380, 0xc4941deac40a4611, 0xc3890493c29656a1, 0xc24961fac2344839], fw [0xf354a2f1f2d0e4ae, 0xf26c9abbf2235c78, 0xf12001c5f0c8dd43, 0xf0c23a8cf0af78ce, 0xf049fc45ef6cca69, 0xef13d08fee4299a4, 0xec6021a6ebfafafe, 0xebb1049ceba65132, 0xeb180d28eafc7d97, 0xea3a6d2bea2adb89, 0xea269a7be9e196a1, 0xe9c5fd24e9c4928a, 0xe9a999e8e96610ee, 0xe962be11e942099d, 0xe8b42dd7e7da977a, 0xe77cb1b9e6ad345f, 0xe6780e47e5759d51, 0xe531534be482d151, 0xe467559ee41f57cb, 0xe39fcf99e2b96954, 0xe28a9cdbe223cad6, 0xe1f9a157e0fe3bad, 0xe0d817c3e047132c, 0xdfd3278adf689177, 0xdec523b4de5a665b, 0xdd7a947bdd52e931, 0xdcb2d65adc44a6c2, 0xdc33029ddc0e196d, 0xdbe453c2db8f2af1, 0xdb51c9a9da826268, 0xda3467f0d9895c01, 0xd94e82bbd9192e6b], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff7e9867ff27714f, 0xff0a2ea2ff06cc80, 0xfef86d5ffee44c36, 0xfe4bfe87fe335ed7, 0xfe03938afd9e59dd, 0xfd8e9068fd8c0d78, 0xfd05b4e3fcd21cdd, 0xfc52d923fc255f21, 0xfc0e299bfbfe2150, 0xfbc94f10fbb36832, 0xfb43ef9efb252ac8, 0xfb206dd6fb07165c, 0xfaffa06dfada4d18, 0xfac1d9a0fa215a8a, 0xf9e32675f9d3483a, 0xf9d11f26f90ea244, 0xf8ab7174f8323999, 0xf7d1606cf76fb5b6, 0xf73d8d93f71b5d57, 0xf63ed876f60cc505, 0xf5674bf6f5325918, 0xf4e40d87f4db155b, 0xf4d2729cf4a039c8, 0xf466fd1af443990b, 0xf39e88c7f39ceb7a]]
def HTl6 : List ℕ := [fw [0x8514f3f0842372a, 0x7b08975076c5be7, 0x748b9e307393600, 0x7329d7107272a25, 0x702c76106c627f9, 0x6bd1295069ae3f7, 0x6814fc10680da77, 0x66ccddc066038d8, 0x62e0c980608018c, 0x600dda005dcf561, 0x575994704dcefc9, 0x4c4b96c04be81de, 0x4ac5176046022ac, 0x4553da904258aea, 0x3e0dc4403b0c57e, 0x3a1e5b7039e3edf, 0x37a39270318d2f7, 0x30d09a502cfb2f5, 0x2ca8eb40296cbf2, 0x261ccd6025fd541, 0x2430abd02257a10, 0x1f8656001d64794, 0x1c086e301b999ef, 0x196e33e01965353, 0x1939fae016ef0e9, 0x14e0225013c5bf1, 0x1360e7a0122fe5c, 0x12137a50101805e, 0xfa233200f49181, 0xc117e2009eb3cb, 0x65a575003db094, 0x3650fb00300c24], fw [0x116a8554115e9d96, 0x111899db1101bf0e, 0x10f9a99610d1fa6a, 0x10be15fb109a18b9, 0x109568991070d682, 0x10286a8e0ff84f12, 0xfe92f140fe3670f, 0xfc79a610f65a14a, 0xf52cb9c0f3d82ea, 0xefd0bc90ef1dc43, 0xebf32830ebdfeb8, 0xe98cea00e8ef3bb, 0xe8ab6230e852472, 0xe8371480e804354, 0xe5f2a4b0e39a8f3, 0xdd642830dbda22a, 0xda4930c0d8ffd06, 0xd8a087c0d7ad26b, 0xd71b9fb0d39f4dc, 0xd1b48670d19ab01, 0xd0c2b750cd767b2, 0xccb25890c8a51b0, 0xc20eb990bfbb576, 0xbbd1cc60bb29e12, 0xb6b75380afaab74, 0xa9d9b340a4008aa, 0xa3f32ea0a2262b6, 0xa1b543109ddb915, 0x9bd8766095b2f49, 0x94f634e090bf1c3, 0x8d941ea08d39223, 0x89cfa9c086a0cd0], fw [0x1959d065194f06fd, 0x18d4f32d1893285d, 0x1871b7a018701433, 0x1841ce0d17f3ba39, 0x17b3556d179f8d9b, 0x1796d426172452f8, 0x1709936216f1e0cf, 0x16e3733d16de27c7, 0x16d5ab3c16d242ac, 0x16c6510b16b5647d, 0x16a6c2d61699a6b7, 0x1660d79c16607ecb, 0x16434fe815fc488e, 0x15da9b2b15bb1efb, 0x15b06f9415aadde3, 0x15a3d1bb158d0e9a, 0x155cecd6150d2ccb, 0x14f9c68b14d62909, 0x14d1e6a814b06730, 0x14af960b148fe534, 0x1472a80e145f0f6b, 0x145d0e5e14243027, 0x13f86a7713c81284, 0x13bc3d1b13674f50, 0x131ca76412fd0724, 0x12f5e5d912d8181f, 0x12caef9812b93224, 0x12861607126529ea, 0x12341596122ea60d, 0x11e34e7d11da66ad, 0x11a0d8bd117f1f3e, 0x117c2fc6116ccf08], fw [0x215a71392150dcb2, 0x2137dbf62135641c, 0x2109462e20fb5108, 0x20456d771ff9a57f, 0x1fe6d0ca1fe3b94c, 0x1fae8ece1f7721a5, 0x1f5b59e41f48b85b, 0x1f2c8d6b1f1a5c0a, 0x1f0877611edc9ce8, 0x1ec5bb661e448d26, 0x1dfa9c071ddfeadf, 0x1dd5a5391db6ddba, 0x1d8b8fa01d6d6f69, 0x1d4122061d030e56, 0x1ce8e2aa1c9be2ad, 0x1c7e4bb51c776389, 0x1c67d73f1c63437a, 0x1c5de4c11c4609fc, 0x1c358a191c259998, 0x1c19a23b1c182fca, 0x1c0a82071bece804, 0x1be914181baf0feb, 0x1b9e40411b7b171e, 0x1b788cba1b7774a2, 0x1b66d5741b3af660, 0x1b1499111b0be58b, 0x1ae673dc1aa6c8b1, 0x1aa557e21a91a80e, 0x1a7a354c1a6712ad, 0x1a6324211a50f9cc, 0x1a4cd1da1a02ae7c, 0x19f4d9c1198b40c2], fw [0x29890385294a2ade, 0x2945d8522900138d, 0x28b1982c28aa7ac7, 0x2887a266286f8be5, 0x285d222127fc6830, 0x27ee577527e54f74, 0x27b0b34027951b30, 0x2765e20c2748896d, 0x27253c9526bf509a, 0x26b49730267ef548, 0x26658a082656dcde, 0x264e05c6262faa1b, 0x261b58ba25ed9197, 0x25e2bef725c85834, 0x25c33de125717a9f, 0x25561e67254c3384, 0x252df9e025233866, 0x250370f824857f2b, 0x247f3d0824455bfe, 0x24339eac23e94754, 0x23de92bc23d15b8a, 0x23ae61fd23aca807, 0x23a704b923977938, 0x2359d6fe234deac6, 0x2320710822f3b35b, 0x22b51398228c8ee5, 0x2280f8c4223eda2d, 0x22332539221fa9c2, 0x2211a66c2203ccc2, 0x21fd8e3821e26fe5, 0x21c66af021bc8e84, 0x21a282a2216646ec], fw [0x3184b124316b1dbf, 0x315b0ac431335b98, 0x30fa52bd30ee2e78, 0x30c115da30b87d75, 0x30578671301b7b09, 0x2ff3a4912fa25ac4, 0x2f9d5d302f8ff719, 0x2f77a77e2f46fc06, 0x2f1b91b52f1b3c39, 0x2f03cbc62ed67eac, 0x2ec427a52ebce9b2, 0x2eb8687e2eb5150e, 0x2e96454e2e6994e7, 0x2e68cb2e2e40ae3a, 0x2e0c07452dd521f0, 0x2dc1f2552dbd5f82, 0x2d9b554d2d967c69, 0x2d95ef2d2d8e9531, 0x2d8a65e22d642b1c, 0x2d60edd92d55c662, 0x2d51695e2cf04576, 0x2cecd36e2cc59a12, 0x2c84eff72c510a39, 0x2c49ba332c3e9e1a, 0x2c0ebaf92c016482, 0x2bfe4b172bc337f2, 0x2b316a6b2b210ebf, 0x2b1735c12a60ae1b, 0x2a1854a22a0c2767, 0x29fa9c7429e0bb53, 0x29d0ee0029ba0249, 0x29afcf6629a18ed1], fw [0x3827d72e38160eac, 0x3800714337f44ac8, 0x37e5e02e37db28b0, 0x3781416c3742f664, 0x36f58f4936edd52c, 0x36cdb9f136b14d8c, 0x368630bf36851705, 0x36842b743660bee7, 0x35b6129835ae6f6b, 0x35905a72356f2d7d, 0x3563c1b735544fea, 0x3528ce3b350e8347, 0x3501501934c7fd87, 0x3488dd6e3487c569, 0x3470c6ed3460feab, 0x34543c3f34515623, 0x34268622341e8a4d, 0x3419c44033ed6b94, 0x33c57caa33c5465e, 0x33acf15e33aa3b6a, 0x33a8a7fe3374adde, 0x3350b73e33439e55, 0x333b76f433104a14, 0x330d8d3232e8e0e4, 0x32e0c90632ce3c76, 0x32b24f9732945234, 0x327bdf7d325df920, 0x323f4597323597cb, 0x32093c8631ffc701, 0x31f9b7ba31d83c73, 0x31bb6c8131ac4f47, 0x31a10fe4318766ab], fw [0x3e22b19d3de7fd6c, 0x3d9ac9823d91a397, 0x3d87f9283d84882c, 0x3d7634433d72da8c, 0x3d49f4de3d3d695d, 0x3d3c37363d39e89f, 0x3d179f863d002e51, 0x3cf56b723cc4ff8a, 0x3cbc2f6b3cac1d35, 0x3ca6ed883c742c87, 0x3c6d601a3c65e870, 0x3c5387bb3c0701f3, 0x3bc4ff9e3b9d5072, 0x3b656ec13b5fbec1, 0x3b528fd23b2a78fd, 0x3b1b22573ae6fac6, 0x3ac5bf093aa17c58, 0x3a8175723a5cb10e, 0x3a404a6d3a33e84e, 0x3a2dfe083a2db05d, 0x3a2756203a1e21a4, 0x3a165ab23a15b9e4, 0x39de2b2b39d98a2e, 0x39d0957639bb45f1, 0x398954c038f87ff9, 0x38e7a96638c972a1, 0x38bd414038b3d081, 0x38b01a2b38a9b4ec, 0x3882f51d3875fc1f, 0x38734a25385ec18d, 0x385674213845a2a6, 0x38454976383bb8a7], fw [0x45612e0145566c9a, 0x4550efa044c02fc9, 0x449198bb442d7981, 0x44189690440148a2, 0x43fb88a243c91bbf, 0x43c1e29543a04935, 0x439a55634384e225, 0x4368ac874357b589, 0x434c21a142f4fd1f, 0x42bf104142befd32, 0x42be1eee42a9c61b, 0x4277aa15426d7066, 0x426640ea425e3fa2, 0x422cfa9342298eb9, 0x41efa90041e0a14d, 0x418511ae417f7d65, 0x4164fcbf4140ca7d, 0x413a5b7a412c2da4, 0x40ffac7540e82987, 0x40cc80b940867503, 0x406f27c34056fc24, 0x404770563fcf3dcd, 0x3fc10d9e3facdee2, 0x3f72f3563f631cb1, 0x3f40b4f33f3f8440, 0x3f3921823f218e4f, 0x3f189b4e3f111583, 0x3f0d2e533f0bf2e6, 0x3f00dd6b3ef472e5, 0x3ef358a43ee08e5a, 0x3e9ae1c83e6f088a, 0x3e4f46693e3aebb1], fw [0x4cedf97c4ce19eef, 0x4cd8c70e4c0007f2, 0x4bf10d954bec9d33, 0x4bd49c364bbb78d5, 0x4bb993fb4bb91019, 0x4ba234cc4ba167c2, 0x4b8c62c34b5b5c87, 0x4b447a644b2a7802, 0x4b264b064b06c734, 0x4af061bc4adaa7e0, 0x4ad0fd404a26afec, 0x49fbbd9449f7e373, 0x49d22d6849a3be1a, 0x4991116e496d288d, 0x495f0f83493d8c94, 0x48e5173a48e0f802, 0x48d36eac48783dbd, 0x4856aadd4844f97f, 0x4826615347c8ea62, 0x47c2531147b118fb, 0x47a8760547a3dd79, 0x478f4a6c47802112, 0x477b3dd1477818d3, 0x4741e94c4724951a, 0x46f0ed5346d8cf55, 0x46d5d80f46c16251, 0x46952f6d46828db2, 0x463998774631f648, 0x463047d346136b46, 0x45d324ca45bf4913, 0x45b49d50458df50c, 0x45852f724565f58d], fw [0x54a4960a54a02ab1, 0x548e3d105468b2af, 0x545438245434af58, 0x53d23a0853cfece2, 0x53c63d4253b57c1e, 0x53a70be053a5b7a9, 0x5373adeb534e53bd, 0x534aeb8d53183961, 0x531807ee530c6724, 0x52f16f315285f9a8, 0x527e55d25267e142, 0x5256853b52437eaa, 0x522c80a55214e172, 0x51d4104151cb4050, 0x519d89085198f773, 0x51981ad25191fe0d, 0x517523cd515b9509, 0x505aaede50520078, 0x5041d0de502840f2, 0x5021746f50211da8, 0x501e922a4ff37d2f, 0x4fd9f77f4f92aba8, 0x4f7076d44f6d379a, 0x4f5fe3e74ebcc09e, 0x4e8d23904e5b9cb6, 0x4e442e3d4df95268, 0x4de5798c4dc1aa63, 0x4dbedf914db2ca8c, 0x4da320dc4d90450b, 0x4d87b7e84d6422c9, 0x4d321d504d3046b2, 0x4d14de8f4d122d0c], fw [0x5cd20ea25cb59942, 0x5cb5612d5c8ee96c, 0x5c7aeaed5c379491, 0x5c3626ce5c2a052e, 0x5bfbf2e75bef7fff, 0x5be461b65bc8aaf8, 0x5b94ab835b5c9bd3, 0x5b4cc08c5ae2d4e1, 0x5ab513d55aa98364, 0x5a8b20275a63d739, 0x5a3ed05d5a1d2cfb, 0x59ee4c5d59b335c2, 0x59b0e1e7598cb15d, 0x5973ed15591ec3c0, 0x590c88c858e9d9bd, 0x58e2f18558d2e713, 0x58caa3c558a5bbd5, 0x588d485d5881750e, 0x585d7eed582f8124, 0x581cbf6657eb0c6a, 0x57e9ca2a57a2af6a, 0x579d8d5257963453, 0x574bfaf5570d9050, 0x5704f5bd56f28479, 0x56ea8c4f56da1101, 0x569d118356575106, 0x56413e675640232b, 0x563853fe55dc3b81, 0x55d5a70855ae296e, 0x55ac626e55a3d896, 0x559612e555071246, 0x54ec254454d13f71], fw [0x637b703363606e9f, 0x632c02d36311a6a3, 0x62e8f36062d3662c, 0x62d144e062c56649, 0x62b2b8e662b13636, 0x62a22a526291e977, 0x6242027b623c70ca, 0x61f35ab861d64e32, 0x61b1d19f619ac181, 0x61506d0d612fa672, 0x6119a59661126fb6, 0x610c8d456107065d, 0x60eb808d60e11ec1, 0x60b881ae60ac0c33, 0x60a64ea5608984e6, 0x607af796605e9ae7, 0x605b48ba6042a8c7, 0x5fd73e7c5fcde1ff, 0x5f52568a5f031f71, 0x5eeff8025eeee950, 0x5ee025f05ed3ecc6, 0x5ecb8a0d5eb2b5f6, 0x5e7bb0a55e4b84f4, 0x5e30321c5e2d37c9, 0x5e2b90825e2681f6, 0x5e0480a25dff7f9d, 0x5df0ff7c5ddd9c91, 0x5dd0eb005dcca6f4, 0x5dac1f0e5dab0add, 0x5d5fa83c5d5b640b, 0x5d0f5c7c5cfdc66a, 0x5cdd9be45cd4928e], fw [0x6be6f4d56bbd65b8, 0x6b97d6c16b7f7244, 0x6b5d1bd66b5c6b05, 0x6b07518b6ae01a8d, 0x6aa65e616a5d4bd0, 0x6a3e495e6a264c4b, 0x6a0bbec569f22ad2, 0x69e03c2d69d40497, 0x69cc337369cabf7d, 0x69c88b0d69b62015, 0x6991b893697df45b, 0x697d66a7693e3a6e, 0x6935cc4b692416fb, 0x68fa141068efc89d, 0x68e0513168a6ff7d, 0x6897e047685af456, 0x6824320667ea66e9, 0x67e018db67cc13ed, 0x67c1b25167bc4b80, 0x678630fb6721e1fc, 0x670a0a4066f94c4c, 0x66f5121e66f194b2, 0x66d643446687390f, 0x666beedd662f2330, 0x66282f6265d8d914, 0x65c15a0b65897e9c, 0x6548725e652eb02b, 0x650ba0756503b377, 0x64f9541064ebe424, 0x64d91f3c64ad73ae, 0x64812cac646d62e1, 0x63fd2b206398772d], fw [0x744ce6e57449e93b, 0x73f2d465739a20e5, 0x7398659673976b47, 0x734a460b7341ede5, 0x73391777730fba0e, 0x7301d52172c23c97, 0x72b8229e72a1009d, 0x7293b891728ef4c2, 0x7282d547722f1069, 0x71eb952171bebedb, 0x71974476718b9c9b, 0x7172c16a71440e57, 0x7128ff397104ee7f, 0x70f03d9070e561a8, 0x70a67b5f708b1067, 0x707a6d577054eec1, 0x7051c8137034eb12, 0x702c8409702b4ee5, 0x701759626ffd5654, 0x6fe894256faf857d, 0x6f66104b6f5dd759, 0x6f3fd14e6f1e21cc, 0x6f09ca6e6ee6b2d7, 0x6ecf7a096ec1e12b, 0x6e9cc9236de75ad6, 0x6dafd8d06d8d44ad, 0x6d2731f06cfcd0d0, 0x6cbcf1306cb63469, 0x6cabf7556ca2a730, 0x6c66d5b56c66405b, 0x6c61edcf6c49cff4, 0x6c32bffa6c0cf70a], fw [0x7c28b3b57c26eb11, 0x7c050d3c7bb50bb2, 0x7b93d4717b82874d, 0x7b468e6d7b43ecab, 0x7af257947ae46231, 0x7ad55d297ac80ade, 0x7abcb8ad7ab0d57d, 0x7aa54d8779f280c0, 0x79ee208e79dc877b, 0x79dafe9979b2b7e4, 0x79ab4ed4798816a6, 0x797f580f793c4f23, 0x78e295c178c30ee5, 0x788f77a6788b42fa, 0x785f0b9a783db75b, 0x781d659677cc1e6c, 0x77a2d2be779917b9, 0x7794e3c277852b9b, 0x771f32a97702a7c1, 0x76c4bd7b76c0eec9, 0x76bea45676bc639d, 0x76b367f976ad85d2, 0x76729af37650be4c, 0x75ddbe2775c61e01, 0x7589af9575816122, 0x7573bb0375714665, 0x7570d82f757056b0, 0x754777a2753b18a6, 0x75255203750a2f85, 0x74d5826c74c88c68, 0x748acd4674851c6e, 0x7481e5697469a8d5], fw [0x84c42301849ab143, 0x847e8bca8477cc14, 0x844c78f784199084, 0x83f429e483dbc641, 0x83d7ded083ab7876, 0x8380771c83389640, 0x82b6627282ac58e4, 0x829ef32e824c7601, 0x823a0d498228b030, 0x821bf1fa8202755b, 0x81ed565181e64ed6, 0x81d0401881b5e257, 0x8163346f81183a31, 0x80df2bdb80a70138, 0x80a40ea580902bee, 0x8077b8768064cc08, 0x805b642780582961, 0x8047917780411c10, 0x802a411a801e0d36, 0x8018d3367fc832b2, 0x7fc4d8fb7f904204, 0x7f83b50d7f6fd7e2, 0x7f3f77467f26d7c0, 0x7edac1177ec4811a, 0x7eb6dbbf7e5cb25e, 0x7e583d3d7e57a0d4, 0x7e1f0f3d7e0b2a72, 0x7dfb8e767df00046, 0x7dd0ef387dbe2ca4, 0x7cf5d6937cc7dde2, 0x7cacafce7c9bd9da, 0x7c9905437c9032a1], fw [0x8e242c7d8e156d50, 0x8dafad188daf48be, 0x8daea1a18d8ba219, 0x8d5b0e928d20d4f5, 0x8c92a50a8c2b258d, 0x8c14638a8c04b2e5, 0x8be4fb9e8bc7a313, 0x8bad5cad8b822f0b, 0x8b63ad5d8b456ee2, 0x8b25f7978b15f1b3, 0x8adbde5e8a9c368f, 0x8a5880388a4a1cda, 0x8a4830598a3ec55b, 0x8a03c8f989ffadc8, 0x89e74bc089c7f49e, 0x89ac69ef898e3e1d, 0x898150e98975b2d1, 0x897599ed894e0bc5, 0x8940b4e28931b6fb, 0x88f6e68a88cad5a5, 0x889fc509889dabd5, 0x889264e9888cc6ce, 0x88697fc988211c8d, 0x88148d6887d4d48a, 0x87cc6fa7879d54b6, 0x8787796186f2d57c, 0x86ec486e86ccbc68, 0x86a49cb6860db3f6, 0x860a25ed8605b6cf, 0x8601f95985f34771, 0x85b837288556762f, 0x85504c1d85158853], fw [0x9701023196e52365, 0x96d9133f96bf9d71, 0x96993e0c9694cf31, 0x96909ff296886624, 0x966d418d963bde12, 0x96344ede961bb8a7, 0x961b476b95fa9823, 0x95f5676395d4e23b, 0x95734cf195049fd8, 0x94c5a89994ab9235, 0x949f18539498f284, 0x9493ccba94788474, 0x946c617794680cda, 0x94468e6693ef6d03, 0x93e5890093aaa9bc, 0x9398fa389369f906, 0x92de18aa929d7727, 0x929456799204fd7c, 0x91e99f3a91e642a1, 0x91ccbcda91c04104, 0x91a0425291732ffc, 0x9153eb65914d48c4, 0x914b80d0912d4991, 0x9056b0e1904bfdf3, 0x90311dcc9010a3cb, 0x8feeeaea8fecb7ee, 0x8fec647e8fc3ce97, 0x8f879dc28f7fa8dc, 0x8f69e0a48f38b8e9, 0x8f20f8068efcf7ae, 0x8e97f12a8e6d838d, 0x8e487c168e3ef302], fw [0x9ccfe3a49cbce1f3, 0x9cbb77669c8afd39, 0x9c828ee39c70d4ae, 0x9c6c40e99c64a5e8, 0x9c629a7e9c5a6ba3, 0x9c55f9159c4da533, 0x9be9bd0f9bb80d5a, 0x9ba38ee89b918004, 0x9b8abf2d9b820ec3, 0x9b7361999b614422, 0x9b38a97a9b358980, 0x9b1ba5639b15cc65, 0x9b0af6c99b04fc43, 0x9aff1ffe9aec88cb, 0x9ab9a1909ab0b8e2, 0x9aabe62e9aab15a1, 0x9a9c71079a9b12a6, 0x9a9303b89a8c376e, 0x9a8b70b69a752abf, 0x9a3890de9a1c0326, 0x9a17b71d997aeb44, 0x994480939931aa53, 0x9911ba57990afc7e, 0x98f082db98e049fa, 0x98d7f14d98cbf5b9, 0x989c25cc988ad5ad, 0x9878b2479869cad3, 0x980c700097df1d45, 0x97d42c5597b56026, 0x975eb349975b7911, 0x975b5ee8974fa9f4, 0x973c2e7d972e2b27], fw [0xa39f3178a38e64ed, 0xa38619a2a36fdac1, 0xa34a2d2da32c1b91, 0xa32bb890a3272919, 0xa3188113a2f353f9, 0xa2f1c2aaa2b9d94f, 0xa28fcf4da2724b1d, 0xa243474da235848e, 0xa2244d63a1f32571, 0xa1d8ca1ea1c553c2, 0xa1b99ecea1b9267c, 0xa1b20543a1a59fc7, 0xa1a174b2a152ccef, 0xa148f16da1430819, 0xa1310936a11de93d, 0xa0bc1a87a0964e69, 0xa093ead4a08e5923, 0xa082d3e2a07bd453, 0xa0461857a005cbe5, 0x9ff0a80b9fe68bf1, 0x9f93e2709f56234e, 0x9f50785e9f4f773d, 0x9f1a883e9f007733, 0x9eef8a029ebe138c, 0x9ea830d99ea58840, 0x9e951b5f9e8ef0f6, 0x9e882f0e9e6f6bc9, 0x9e64388f9e3d3d47, 0x9e15b46b9dce1ce7, 0x9da5fab99d7db1bb, 0x9d7137789d6f07f1, 0x9d520dd79cd114ea], fw [0xac556b59ac482dc4, 0xabc682c6abb91f30, 0xab99496cab952581, 0xab87de17ab237f69, 0xaaef8ac4aaea9b40, 0xaa88ea14aa740f82, 0xaa42365daa0399e3, 0xa9f34b96a9f2f441, 0xa9d2af61a9c3b144, 0xa99cde99a99200f4, 0xa9811609a9280866, 0xa8feb12ea8f744c9, 0xa8f1b318a8e4d0e9, 0xa89a1822a867f8ee, 0xa83811c1a8355ca7, 0xa82ccecfa7c8cb05, 0xa7af4914a7986438, 0xa779a7d9a6f022fd, 0xa6e8d6bca6d06344, 0xa68103fba6809f02, 0xa65c07faa6322834, 0xa6298575a5fd78f7, 0xa5d94f3aa5ccc288, 0xa5b226aba5a0b331, 0xa54e136ca541eaf4, 0xa540efbea53f4a08, 0xa51d2be8a4f3fe53, 0xa4be9e18a4872a6e, 0xa47e0deca47b9c6d, 0xa4618acca44ab25b, 0xa3db8da5a3cb2342, 0xa3c4e1cfa3b63ef6], fw [0xb1ec67c1b1cb7d2b, 0xb1bc93d9b1aa2345, 0xb1981270b18a8e66, 0xb1864096b17cbb36, 0xb157bbbeb1511297, 0xb0fb78d8b0f4511d, 0xb0f38c8eb0d10cd7, 0xb0b9d52db0ac0c5d, 0xb081f37cb07f8bb1, 0xb061417bb051c704, 0xb0474549b03009df, 0xb023c61eb018cc74, 0xb003486aaff95a34, 0xafe243c4afcc0a10, 0xafbdfef6af58e125, 0xaf3aa65faf3191da, 0xaf2e9b74af0fc9a2, 0xaf00f517aeddea51, 0xaeb98e62aeb3ec3e, 0xaea5d97bae9b87c1, 0xae95e5fcae8f01f6, 0xae729256ae6b9e5c, 0xae5cc7bcae2b5cb7, 0xae1f9cc3ae11dc59, 0xae03ec48adf00e7c, 0xaddbdcdeadcaefc4, 0xadac86b2ad8e3e45, 0xad84a3bcad700a25, 0xad486beaad2b5dbb, 0xace74802acbd4c31, 0xacb505b0acaa75d9, 0xac95c853ac8ded66], fw [0xb8ef8285b8e73685, 0xb8e4f516b8e2337e, 0xb8bc4f57b899e407, 0xb8816445b87a9ec6, 0xb879f7a9b855c419, 0xb83bbba0b835f067, 0xb7f9c3bab7dd30e7, 0xb7dcedb6b7cb89a9, 0xb79c8841b770446b, 0xb76103d3b71fec6c, 0xb70c2dbbb6ea1a64, 0xb6e593ffb6dc4fcc, 0xb6b536bbb668a57f, 0xb5f14d9fb5d4381b, 0xb5d3641ab5993b9c, 0xb58bac7eb5458032, 0xb50d1624b4f2b609, 0xb4b57939b4acabef, 0xb4a6fb81b4934aa6, 0xb486050cb41cb594, 0xb410f7a0b4033e1f, 0xb3de627ab3c54d7d, 0xb3b4fec6b3b338d9, 0xb39cb2b2b330b4ff, 0xb3302d26b32bd5fd, 0xb3143707b3099469, 0xb2ec7295b2dfe370, 0xb2ca1b3bb2c236a5, 0xb2a10ce7b285addf, 0xb27c47ebb25fc102, 0xb258bbf1b251c5d7, 0xb23a6894b1f68b8f], fw [0xbf2991c3bf14682e, 0xbefca1a0bef96e20, 0xbef48ce4beee6ebf, 0xbead9629be98e3d8, 0xbe92d1d2be8805b7, 0xbe6f9ef0be68d17f, 0xbe5eee66be2138e3, 0xbe0924b4bde43212, 0xbdd87bffbdd79829, 0xbdce2b30bd8d859b, 0xbd7185b0bd48f1c3, 0xbd2bebdabd23649a, 0xbd209cf5bd0b01c1, 0xbd062bfebd02b4d4, 0xbcf85c4cbcba624d, 0xbc5864a0bc3e8604, 0xbc16d6d8bc1004e1, 0xbc0fff62bbf686f0, 0xbbf25ccabbda0150, 0xbb8d7b88bb64b7b8, 0xbb5c03dcbb506aaa, 0xbb27d636bafb8d2d, 0xbaebe856bacc484c, 0xbaa508b6baa198d3, 0xba803544ba7fd989, 0xba55b7ccba077d0c, 0xb9fc3828b9e32aa3, 0xb9dcb484b9daf1a8, 0xb9d21478b9a49b39, 0xb99be3beb992522f, 0xb9915584b91f5b8a, 0xb90fce55b8efa6a7], fw [0xc4838dd4c4750f08, 0xc4512793c446a95e, 0xc43c528dc4173eaa, 0xc3ff36f6c3db9b3b, 0xc3d2692bc3c31d6b, 0xc3a0bc80c39c9147, 0xc3974bc1c3686cea, 0xc366ba5bc351d423, 0xc3356772c301ca45, 0xc2ebec0ac2d7c608, 0xc2bea3f0c2aeb50d, 0xc2ae4fa5c29de582, 0xc29656a1c27fe004, 0xc27e0a6ac25a27b3, 0xc2344839c231801f, 0xc230ee82c2237218, 0xc1d90a89c19be1a1, 0xc1983fdec1762295, 0xc1602539c155e06e, 0xc1432f9dc1403412, 0xc11d2555c0f3dd25, 0xc0f120f1c0eac3f7, 0xc0db5bdbc0a37356, 0xc00b499ebffcbd75, 0xbff5a158bff1e6db, 0xbfef32e3bfe73f16, 0xbfe2ac50bfe08444, 0xbfdd75b9bfbebeab, 0xbfb79080bfa5c4e5, 0xbf6cdf0abf6a6e5b, 0xbf4334a7bf402842, 0xbf37b77fbf2b93a0], fw [0xcb464a04cb32cee2, 0xcb1f76c3caff5d5c, 0xcafd5834cadc2b0a, 0xcab90a24caad3b5e, 0xca55a479ca3a0469, 0xca2fad5bca0edf6b, 0xca064240c9c10399, 0xc9ae6bddc99e0129, 0xc99a0eddc9950266, 0xc97e5d08c966437f, 0xc95a7e68c94cf512, 0xc94b52b9c91cb687, 0xc91c82d4c9178b03, 0xc8f87669c8e8686e, 0xc8b0057fc8aa8671, 0xc8a286c4c890749b, 0xc87d9d9dc84270c8, 0xc8359ba7c81d63df, 0xc7eafd90c7e5e4c9, 0xc7cd7c7fc7ae5059, 0xc7900173c73ac997, 0xc708c128c6a76160, 0xc69c7a98c68b8b21, 0xc65c51a4c6539b02, 0xc63f19c7c6090747, 0xc5e74fbcc5d97f43, 0xc5ca7606c584f798, 0xc57388e9c57055d9, 0xc5609796c5479776, 0xc53df92ac50b1f21, 0xc5077233c4f9d5f2, 0xc4be489bc48ea5ec], fw [0xd1fda9e4d1f11749, 0xd1dbea5ed1d6e413, 0xd18ff9ffd151f703, 0xd0e7406ad0d87f1d, 0xd0cfb686d09f3751, 0xd0981890d092928f, 0xd07d2830d05afde7, 0xd049e4d9d04218af, 0xd0366a27d02a1b17, 0xd0132b76d0093a9e, 0xcfe60a17cfdde996, 0xcfd87a0dcfaaa3dd, 0xcfa7ee04cf997776, 0xcf8952b1cf5b5518, 0xcf364704cf21653c, 0xcf051587cea3eec9, 0xce984e94ce7e112f, 0xce745a8bce59328d, 0xce3b30c9ce218a1e, 0xce18a40cce0f8e32, 0xcdf944a6cdf85dce, 0xcdb6df20cda9cd18, 0xcd9df543cd93ea65, 0xcd852f57cd5b2555, 0xcd4843a3cd394421, 0xcd334dcbcd1c6bf4, 0xcd16bea0ccbe7b79, 0xccb9e506cc1cb92c, 0xcbf695bccbdd99a5, 0xcbb9c152cb83654f, 0xcb6ef123cb6cb8d4, 0xcb5b15cbcb57526f], fw [0xd9d0fd2ad9ce64e0, 0xd9caf934d9a708fc, 0xd9613c04d9132af2, 0xd8fc1a48d8fa66aa, 0xd8dccda8d8d68faa, 0xd8c072cbd8aeb944, 0xd89645ccd85f019c, 0xd82c356ad813c1f2, 0xd80b5c04d8068013, 0xd7cdbaf1d7abc7b6, 0xd79f31c2d77e7c23, 0xd77e5663d76bf133, 0xd7641eeed71cade8, 0xd707893ad6e30e70, 0xd6940ceed66cf1c8, 0xd6649f74d6608a96, 0xd608afb4d5e2546c, 0xd5a36bced58e409e, 0xd5804ab9d5666642, 0xd53466f7d51e9019, 0xd5100fb5d50b4451, 0xd4eda7a4d4e7ff4b, 0xd4de9cfcd48d8bdb, 0xd4837819d4695e41, 0xd4650c1dd40b6e0b, 0xd3a3ac8ad379898d, 0xd3786f31d340a460, 0xd32ad32cd3273a66, 0xd2c8a3c9d27188dc, 0xd254ce66d24735a1, 0xd242bc63d230b988, 0xd21cbd8ad21af9b7], fw [0xe1cac066e1c87c10, 0xe1c2ea5fe1befba3, 0xe19979eae18bf61c, 0xe1808cc3e178fe40, 0xe1305f69e0fe4925, 0xe0f7ad7ee0f47dfc, 0xe0e35fc2e0d8214d, 0xe0d6e6a2e0b45b7c, 0xe0953076e07c083e, 0xe078c723e0785f3a, 0xe071fa22e06cd194, 0xe0403432e02f5567, 0xe0283cf1dfb91e47, 0xdfa33a2adf79d08b, 0xdf5ace19df34f5c7, 0xdef8dcdbdee178b6, 0xdee0702dded1749b, 0xdebee54adea9b882, 0xde95458fde747d50, 0xde614042de54e7e9, 0xde2946ccddfb832e, 0xddd4ea71dd7b56a2, 0xdd576495dd542efc, 0xdd3298a3dd0ffbe5, 0xdcec3390dcce7aef, 0xdc75794ddbb5b51c, 0xdba4d0b8db8922b1, 0xdb8181dfdb4a1dab, 0xdb1ac310db1531f1, 0xdb15315fdafda96f, 0xdab965b4da6c1c01, 0xda39e968da15d8cb], fw [0xe9de475ee9ddb5eb, 0xe9d9eb61e9d6e14a, 0xe9c4c2f3e9a76ecc, 0xe99f47a4e98ec449, 0xe958da1ae8f283c6, 0xe8e6c93de8d47abc, 0xe8affcece87c6c01, 0xe8764232e8459a53, 0xe834c188e82d7912, 0xe81447cbe7f6e261, 0xe7c4b0cee76abf5b, 0xe74efa11e71b73d5, 0xe70f10a0e6ec2004, 0xe69131a8e66c7a76, 0xe659bb5ee639ba99, 0xe5eaa292e5ce7d68, 0xe5b59cc5e58cfea4, 0xe57355dae54908c4, 0xe5445218e5431931, 0xe502b858e4ea35d6, 0xe4cb3428e4c939f2, 0xe4b95306e47fcda5, 0xe4627b8ee3eda8e0, 0xe3c39daee3a7a7a9, 0xe37339b5e3579ec2, 0xe31aa412e2e9d304, 0xe2ba33a5e28b3903, 0xe289289be26c6ba5, 0xe2456e39e240d568, 0xe237afcbe23287ea, 0xe228b966e2189608, 0xe204d2fce2030fdb], fw [0xf12001c5f118ad49, 0xf0c8dd43f0c89c2f, 0xf0c1b178f0aa53c2, 0xf0a4d54bf098aa11, 0xf09810a4f05ab983, 0xf05335f3f0494304, 0xf039f6dbf0358178, 0xf02bed9eefdf96b1, 0xefc8403fefc1d242, 0xefb7192cefb2fd9e, 0xefac842fefa53899, 0xef8949a5ef755ffb, 0xeea49b61ee60e13c, 0xee33c2f2edc7d250, 0xedc3e199ed993a21, 0xed7789e9ed48f0e5, 0xed3df133ed2daa4f, 0xed257dbbeceec4de, 0xecdfc6c1ecc3565a, 0xec6aeb3eec4b0eee, 0xec2e69b1ec268ac2, 0xec164a3eec13121e, 0xebe86764ebd8e858, 0xebc71711ebade296, 0xeba8e6adeba0d430, 0xeb9b049beb991c31, 0xeb72465feb396015, 0xeb30f281eb1e5056, 0xeb1b0fefeb11facf, 0xeb05661deaa6fe7f, 0xea6cd911ea6a5e68, 0xea63fc5dea4746cd], fw [0xf77c2e27f77c1bb8, 0xf7738420f767cf2c, 0xf74aee44f7496b94, 0xf7119adbf6f9a462, 0xf6f13877f6d4a628, 0xf6d26712f6d11443, 0xf6b47ff4f6819e9c, 0xf67b66f5f6737e4e, 0xf66c85e9f6451deb, 0xf642dd32f62ffafb, 0xf62acccef5f95dc3, 0xf5ebdd0cf5eacccb, 0xf5ea5e95f5943d31, 0xf583b5ebf574261d, 0xf56d2e9bf55447d9, 0xf53e536bf52e4f72, 0xf503b5e2f4abcb98, 0xf4657127f43a0d52, 0xf3d2d3d1f3cfbd26, 0xf3c3cc71f37b5b87, 0xf36f4760f36f11b7, 0xf36815f2f367fa52, 0xf3664177f303de59, 0xf2d1eee3f2bed8a2, 0xf2a9fe0cf29fc6c0, 0xf279a661f27444f0, 0xf1f49290f1da61e0, 0xf1ca28cbf1c65527, 0xf195fbc8f1957257, 0xf169c3f6f168a294, 0xf1551225f154b16b, 0xf13d7472f1217c9e], fw [0xfed638c4fed1c3a3, 0xfec47a27febdad78, 0xfe4a759efe496abf, 0xfde75a60fde6421f, 0xfdd177adfdaabcf2, 0xfd993666fd92f63d, 0xfd665087fd5bcd35, 0xfd3f34dbfd128ba9, 0xfcf70725fcef4671, 0xfcadd6b3fca23a1b, 0xfc906345fc7d3360, 0xfc52d923fc1e6659, 0xfbf608b0fbf4e031, 0xfbe8ed3dfbac0e3e, 0xfb8b86d1fb82afb9, 0xfb6b4ebcfb5de897, 0xfb464194fb3330e7, 0xfb2a62e9fb0ee2e3, 0xfaf65797fae0d194, 0xfac1d9a0fab44d52, 0xfaae4af6fa9d49f4, 0xfa72faeafa541f09, 0xfa3cb452fa30253c, 0xfa1a1084fa019d0c, 0xf9fb7e2ff9cc95ee, 0xf98bf7bdf97a6a18, 0xf978fa55f90a8902, 0xf8f4638bf8cb0ab8, 0xf88a25cef8787137, 0xf86d921cf84e65b0, 0xf8129e1ff7f12275, 0xf7d18eb6f79418c0], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffe320b, 0xffdb2d57ffcdd66a, 0xffb8fdacff8361af, 0xff7ddb56ff6897ae, 0xff306225ff23c4bd, 0xff189845fef6c1a0, 0xfef3c137fed67ebc]]
def HTl7 : List ℕ := [fw [0xdb55ee80da5a2a3, 0xd4f74620d3b6672, 0xd225e730d19149f, 0xd0c2b750ceaeb4d, 0xbfbb5760bfa6e3e, 0xbbf82200b46b505, 0xb36c4080b2001bf, 0xad65b720a609a91, 0x9e510d709d62cc8, 0x9b569aa097735f1, 0x973d23f09537a75, 0x926920808f8b11b, 0x8f14e6508bf63cc, 0x89b0906085bb1e2, 0x7d8b073078bcdec, 0x776621b075deea3, 0x713fee406fb4aab, 0x66dbdcb0666da99, 0x651c3bd05d8a271, 0x5a3deae058cd512, 0x564948a0560ab3f, 0x54d46ca053dff94, 0x46f1ac70469c288, 0x43b4e5e03d7b88c, 0x3d1ec8003b4fe13, 0x38e73d1030beff7, 0x2f15b25026ed74b, 0x2541a42020d7d82, 0x1ba008101697198, 0x11784f800f7e35b, 0xb32a020028c777, 0x3dedb00034c9e], fw [0x1b21d2561b1f1605, 0x1b1499111ad911bc, 0x1abe21611aa38197, 0x1a6471181a1654d5, 0x197c11f21959d065, 0x192625381893285d, 0x181dabc0180512f3, 0x1792365217809314, 0x1777a5c317730692, 0x16d1216016b77bb0, 0x169f85371685c304, 0x16677663165a60c9, 0x165355421639e665, 0x16332db91629fbf2, 0x162132d61608ce59, 0x15b0a9df1572935e, 0x14951ada145f0f6b, 0x1452ed5914400639, 0x1434ff0d14243027, 0x14224c4813fea71c, 0x13a50991130df6c7, 0x1248cbde123cca90, 0x1224f934121a25c5, 0x11b2f16311984e9a, 0x1112a8c1110d1710, 0x110b4ed110fa9240, 0x102c12c00fe3670f, 0xfd94c040fbc26d3, 0xfa9bff90f8744f5, 0xf5b937b0ef6bef6, 0xee99cd30ed90fa1, 0xed692310e8ef3bb], fw [0x257051ea256153cd, 0x255b44862548c881, 0x2543069624f9cb11, 0x24c83e762484e32c, 0x245cb26523f5f849, 0x23eacb6a23c5ab38, 0x238f45f522ad324f, 0x228d3e89228cb130, 0x225b1df1223eda2d, 0x22380b7822332539, 0x2216a1da22124f4e, 0x220e00cd21e00535, 0x21bc8e8421a3f464, 0x218bfdeb2146d97d, 0x2121708a21097a11, 0x208128e22072b537, 0x204f7a161ffb3587, 0x1ff70fc61ff2b1ac, 0x1fd5ecf41fa1d378, 0x1f505e6f1f24eb2f, 0x1ee457861e5b666f, 0x1e2a941b1e20d052, 0x1e030a2e1dfec287, 0x1dfa6f7b1deec812, 0x1d90601b1d77eba1, 0x1d417eb31d069e79, 0x1cd2b13c1c84c74e, 0x1c841a9f1c688495, 0x1c63437a1c024374, 0x1bece8041be70af4, 0x1baf0feb1b64871a, 0x1b4009871b329415], fw [0x306fd2e83067d4c7, 0x30531bc22fe8e077, 0x2faf50162f7b0347, 0x2f52a14f2f257ad7, 0x2ebd576a2e8ae352, 0x2e6994e72e3ba479, 0x2df779142dd2c1dd, 0x2dcdc7152dc1f255, 0x2d6a8cbf2d4c4452, 0x2d2a3b752d0968d7, 0x2cd9fe7a2cb20c45, 0x2c84eff72c7d4882, 0x2c751efa2c49ba97, 0x2c0164822b321172, 0x2adf297f2ad5b382, 0x2ac5de0f2ac265a8, 0x2ac24f4b2aafc769, 0x2a6ac3482a65d229, 0x2a3fe1ce29fa9c74, 0x29a97c6429a18ed1, 0x2990b56e29890385, 0x2981b751294a293b, 0x292be0ce28c32706, 0x28c01b8d28b1982c, 0x2844b4f32842db6c, 0x28421def283e17b1, 0x28055c5827ebd23a, 0x27b7876127804ffe, 0x2729baa526d329eb, 0x26ca9d9a26b252c2, 0x2656dcde2656169c, 0x25c58a7025ba751e], fw [0x3af6c8663aa7d740, 0x3a69aff23a57b2bb, 0x3a54c25f3a236559, 0x3a1e21a439dd4741, 0x39c214fe3998f7b5, 0x398a1686398954c0, 0x39761e8838cb00f4, 0x381e6898380edda2, 0x37f9ded737e46aa7, 0x379e84f93769c136, 0x375d156e371c011f, 0x36e73d5c36547024, 0x363fbc9236332c53, 0x361b35da35eb57c7, 0x35d6116c35789431, 0x3577dd693556cb29, 0x3540a38334e4e08e, 0x3492ef4b34737f46, 0x34504e1633f11357, 0x33b3fc7b33aa3b6a, 0x337304d3336e8d55, 0x33685d09332f5420, 0x332707ea3320f359, 0x32acd0463289a76a, 0x3281bd42327bdf7d, 0x3235051f3230bfcc, 0x321ae07d32044e4f, 0x31b277003195d668, 0x318b16c43113ff3d, 0x310ab38f30fc4e4a, 0x30f44e2a30c6eabb, 0x30be7aab307642e3], fw [0x475fc2c4473b24bf, 0x4730e1b04713dfc2, 0x46d5d80f46828db2, 0x46720b60465ec01e, 0x45fd1fd445f34702, 0x45e674e845d1347e, 0x45a77b634588e309, 0x4532959d4518bfee, 0x44c02fc9442aa3e3, 0x436d8910430f4ba4, 0x42f7552b42ea60a8, 0x42ddbed542b230bd, 0x42a9f21741efa900, 0x41dcbc5041be6615, 0x41a4965540d1e2ea, 0x406f27c3404c980e, 0x4043d6423fbac382, 0x3f793dc43f65c6bb, 0x3f519d973f49ccd0, 0x3f3b54d33f23a566, 0x3f1fcb9e3efe6d44, 0x3e898e933e71f5b9, 0x3e0ba2ef3df45dc0, 0x3df01e8e3d96820c, 0x3d84882c3d526234, 0x3d1350393ccd4a12, 0x3c0701f33bf3bfe6, 0x3bdb79e23bd6a4d9, 0x3baaf35f3b9d5072, 0x3b9a5ffe3b666ab7, 0x3b656ec13b5835db, 0x3b2fc5da3b286f85], fw [0x53d831d6535a0088, 0x5355adfc534e88ce, 0x53112e3d52e54073, 0x524d4bd051d9e6bb, 0x51af1d5651734c5e, 0x516150aa513d9eca, 0x513a7afb50f40f71, 0x50520078503a2b4e, 0x5021746f50211da8, 0x50211aa24f998561, 0x4f071a754ec4dcef, 0x4e6a60c94e4f1c0e, 0x4e4667854db2ca8c, 0x4d8eb9d24d4373e6, 0x4d3046b24ccca362, 0x4c2dbce84c16f2d1, 0x4c07cbbb4bf8f925, 0x4bf8dd654be4b05d, 0x4be0e2a44bd49c36, 0x4b8923a84b7315ff, 0x4a620f574a44c5fa, 0x4a26afec4a13aa86, 0x49f7e37349a7e3a7, 0x4991116e498e73d8, 0x498e13d149869c23, 0x497d1cd34978e617, 0x496603284922f5f8, 0x48f00bae48ebb922, 0x489d115f488e140e, 0x48853e0047ffc8ed, 0x47be8c0f47a8e89d, 0x479c9bff477d4513], fw [0x5d164a9f5d14a6b5, 0x5cea0dc75c9b960a, 0x5c8f00dc5c814996, 0x5c51fe055c1a0d57, 0x5c1912305be82779, 0x5b99cddc5b8f29fe, 0x5b6c321c5b11b9f6, 0x5ab965f45a85fe15, 0x5a7f1b3f5a735a03, 0x5a4671395a3be3c2, 0x5a037a3b59f684f7, 0x5909dc3958d51876, 0x58ba205558a5bbd5, 0x58a3b578589cdfbf, 0x588d485d5835e2c7, 0x581d07a9581cbf66, 0x58179a5a57cdb7fe, 0x57c2f05257b726f2, 0x57963453576f9e56, 0x572c8fb35722c8bd, 0x5701306156da1101, 0x5698fdcd55bee377, 0x55a944ee55a1098a, 0x554f602155312831, 0x55150e4d55071246, 0x54b0d8b254a730e9, 0x549aab605499bcd1, 0x547314d7545c0b76, 0x545399ff544d0d59, 0x54417e26543622d8, 0x54104dcc53fca425, 0x53f090fd53dc8462], fw [0x696b202d695e52b6, 0x69229c8269024cc6, 0x68c1900c68a6ff7d, 0x686bbc51686769c5, 0x6861d814681a52ac, 0x67c1ceb667989d09, 0x6797ced26769401f, 0x673e76b9672601e2, 0x6706860b6702a4d7, 0x66ca656966bbf2df, 0x668402316631c0bf, 0x65eb580d65d7d718, 0x65c26cfc65b29a7c, 0x658d454964f95410, 0x64ad678f64873fff, 0x64644dbd644be940, 0x6424cc376348964e, 0x62ba30b262b13636, 0x624d06d26242027b, 0x623c70ca6237acd8, 0x61d6b8e461506d0d, 0x611358e460fcf64f, 0x60eb808d6066dc7b, 0x600187015f93a99d, 0x5f897e2e5f7f0327, 0x5f3ed54e5f1125c3, 0x5f0858cf5e9f7ec3, 0x5e7c1ec65e3e5adb, 0x5e3b01825decdae0, 0x5db8c46d5db87da8, 0x5dac1f0e5d386e41, 0x5d2dd9f85d27cce9], fw [0x7525520374df008e, 0x7490bef0748bb793, 0x7422e18c73345951, 0x732deb0073261bff, 0x72ca397172be1a31, 0x72af3d64729746eb, 0x728c3cff7252227d, 0x72324afd72306132, 0x7227351f72218ad4, 0x72127a967208c61f, 0x71b073d2718ff6bc, 0x71834c85712acdf9, 0x7112b77870ec6e7d, 0x70e0e95470c875dc, 0x70c44fcc705080f9, 0x7041cbf2702c8409, 0x6fdfe6d86fdba935, 0x6f702d016f1e21cc, 0x6f1536046f05b87b, 0x6ee136226ed78856, 0x6e9294fd6e64f750, 0x6e4999506e450e86, 0x6e11e7796e00b34a, 0x6de50e746d90104e, 0x6d75481f6d2b2c32, 0x6cf253f46cabf755, 0x6c79368b6c61edcf, 0x6c095c4f6c025d4f, 0x6baccaa56b97d6c1, 0x6b84999a6b5eda3d, 0x6b4b01d36a86198a, 0x6a3e495e69f84ccb], fw [0x81183a3180ff00dd, 0x80da5dfb8094fe53, 0x8077b876806bb081, 0x7fee122c7fa658c2, 0x7f97a3cc7f7d1f4c, 0x7f0cd42e7e91f264, 0x7e4fd6f07e06ed4a, 0x7dea53897dd5725c, 0x7db0967b7daa92e5, 0x7d9dc6887d8cc3d1, 0x7d280f0b7d274df2, 0x7cb228a47ca98a9b, 0x7ca852a77c91741a, 0x7c7a735e7c050d3c, 0x7bf155557bd2ec24, 0x7bcdaea87b95bdfa, 0x7b8a42867b57c90b, 0x7af136f47abfa870, 0x7aa54d877a8e4a57, 0x7a65f45e79f280c0, 0x79d2707d79aac151, 0x798816a6796ccf8f, 0x791963b078dee3a1, 0x78a20021787b8f34, 0x774968a17713170e, 0x76fc51c976d0d370, 0x76cfa0e876cc00bf, 0x76bc639d76b7aa6f, 0x76b5375176728601, 0x76651283764a5ec2, 0x761f30d975de6c17, 0x7547dba275438916], fw [0x8cfd5d398cca317d, 0x8cb63c5f8ca8d808, 0x8ca130848c9e1eb4, 0x8c9db1138c956dba, 0x8c10788d8be4fb9e, 0x8bc87f8f8bb272fb, 0x8b68dc2e8b3db791, 0x8b2553148ab1dc1d, 0x8a6998008a5d925f, 0x8a5684638a19bfc0, 0x89e7142689d0dfc0, 0x8988f14e8985a9ec, 0x896ad4cb894ad824, 0x894a7d0188cad5a5, 0x88a9cdf98894b360, 0x88750a368871dd4b, 0x885b00a488052fe5, 0x87eb1fc787d7e428, 0x8766ec12875b7948, 0x8755e13186e55377, 0x86e4683886a1b285, 0x869c20d4868b79d0, 0x8676bb3a8627858e, 0x85f4376085d65b41, 0x8556762f855387bb, 0x843a9d20842587f2, 0x83d7ded08385765d, 0x835e607f82e85db1, 0x828378f0827cabdf, 0x823a0d4981e9f1e0, 0x81b5e257816cde41, 0x816a22d181464512], fw [0x9cc7f8489c7cab94, 0x9c7bc9da9c629a7e, 0x9bf624019bde0d80, 0x9b93fca09b68d4ea, 0x9b05f3299a3b8309, 0x9a0963c699dbb3dd, 0x99aec44a99ac8c2a, 0x99a2de5e998bd461, 0x9983fd0a99652794, 0x992f22a7990b11ed, 0x98e22ff398cbf5b9, 0x98b2e5f598ac9ecd, 0x989903fe97bb75a8, 0x971f13b7962a3045, 0x9611cbc895a7ac6b, 0x958f47ee956bfed1, 0x9544bbb994c1cf5c, 0x94b96157948bbab5, 0x947ae78d93ef6d03, 0x938ec2a4937dd1d6, 0x932c7d0c925e036e, 0x9239cad4922fa70c, 0x91732ffc912d7b8f, 0x90d69fe3906bdc8a, 0x903986bd8fcb9029, 0x8fbe301c8faf31ff, 0x8fa8c7938f670195, 0x8f6102318f6095b4, 0x8f5296078f42a068, 0x8f38b8e98f01aefa, 0x8e2c03098db2a27e, 0x8d8ce7b78d36814a], fw [0xa73ceafba719bf5a, 0xa6e4e768a6d06344, 0xa68ddcaaa678fdae, 0xa6686535a65cb2ba, 0xa65ab541a64cd46d, 0xa5bc8cfca5b173c6, 0xa57e5dd7a547ec58, 0xa4e7cd62a4e37ad6, 0xa4e1be1ba4c62490, 0xa45b94e2a3cea8a7, 0xa34c24cda33d162a, 0xa2d4a457a29f265d, 0xa2963bf8a2902840, 0xa278277fa21c77b6, 0xa1f01225a1be850d, 0xa19af6f0a1830077, 0xa15c2b7aa14af1a3, 0xa13ddc09a12302be, 0xa1039708a0b19eb8, 0xa06c8420a058bd61, 0xa0587785a03a6a3c, 0xa01b59de9ff0a80b, 0x9fd5f3ab9fa0528e, 0x9f93e2709f794a99, 0x9f69e7dd9f56234e, 0x9f15ea259f14773c, 0x9efebdb89ef8cfef, 0x9ebe138c9eb03cf7, 0x9e9e19919e83aa6c, 0x9df172079de1e004, 0x9ddfabc19d4a7c22, 0x9d2b75719cfda105], fw [0xb260f22bb22c07ab, 0xb1d9b411b1d42260, 0xb1c7428eb1981270, 0xb157b6eab140ae4a, 0xb10f4600b10cd001, 0xb0f32994b0d10cd7, 0xb09ef29db003a2ca, 0xafc245e3afb1aa99, 0xaf750f70af464a82, 0xaee2546baede99b9, 0xae9fa86cae38bfc4, 0xae03ec48adff1585, 0xadee7ba0addb4430, 0xadcaefc4adbe5a96, 0xada6df0aada269e9, 0xad81f035ad57d76c, 0xad486beaad3aed53, 0xad00ef62ace74802, 0xac8175c2ac20c361, 0xabea54b8abd4ef40, 0xabc992c5ab914715, 0xab30d775ab13f438, 0xaab96834aaa103b7, 0xaa751d45aa5740d3, 0xaa20423caa0b4cbe, 0xa9b6a3b2a9ab80ec, 0xa99ec15ba95c285d, 0xa95182dba9280866, 0xa90830e6a903de5a, 0xa8d24352a8ce5414, 0xa8a70cfea886cc47, 0xa8438ca5a7e2127a], fw [0xbd45ff30bcdb16fb, 0xbcc44c9ebc7648e4, 0xbc6a233dbc3e8604, 0xbc32328fbc16d6d8, 0xbbdfa248bbc43012, 0xbbb86306bba1f5eb, 0xbb5d1e6ebb4cc974, 0xbaf77c7bbaa67622, 0xba9a79e7ba362494, 0xb9eebe8fb9cb126d, 0xb99d95a9b98e1cba, 0xb96073d4b9488e93, 0xb9259bacb8f1d310, 0xb8ef8285b8cd820b, 0xb8c93471b8c67431, 0xb879f7a9b86ea9fe, 0xb85de096b849bfb9, 0xb811cf0bb7ed6816, 0xb7e5dd36b7c25d5e, 0xb7bc62c9b7958785, 0xb77d2308b76ae43c, 0xb760c3c2b6bdbdeb, 0xb6a4f2fbb6096f89, 0xb52d3385b4e7af74, 0xb4dab259b4bf5621, 0xb4934aa6b489f1d7, 0xb474e71ab3d5d52d, 0xb3c579b2b37eb744, 0xb37c8ce4b366ae06, 0xb3300559b32656ac, 0xb2dfe370b2ad817f, 0xb2a768a4b29b02a1], fw [0xcc298e4dcbf3b162, 0xcb33e9bbcaf97767, 0xcabd8e45caa015e9, 0xca7fb62cca7eccf0, 0xc9e884b5c981e386, 0xc9789031c9699214, 0xc883f817c850e120, 0xc84270c8c82b9d06, 0xc82a76a6c81d63df, 0xc7f6cb79c7eddc38, 0xc7bf3d48c77a65dc, 0xc760a1b8c73e271a, 0xc5effc50c5ca7606, 0xc5924654c584f798, 0xc539ffe7c3974bc1, 0xc36499d8c357453b, 0xc32fb5acc3221b75, 0xc31dc396c2e2fdd6, 0xc2d7c608c25a27b3, 0xc24737f4c22d3dfd, 0xc1cf98ccc1c3cec5, 0xc144bc94c0c0fae8, 0xc0a59c8ec0a540d3, 0xbfed53f6bfe06e23, 0xbfbed5c9bf744070, 0xbf5710bdbf37b77f, 0xbf35e614bf14682e, 0xbf0b90c3bf096bbe, 0xbeb5d362beb40d50, 0xbe2ed2cfbe14a05e, 0xbdcc7806bd8f943a, 0xbd86604fbd4ce825], fw [0xd958bf56d9069673, 0xd8e92209d8cb42b5, 0xd8a88385d896f026, 0xd89645ccd8723512, 0xd83ee036d82097c9, 0xd813c1f2d80151a8, 0xd7bc5c5cd7adefb2, 0xd79e13efd782043a, 0xd755ba15d71a50b5, 0xd70ef1bbd6edbad9, 0xd63f0d15d5d0a0f4, 0xd5585d90d5286e5e, 0xd4c81d67d4c24d95, 0xd49b5c99d46a1763, 0xd46508e5d45b5a09, 0xd4560ac8d4497e68, 0xd4443ca4d3e2850b, 0xd3d63cd0d3d386ee, 0xd3cf3462d368b940, 0xd35adf96d2d63f69, 0xd2a3d84dd1c89144, 0xd1b81a9bd17cb9b9, 0xd12b7898d0981890, 0xd06eda37d02be46c, 0xcff6c0a8cff5b9d9, 0xcf41ea1ecf364704, 0xceb5dbe5ce5a4a5c, 0xce3b30c9ce2180b0, 0xcdce765dcda9cd18, 0xcd5c6bf4cd5b2555, 0xcd526782cd4fef15, 0xcd341f15cc7ca005], fw [0xe8115538e7e851a9, 0xe7357945e71f169e, 0xe71d14c8e6fd8897, 0xe6e75b8ae68e1c84, 0xe67d491ce64582a0, 0xe5e4fa97e5b83a54, 0xe584bfdfe54170d8, 0xe52c5d86e4a0ee7a, 0xe47235a6e46d4b2c, 0xe3eac752e39226fb, 0xe2b1333ee291ccda, 0xe27ae1abe2076d41, 0xe1808cc3e0d8214d, 0xe071fa22dff8898d, 0xdfd2c4a1dfc70fad, 0xdfa29e45df954484, 0xdf8aac29df5078f8, 0xdf47d2bddf315134, 0xdec54ee3dea9b882, 0xde47584ade32040e, 0xde069fabddfb832e, 0xddd4ea71ddc4d470, 0xddb396a6dd95b0ee, 0xdd7e5ccfdd4af988, 0xdc929896dc75794d, 0xdc54391adc43c3a5, 0xdc31bf1edba267be, 0xdb74e100db6c3fee, 0xdb4e457adb3669ad, 0xdb0c7cedda7d00a1, 0xd9df35e0d9bb482a, 0xd9b698c4d980d278], fw [0xf27a4b5df27628a6, 0xf2097d22f1c00247, 0xf196f819f169c3f6, 0xf163c085f1392648, 0xf12001c5f0ff75e6, 0xf0d1734bf0bb5258, 0xf0a4d54bf0673e08, 0xf04eef71f02bed9e, 0xf0258b5af00fc9f1, 0xefdf96b1efde11d7, 0xefd6e964efc61b5e, 0xef80f6f0eed88021, 0xeed73651eed66426, 0xee55c522ee40f811, 0xee2cc727ed7e458e, 0xed308212ed257dbb, 0xecfbc1b4ecce1825, 0xecc3565aecafcfb8, 0xec348ceeebebb29a, 0xebc83de4eb890885, 0xeb833445eb6e700e, 0xeb6adcc3eb55dcc9, 0xeb40bbeceb3d784c, 0xead7a834eabee4c1, 0xea905861ea8f16f9, 0xea3a6ba7ea212867, 0xea0c931fe9fb8549, 0xe9cd0ef3e9b7bcd6, 0xe9954ef6e97d060c, 0xe956f63be8f440d4, 0xe8e542b7e8dc2a53, 0xe8d47abce86ad583], fw [0xff15d19dfef1c3e9, 0xfed638c4fed1c3a3, 0xfe9f7e92fe934dc3, 0xfe875986fe031237, 0xfde8b120fdb993ea, 0xfda19571fd4608bc, 0xfd371010fd128ba9, 0xfd0f55b8fcfc77ff, 0xfcfa0d72fca23a1b, 0xfc8370cdfc477490, 0xfc42306cfc31bab4, 0xfc2dbaa3fc00ecf3, 0xfbba65bffb87c0c5, 0xfb5de897fa1b5f5a, 0xfa019d0cf9f83b1b, 0xf9aa3776f98bef09, 0xf9313ae6f8fc831b, 0xf8fa552bf8f95935, 0xf8e65d40f8a1fb18, 0xf881cc23f87d477d, 0xf8712ebdf804e26c, 0xf7b20c18f77c2e27, 0xf746c7e0f6f4e455, 0xf5eacccbf5d06025, 0xf5c4c1b1f5c16208, 0xf5842409f55333f3, 0xf4e7fdfdf4d9f1a7, 0xf4657a23f42958e9, 0xf3ffa7e3f3d70aac, 0xf3c3cc71f3bea16b, 0xf37b5b87f2d69039, 0xf2cd1b36f297e10c], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffb8fdac, 0xffb2af8aff839374, 0xff718f62ff6f32d3, 0xff306225ff22a6b9, 0xff1e4ee8ff18bd37]]
def HTl8 : List ℕ := [fw [0xe2b1333edff8898d, 0xdf8aac29de32040e, 0xdc929896da7d00a1, 0xd89645ccd813c1f2, 0xd46a1763d3d386ee, 0xd3cf3462cda9cd18, 0xc7f6cb79bba1f5eb, 0xb7958785b760c3c2, 0xb32656acaab96834, 0xa6d06344a5bc8cfc, 0xa19af6f0a1830077, 0xa13ddc099df17207, 0x9cfda1059c7bc9da, 0x9bde0d80962a3045, 0x8f529607896ad4cb, 0x8385765d82e85db1, 0x7f0cd42e7db0967b, 0x7c7a735e74df008e, 0x70c875dc6d75481f, 0x6a86198a6861d814, 0x6631c0bf64644dbd, 0x5f3ed54e5e3e5adb, 0x588d485d5835e2c7, 0x58179a5a545c0b76, 0x544d0d593bd6a4d9, 0x39c214fe37e46aa7, 0x332707ea2dc1f255, 0x29a18ed123c5ab38, 0x204f7a161d417eb3, 0x19262538162132d6, 0x1608ce590a609a91, 0x75deea3066dbdcb], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfda19571fa019d0c, 0xf2097d22f0bb5258, 0xed257dbbe8115538, 0xe7357945e6fd8897]]
def NB : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | 4 => 3
  | 5 => 12
  | 6 => 35
  | 7 => 22
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 2 => 0xc5ca22c5
  | 3 => 0x375237db
  | 4 => fw [0xd2ef08d8, 0x6bf39a6405401eef]
  | 5 => fw [0xf39ceb7ad9192e6b, 0xc2344839b2ca1b3b, 0x96840974835032a3, 0x6a04e4e3510d5833, 0x3eeec1672b0350db, 0x15158f16002d7ad2]
  | 6 => fw [0xfed67ebc, 0xf79418c0f1217c9e, 0xea4746cde2030fdb, 0xda15d8cbd21af9b7, 0xcb57526fc48ea5ec, 0xbf2b93a0b8efa6a7, 0xb1f68b8fac8ded66, 0xa3b63ef69cd114ea, 0x972e2b278e3ef302, 0x851588537c9032a1, 0x7469a8d56c0cf70a, 0x6398772d5cd4928e, 0x54d13f714d122d0c, 0x4565f58d3e3aebb1, 0x383bb8a7318766ab, 0x29a18ed1216646ec, 0x198b40c2116ccf08, 0x86a0cd000300c24]
  | 7 => fw [0xff18bd37f297e10c, 0xe86ad583d980d278, 0xcc7ca005bd4ce825, 0xb29b02a1a7e2127a, 0x9cfda1058d36814a, 0x8146451275438916, 0x69f84ccb5d27cce9, 0x53dc8462477d4513, 0x3b286f85307642e3, 0x25ba751e1b329415, 0xe8ef3bb00034c9e]
  | 8 => 0xe6fd8897066dbdcb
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
def PTl2 : List ℕ := [0x8223]
def PTl3 : List ℕ := [fw [0x6222400233230, 0x183400038232001, 0xa323000930400322, 0x2300432230006334, 0x35224001920300, 0x2622400212040028, 0x2200003212000c20, 0x2005021000132240, 0x93300007230007, 0x202000123000513, 0x400172020095213]]
def PTl4 : List ℕ := [fw [0x3215004e21400, 0xf220002d2320288, 0x240002b225001a23, 0x2014830500292240, 0xe0220002b214019, 0x534001a3b1200142, 0x25000f225000b340, 0xc225002920501, 0xa2315001e2140049, 0x205000a230000122, 0xf834200102240, 0x2b21300c2b13007, 0x324006132001a42, 0x3101a3701001e202, 0xfd302020960401, 0xf924100123010160, 0x201026b21300ca31, 0x301a3a42019f3450, 0x3214009d220004, 0xb2240185314022d2, 0x301fe303007d221, 0x64220019e31500, 0x5520200703340058, 0x30201b123100c2a2, 0x301ac23100423420, 0x6130501a3b32003, 0x3420062202018e2, 0x500283420056213], fw [0xd9202018021400, 0x2730500fc2050161, 0x232008a202004c32, 0x3000b30502c12250, 0x117225004b225009, 0x634000c2a0300bf3, 0x5000ba2300063334, 0x61334008320400, 0xf620500453230071, 0x3350254353003431, 0x4006525200d92040, 0xc2a02012d230008, 0xd213011323201352, 0x1005a231025c205, 0x1cd301008421300, 0x62213003d351002d, 0x23000a9205004920, 0x4002130200e02300, 0x4c31300dd62000d, 0x6221001131000cf2, 0x200048214024b315, 0x2920400b121200, 0xb9230001421300a9, 0x2140054213005221, 0x400c022100352050, 0x992200084214007, 0xe230012c22300683, 0x410008205005c225], fw [0x2131200ba, 0x3150146251006522, 0x1016831200d12210, 0x148232020c205019, 0xa213005621500542, 0x1501802050052215, 0x4e210010323101, 0x69215006831500c5, 0x3340126214000731, 0x5015422501233520, 0x1652210047304006, 0xa32100b5305001f2, 0x210189301013c235]]
def PTl5 : List ℕ := [fw [0x46920504db21502, 0x9e325070a36000c9, 0x3410388221044021, 0x2001e21500b72210, 0x4b635100ee313010, 0x62030009223018c3, 0x24029030501ec220, 0x199216009120600, 0xa833101dc36007fd, 0xa05027b30402fe30, 0x201ec22101c3a530, 0x44820603dda52012, 0x3232040f3240661a, 0x210316a5202d2361, 0x16c21505dfb0106, 0xa8360009522102be, 0x351054f21401a720, 0x4008d36001503060, 0x2ae351009120506f, 0x120603bd35105a6b, 0x1500f32130222305, 0x4d4313021930602, 0x2b3500134316015b, 0xa530042352002732, 0x6b32105cf3030, 0x3fe360049333003e, 0xb2260278a04003b3, 0x41003935103a3a04], fw [0x7a1205017b34205, 0x3920305df7350146, 0x16d331045721, 0x400adb0203423060, 0x4452100354620000, 0x423104f330202073, 0x4105a6734032b306, 0x398351000830201, 0xec243055f215030f, 0x321044a231030c30, 0x3015735305a67150, 0xb7204028c206054, 0xa22500adb1405feb, 0x1300ada04074a221, 0x2ed331036b33004, 0xe9212010b26102e8, 0x3150386226063820, 0x5022130602e33360, 0x146a0302c3321028, 0xc22302d83160146a, 0x40356360035c321, 0x210b410354a2001, 0x8c35200dc2060461, 0x2420187352004631, 0x40278605022aa530, 0x5e305008922105c, 0x430405c822402253, 0x6005c822500ce341], fw [0x10b204018821404, 0x2464104e92310189, 0x3410501324022534, 0x20737204055f2140, 0x57c326003f221040, 0xe3040215341030d3, 0x32008a3020031201, 0x7203002832103, 0xc3336034d35001f8, 0x3410160224010fb5, 0x3002520402213020, 0x15bb230415a04023, 0x8a03025621300372, 0x2301e235203ab305, 0x7a1215053920504, 0x1a36000adb03015b, 0xa51045721601ce35, 0x101c635100802300, 0x649220003121200b, 0x9331011820506902, 0x5001473600405352, 0x1f131203a762006, 0xf120503a365004db, 0x21402af336025823, 0x20677216004f3020, 0x24934205b1352014, 0x6605028732103663, 0x15001934200a3221], fw [0x3b621506ff20504, 0x9d65002053200323, 0x306053c203000121, 0x2062220502d72040, 0x2ef31305c335003e, 0xd32303b133602b33, 0x4100a72410354b10, 0x10fa43041560502, 0xab342039f2060045, 0x32304eb213045232, 0x103e121502ed3300, 0x8432140038221062, 0x6305000624102742, 0x26010fa030285343, 0x26e330049f36104, 0x3430504a9205013e, 0x313007722003a372, 0x501ec22505dfa040, 0x25c215030d242021, 0x322106b0204041e3, 0x15044364006bf204, 0x261352000f30203, 0x9c360027f221040e, 0x3050661a5400d122, 0x1003722103643600, 0x5d131400e021501a, 0xa221044a32005a63, 0x15016e202039f203], fw [0x254340053920602, 0xe122000c62350310, 0x221017a221006530, 0x5011c31204a52060, 0x18e2310722326037, 0xc32100aa33000892, 0x2405a733006fe202, 0x7b1350038132003, 0x6735203ae2030424, 0xb40008a213082620, 0x3039f20405013060, 0x7fda020334226007, 0xb303007a33004782, 0x6005f3010074235, 0xd2314044633004, 0xe33350064214030b, 0x20102d7301005a22, 0x5045f35102786120, 0x49db310221312005, 0x2250238a1304ba3, 0x15073a2060071221, 0x18e241038a33202, 0x80213036b21304dd, 0x20507b9202010c30, 0x20088312032b3340, 0x210a5101bf31302e, 0xc3420278b2302ab3, 0x41021d220047c315], fw [0xb332049420301, 0xbc20302b720103b3, 0x360007a302027630, 0x30027312017f2250, 0x1432420077230032, 0x5301017522501752, 0x43022c2210539204, 0x763201005a22300, 0x9923001573400154, 0x22505f5205041d31, 0x3007620605123240, 0x596b030146a32016, 0x9212049923100db2, 0x2001632230134332, 0x13422505cc33103, 0x14201012e23405bc, 0x335078f350001921, 0x407fda0303ef3510, 0x7692140045206011, 0x423102c0a3000412, 0x24010b225016a312, 0x1ee340010521507, 0x713260142303023b, 0x2160826205016c21, 0x30354a13060c3500, 0x39a20607c5320049, 0x9321001422608252, 0x203d73040791302], fw [0x35a223015030303, 0xa7b5203b62140448, 0x20500d821400dc31, 0x30200321011e2050, 0x17522600ac351006, 0x1323016e20402332, 0x1401372260016306, 0x494204006631202, 0x22330012e2260160, 0x226003a224060a36, 0x46a340011e2060, 0x21121506bf205011, 0x42260146203007a3, 0x6200763120443613, 0xad745001621404, 0xf830403fa2040252, 0x22103ca2230146a0, 0x502c520601e32160, 0x43b350002e23100f, 0x2226000022401db3, 0x30014660301d4232, 0x7d4306004c32100, 0x820401c02350007, 0x323072f35001b223, 0x403e532102852130, 0xc62260834210049, 0x4206016324101a72, 0x1401e43600316b41], fw [0x70232008923203, 0xd022100893340066, 0x2130201351023862, 0x720200162100, 0x1882150741204001, 0xe2130143312010b3, 0x21068f2240000223, 0x3d8221017c35002, 0x10b310220203032e, 0x2120137230024721, 0x302b035102d72140, 0x146b420146a53012, 0xe230023e2320316a, 0x51011c2310370212, 0x7fda04002022101, 0x87343049d7510056, 0x343009e250021d22, 0x505c9a03021d2260, 0x594312010fa14014, 0x6a0202b121203dda, 0x3201ec2260290340, 0x91204009522402, 0x8723503b33500869, 0xa030020330051532, 0x1071531502933400, 0x667a1203a7614053, 0x922102c520500adb, 0x2303612140037251], fw [0x95223017735003, 0xb62320061360039f, 0x20505feb0401a322, 0x4010631507b13600, 0x4102050237352068, 0xd350009820607363, 0x4101763210210a52, 0x7e331406ef30600, 0x6731300493510221, 0x362058020303ee22, 0x102e721405eb2210, 0x2e122405f520602e, 0x1225048a30403852, 0x2300e0334001c302, 0x22f23205e433002, 0x3231301ea32100d2, 0x32404a920606ff20, 0x602c0b4002f8a030, 0x123312036d232012, 0xc35103c622402562, 0x14002436101c3a12, 0x126350002235100, 0xd82310316b500018, 0x350038522000ad32, 0x3077f36004222060, 0x255313003a223008, 0x5232019620601343, 0x1404102060163331], fw [0x1f535000a130501, 0xf6020238b230278, 0x6140115330059434, 0x29e360012e2250, 0x196212027f22401d, 0x9302007b33503a76, 0x10007a3050078305, 0x1e214072825000, 0x6a336016c223042d, 0x30303ba360019620, 0x5033830402933210, 0xd935102c520402b, 0x635100cf36200ad6, 0x2506c920506bf206, 0x62216040e32000, 0xe021600dc32301eb, 0x3160556203003e31, 0x400cf31401512320, 0x3d304034e20400a, 0xa360025b23000283, 0x20065130501ca252, 0x6bf203034422407, 0xaa30606f120201b2, 0x32606c9206019a35, 0x1002920300123030, 0x1c9312000b306023, 0x8b430316a3000b93, 0x10422205001c303], fw [0x354605054123108, 0x7120204dd2060006, 0x3010050301004734, 0x301573060238a200, 0x46232038623001d, 0xb360053a23103ed2, 0x2500273420340214, 0x25c223066173000, 0xe021403c622000ad, 0x6210409323029530, 0x3026d324082e3040, 0x1ab350035422005d, 0xc206012130500ad6, 0x350484305054a226, 0x2563340238a5302, 0x26212022b33000fb, 0x326036435004a921, 0x200f3303009e2030, 0xed30306f820203d, 0xb216045b22003262, 0x2058832000d7305, 0x2b43050316a4301, 0x5931300c130503eb, 0x22404db21600bd33, 0x501f433501142300, 0x1ed21200b831600b, 0x430502e6206054a2, 0x21012033000a4321], fw [0x15935002e9301, 0x4f312011820600, 0xb8351001c312064e, 0x35005dfa21017522, 0xaa35300742320, 0x1d9303038c316021, 0x6400065302003a2, 0x2101c93250146205, 0x50e220025832101, 0xbb3050694360026e, 0x331084b3200210a0, 0x1008e214002f2010, 0x7f31401b2305006, 0x531207b3203008e2, 0x3200633200443610, 0x85a206023864003, 0x5a25103dda53018f, 0x30400a9321018732, 0x6000f31203212210, 0xc3310555225000, 0x8312063820606222, 0x60146b120220321]]
def PTl6 : List ℕ := [fw [0x2e4a6402a4b2001, 0xea62003b304034e, 0x6050457207011f20, 0x703e920701f52070, 0x2b421700d1206031, 0xb212009e22101c13, 0x1201c031203d2260, 0xe304016732501, 0xe4330038a33003e2, 0x35000c36240260b6, 0x20118614027fa030, 0xd0603025cb5002a, 0x322102cbb13002e3, 0x4300b6314004d206, 0xf6340015e33102, 0x1f23204dda6003b8, 0x20402c570500ff20, 0x70213a2302c5b130, 0x24ca030156330005, 0xc23202c5a2400e9a, 0x24035e33001d8305, 0x289a50042c34000, 0x4aa0200c3b5200e5, 0xa6300c370201a661, 0x201a6a50024ab230, 0x150331003b33201a, 0x3652017035002563, 0x60007f20701a1370], fw [0xdc32100e5b6001, 0xff37003792030313, 0xa630146a63034721, 0x30143a6200d73500, 0x1467250033341050, 0x222002fb204004a0, 0x792070051217, 0x139a63029bb6303, 0x7220403992150295, 0xb50004d207039620, 0x40040000021aa120, 0x219a6004a5a6000d, 0x6a04004063002f52, 0x21024aa630428330, 0x224b3104c1a5002, 0x6072000b23210194, 0x3150046227003820, 0x50083a0200390000, 0x1e83600373303000, 0xf306012233000370, 0x139a400102327, 0x1e0a3000b635100, 0x3820702136140035, 0x204043d303002e34, 0x2039a340027fb230, 0x1773360061314031, 0xa714027b2300195a, 0x6001cb360037b205], fw [0x76000014a20703, 0x2ab53005d301010b, 0x30402cbb6304f375, 0x47e37004f7f400, 0x1c5305017a631016, 0x6a63046b20403312, 0x5018b22100de330, 0x7920602c5b6303, 0x9c21603f87300245, 0x302027fa63025930, 0x5039b22701ba3260, 0x802600420221003, 0x2340021a65202196, 0x500161a6204b5220, 0x16c312008032103, 0x622050058340021c, 0xa21021a603000d20, 0x30171321034e7350, 0x5e0000457206002, 0xf302031ab5302ec2, 0x210216b210247204, 0xdc305032920504, 0xa7a6004ac3030017, 0x221014fa24038322, 0x701ab325043f2210, 0x463220005121500e, 0x23400260a5203202, 0x2500e9a010069302], fw [0xe02120161a6001, 0xfc33001ae62300ef, 0x3210422a0301aea1, 0x201fc30600233300, 0x41ba0300e020301f, 0x73060195a2401092, 0x320193a62024c605, 0x369204034ea2401, 0x91a2401a36430039, 0xb310015204009534, 0x14926002153500, 0x23f36003b4b60008, 0xb21500d432102232, 0x503d3343039ca16, 0x34221008700000, 0xb2323029874004fc, 0x3400202230003622, 0x501e7331017ba630, 0x85000033ca51002, 0x2330011f22101e13, 0x36027c20703bc312, 0x25ca62019563100, 0x7d00000a1312032e, 0x2050382212019163, 0x100b334000333510, 0x6a340035e35002b, 0x12050064350008f3, 0x30016fa6103f8b50], fw [0x1d321028136002, 0x8036000f835100d0, 0xd3221031ab6, 0x3030c31202e93240, 0x1cc2050165221022, 0x2336027320502023, 0x400391204015f341, 0x37b20602dd32400, 0xeb3410413332004f, 0x20200ab21001d030, 0x402da31201ce6310, 0x25c6030108302042, 0x6a60046e21603cf2, 0x1201afa6202cba23, 0x380320005a70500, 0x4b35003f022702b1, 0x20600dd342024e20, 0x4016530303b4b500, 0xc371202c5a23053, 0x2604048eb6002e53, 0x1200953300300304, 0x25c350007f20500, 0xf5630025c65204f7, 0xe5000ae000000130, 0x300d2304045a2150, 0x1a3715020a326009, 0x237000ca341000b3, 0x100da70401b1624], fw [0x1982310139b5001, 0xb73040085a52017f, 0x21401b620602cfb4, 0x23e20502956040, 0x21661602a3370022, 0x32040358321039a3, 0x500354a0301c3350, 0x912210085b6102, 0x896120362315030c, 0x2040244336040ab6, 0xc3b03025d2200, 0x51210000d204002, 0x535001f8207029ba, 0x30007202017f232, 0x16033001ac20601, 0x39b6001193410295, 0x350032ab2302bfa6, 0x1037220501e0a640, 0x1e073102ec24301b, 0x8317002d20203d43, 0x3003d020200c3a61, 0x17722100e500002, 0x607300182205016f, 0xa300169221015733, 0x1e670500432020, 0x29831200da000028, 0x2340024a65001652, 0x503cd7240011201], fw [0x2cc360009637001, 0xeb207025cb60021c, 0xa2401f5205008f32, 0x10354a01021b3040, 0x25423003e9204028, 0x232002f72120216a, 0x23024ab31021e340, 0x7c312002536002, 0x713250246b41031a, 0xa230266207009b22, 0x26b3150246b210, 0x1a92120268325007, 0x4a02026730503fc3, 0x30018e32100f5a21, 0x351a61039921703, 0xcda5301c5303021c, 0x63503b473000d6a0, 0x6002920302b83700, 0x2f6b600133341010, 0x72300087a600193b, 0x4000e23030210205, 0x203a62025d31505, 0x1f340027f65000f4, 0x301029e303025932, 0x5025831602b23700, 0x213634030622100d, 0x43030083a6000023, 0x12000d2430001313], fw [0x11f20501d030503, 0x5c350007f20402e8, 0x34000cf202024a63, 0x102bb605013b3020, 0xf72040090220042, 0xe746018c31302662, 0x402c3a500215370, 0x21b321024661505, 0x3b5002e037003c7, 0x2240305605009630, 0x6009921001f73050, 0xc3a0200f631000a, 0xca60021230704742, 0x16030d2140426735, 0x13120403b522600, 0x6a2250216604032a, 0xa63030d2320224a6, 0x3028b336007d6050, 0x1390000085a02028, 0x83360017341005c2, 0x1602863140133340, 0x7b210022f20702, 0xe33300485340027c, 0x20401b7350032aa6, 0x18220601f02040, 0x22b20403f8b60040, 0x420503f835004c42, 0x20071240005c215], fw [0x24221054120200, 0xa32500093010362, 0x223042c360033121, 0x201953410146b130, 0x1dbb02016a34001f, 0xc3500161b500298b, 0x3006b221018d341, 0x2b933503c730700, 0xf37003a9f0304f7, 0x50003b4350018734, 0x1026220501ec3300, 0x295b6003e5a03019, 0x730400c0302024ca, 0x140146a62024c736, 0x2b2326001122101, 0x7f35203323050039, 0xa6100e5a400246a6, 0x3012434000a62100, 0x355330021661502e, 0xd204017535203f53, 0x42022230702a4324, 0x1c9313048834002, 0xfc321035c33000f3, 0x2210141340004c21, 0x300e5710053db020, 0x52d2020170351032, 0xf20401a3a2400ab3, 0x21029d32604f7e02], fw [0x457205022b22100, 0x3820300b73200289, 0xa63006e34100ec30, 0x101e033101452050, 0x24a10102ec220038, 0x423202f5207004c2, 0x120445260005a604, 0x445203029863200, 0xa312048232101a9, 0x2060175210038920, 0x4002221004322050, 0x53d70200e1210038, 0x4214042a34001563, 0x1202732070344304, 0x2fc305005834100, 0xa760401a9352042e, 0xb13024ca04010ea5, 0x10054221040e2170, 0x42ea2501c1331030, 0x561501c0341027b2, 0x503743040492320, 0xb920603e1b0300, 0x12210008420400e9, 0xa60003330104f224, 0x10246a6100732430, 0x3a95000352340008, 0x5a3101f820403f72, 0x260308304020b232], fw [0x3b8205007e34001, 0xc333000c223202be, 0x204027fb21018220, 0x4023c34300133430, 0x12b3320219a0301f, 0x220402c360400f92, 0x501ec360034d363, 0x1323600ba24303, 0x812240039b410413, 0x36002ff370005aa0, 0x3008773002bf6320, 0x27320603a9100019, 0x236001bc20304042, 0x4052936003b5225, 0x14a2040313a6001, 0x420401b1000017f, 0x21502fe336003f30, 0x1019b210022b2050, 0x2f8305015e206001, 0xa33003a9e0400643, 0x6002252040295a63, 0x1ab221029571504, 0x49b520343323005e, 0xa6004be313041920, 0x4003432300132400, 0xad20702a0227022, 0xf221025530301892, 0x100103321025b226], fw [0x40a5300e431404, 0x41230013d21401fa, 0x204014b70501a021, 0x5027f34103f32240, 0x3253600380370010, 0x4206043171503042, 0x300c63210064340, 0x166a50018b25002, 0xa460402e02210037, 0xa430424b2302a322, 0x704c530400ff3420, 0x18930303f8750029, 0xc3040117206017c3, 0x30020b3420025340, 0x438340002121000, 0x20103b475000e5, 0x6050268342002b22, 0x504c5370027fb410, 0x2c03040206321001, 0xc210010921500a82, 0x4034430501d6a13, 0x2a4b50013021002, 0x9f32500cf21200b8, 0x2030064330000e21, 0x4025835100002210, 0x1092140177304004, 0x932103a9e5000103, 0x100f9206027f313], fw [0x422a60032533001, 0xaf7510035206005c, 0x2360449b6202cfb6, 0x42e61503fe2040, 0xad203005ea43040, 0xf232004f324004e3, 0x100ff3130279204, 0x120203030b20700, 0x7d601019233002f6, 0xa630362204011934, 0x2d132400483010, 0x1a6b6302f6712028, 0x234300e420503413, 0x501e0b2401a3b63, 0x195a03053034003, 0x98360045332004f3, 0x7200235270005a61, 0x2054420500f72060, 0x1a6203041b605004, 0x5343048535002402, 0x2100423310266206, 0x32350004aa3200, 0x4523602e4a1300ce, 0x323021d340004820, 0x4017e20400813010, 0x23221035465003c, 0x2225010d22103fe2, 0x5028a2120385360], fw [0xaca40012020401, 0x8c30303a9e240343, 0x214019f204023034, 0x14923000062040, 0x54420600e4302031, 0xaa0300391010083a, 0x32032a6340351b50, 0x3a3303007f21201, 0x252020110203042e, 0xa230092340012f31, 0x201d320403e5a050, 0xd7225033020402c, 0xfa500056231006f3, 0x1021a6040111324, 0x13231020b21403, 0x2720401e0602052e, 0xb5001f520603fe20, 0x70495b6001436040, 0x424a13044f304042, 0xe313005d21301b23, 0x300166b520213a03, 0x457204008c30204, 0xaa24200f7205006b, 0x243006a23602b235, 0x200bf20501bf2020, 0x5f260007e32102b, 0x323204a83300305a, 0x6300de3500079221], fw [0x1a6604009820201, 0x5d34102f8330023c, 0x2030262203008e24, 0x300b531302732040, 0x3b03350239203007, 0xa20403a9e5401532, 0x700b523500b9207, 0x2bfa1301a6b5100, 0xb134001ac205033c, 0xa6300a920304e234, 0x200ad21203a53250, 0x8024104df352039, 0x5330039f32502cf7, 0x30051a224017aa41, 0x4f7f5000a524301, 0x1322104df242001f, 0x2040343350022f20, 0x5002e313022b2060, 0x23e2070128303009, 0x324010a21204073, 0x202e0243011f203, 0x3a910204bc20404, 0x6b20600972150134, 0xb03038b336002d20, 0x303a9f0200932250, 0x4473240273352038, 0x733600f070403887, 0x4202cba03037b204], fw [0x1eb20403faa6000, 0x2f20402f52050127, 0x2030173321002921, 0x30354a6101923700, 0xc224025820400c, 0xf214043833004316, 0x1402422050101220, 0x4c620603e920500, 0xe42360259340025b, 0x203002721303da20, 0x40246101002a3210, 0x25d20503fb33003d, 0x133500b022100d12, 0x403ce33600bc213, 0x1f3203039fb0202, 0x1a20201a6a43019a, 0xa0401892140354b2, 0x1043170403552400, 0x173010069330006, 0x437000f574003253, 0x5001f32050305714, 0x258221019aa0301, 0xf3204026a350051f, 0x360021ab130037b0, 0x300e430400b62210, 0x24cb240435224035, 0x1a2300ef30501f52, 0x4005d2030365350], fw [0x12524301ad33000, 0x5930402a02240014, 0x230007920403b322, 0x50249304019f2020, 0x2ea35104c620403a, 0x9a52005937000eb2, 0x3100a1330025cb63, 0x105210003973501, 0x1722601633040118, 0xa310295b2300dd34, 0x102c3000004b3400, 0x37721042535004f, 0x7a020354a5102653, 0x140016320006a227, 0x109235039f70202, 0xfc332026620503aa, 0x360004621304f710, 0x24aa3101532060, 0x24ab2102f6312004, 0x2214045e224027d2, 0x21021d32101d6b12, 0x1c02030388a6400, 0xfb2140224730005c, 0x217002537000f922, 0x601a433003622060, 0xca221004934004a, 0x931200f5a5301423, 0x301e0b310073202], fw [0x3e5a240040a2500, 0x7473404c535003b0, 0x2060224a5003a910, 0x40298b120039a240, 0x7b304021aa4304e, 0x1314002b22000d12, 0x504583300037a54, 0x46b205019d20303, 0x1c204008f3040211, 0x221024aa51046e30, 0x4014ba4302f52040, 0xb335003dd20703c, 0xdb60013d21501ba2, 0x4001f52230396206, 0x1833100d6a0502, 0x24b520427335005a, 0x7340344321012435, 0x6e30101b62210, 0x305715042b202050, 0x730203f022103136, 0x403c3a63016fa50, 0x134a53020034001, 0x4a20602fc3040401, 0x20401e722104e620, 0x5011a30404faa020, 0x150250000833201e, 0x712041a32400582, 0x1000cc23000a9205], fw [0x444721025330200, 0xa773504552040038, 0x206047e350052c20, 0x70102330017b6040, 0x146730024aa4104c, 0xf203007f20600c93, 0x2100d0b40016fb60, 0xad20500da71001, 0x7aa4303a3350025d, 0x24002102030543b6, 0x198205038b3210, 0x5eb2302bfb62004, 0x8202005ea54005aa, 0x6200ff205028f343, 0x43342019ab1204, 0x4c3250312340002d, 0x20704b7207004523, 0x2ad20300a22130, 0xf0b0202e022503a, 0x9f5102a4a60032f2, 0x601f02030373321, 0x13325011634002, 0x9e3060548b50004a, 0xb4204f7e40027fb5, 0x10069350004aa530, 0xe5b100107340021, 0x3a600040b13043d3, 0x40021230300cb230], fw [0x31523204e231202, 0xe8320033cb6000d2, 0x31301a6a030087b4, 0x2027fa51009f2030, 0x47032003fe206021, 0x3a010087a530083b, 0x4201652040109217, 0xcd340021a60200, 0x85a53005121600f9, 0x3130083a5300a7b6, 0x10053221033f3020, 0x1e6b0301e1304002, 0x1304004d205019f2, 0x1204e22020372207, 0x185321004232402, 0xd6330035a32102bb, 0xa060152330028c32, 0x198226019aa420, 0x1cc204034f33100f, 0x92070146b5001972, 0x32025ca430076a52, 0xaf22100f073000, 0x74b52030b203004a, 0xb61011f204041ba1, 0x3009c330011f2060, 0xb6332007e360011, 0x8b01009b24300ac7, 0x3103433040185225], fw [0x199221033620503, 0x8c3510150321019c, 0x340029f32104f7f3, 0x40b6300712300, 0x4a031400df204025, 0xd23000ff21400792, 0x50039b0100b9204, 0x285305044cb2000, 0x2233100aea6300ac, 0xa640372206004936, 0x30420400e97410, 0x44474104c1a02000, 0xa33501b833200e57, 0x35048d207038c350, 0x37b630037a5101, 0xb82250037b4200fb, 0x213023aa60008030, 0x101b421600ac6010, 0x18c302016f604013, 0x332101d5312048a3, 0x502f6b0200d8721, 0x6e20400d673400, 0xe232100af2040104, 0x2070187231001932, 0x103a9f0404ce2200, 0x4c20400acb50023, 0xe204013d21600f83, 0x5000e4215023e206], fw [0x47d20502e460401, 0xa9204021661404c5, 0x306018f35000e5a2, 0x401f733001923500, 0x2bfa42017f216013, 0x823200a920700dab, 0x53017f21700e6220, 0x3a9f1203a940302, 0x9f23100d6b5200da, 0xa6100d8a53009921, 0x5005eb63005ea510, 0x892120403332048, 0xd2040082224006e2, 0x21040ab40052a204, 0x2bba05010e72303, 0x1830201c230301e6, 0xa430019310008b21, 0x6022923005442070, 0x2c3b510241a04052, 0x6232012832103f92, 0x404266050331204, 0x1f8223000a24101, 0x122120143a3001d6, 0xa4202bbb61030220, 0x5017435003323400, 0x4ab62002d21203f, 0xf35204f7e3004f3b, 0x500298a42013a330], fw [0x1f8241011637003, 0xa341004d20400eb, 0x21001a72210388b0, 0x403b8206004aa520, 0x2d32030087b6200d, 0x120704d8370002e2, 0x20146734037b207, 0x7c3420085a5102, 0xf6b1200a92120083, 0xb620039a3101f136, 0x4932040040a230, 0x216214039e20401a, 0x232003822102c02, 0x3201397310014340, 0xab304021221602, 0x8960400923500215, 0x36004d4305013474, 0x600802210313a300, 0x4f764000f5b63022, 0x4a610097307007a2, 0x300a760503ba730, 0x3930100f5a1504, 0x52b5000443040305, 0xa21030571302dd21, 0x50037a5300f0a630, 0x74b62020821501a, 0xc203027fa61016d2, 0x13015d34000e9b53], fw [0x17f210024121504, 0x5023004f7f43012f, 0x2060424a030241a5, 0x30059350008f3200, 0x1532050054320022, 0x62120146b6001833, 0x20146350023d215, 0x344370009731204, 0x423120216b060166, 0x734023aa43039033, 0x204a7604048a3240, 0x235230040d204024, 0xaa21005ea5302ba2, 0x40034243039cb04, 0x2bb20601b421200, 0x3360025f3210241, 0x615026f210005123, 0x2007d60401a66020, 0x15f332004d221024, 0xab01010932000e02, 0x4012b36000db225, 0x222215029634000, 0x5c324002420503fa, 0x604013821003e534, 0x102a020301ac2040, 0x2f720400d6b12033, 0xe204018520400512, 0x14052c2040040740], fw [0xb8205019372100, 0x7465002622150444, 0xa0402f4330019174, 0x1004532000dab230, 0x408212016032100a, 0x52200444a05025b2, 0x1302df3040178213, 0x2e3600087a5202, 0xd6231014fb53008b, 0x21404f220401d661, 0x60083a5204363230, 0x14fa610116350006, 0xf20402302410224b, 0x6004f7502015f301, 0x1a202013c30401, 0x4bb63047d203006b, 0x2250344306014ba1, 0x4019aa0601813320, 0x3333201aa202053, 0xd30200bb332014a2, 0x5024aa43011a205, 0x219631041235102, 0x472120074a120007, 0x304024c602016f71, 0x4001a3600511a400, 0x139a240193b60007, 0xb314042c32101b42, 0x40134a15049c330], fw [0x37d340012b31402, 0x24b21016fa53029b, 0xb0401d6b02004822, 0x1003961502a93230, 0x4c2030544204045, 0x922000a9202027fa, 0x430010204004a640, 0x17e20300f5b2300, 0x4337000a830104b7, 0x205021e330035833, 0x13d21704f33500, 0x166604015534000f, 0xb12024a231020b2, 0x1502bb2050099232, 0x4e1304020b21602, 0x732130166a51000f, 0x3500298b0203da20, 0x6027422100e9b230, 0x3dd204019a735029, 0x2410418360037a3, 0x20032aa510036360, 0x6124303f520200, 0x9921400f824001c2, 0x31301cea03009a33, 0xe9a03047d2040, 0x8b2320189204033, 0x6240019574101a92, 0x5009f221052c205], fw [0x3a9f50035720304, 0x28350032534000d6, 0xa6202c3a61031f20, 0x30525b4000673500, 0x2793030195b53019, 0x234000e4324021aa, 0x20224a400070303, 0xe1314048d20601, 0x93a5303152310096, 0x304003b305054520, 0x402a322000523210, 0x191a650278221028, 0x5214041a60303d92, 0x402832120276241, 0x2933040118b2100, 0x85a6000e421001a9, 0x207005b340003772, 0x47e30400603210, 0x3aa33004c1603021, 0x66050305604017ab, 0x5300a222304f7f02, 0x54330017aa6400, 0xba220016723000e0, 0x20200ad202028a20, 0x5012f20302882210, 0x4e320400ea34300a, 0xd21300772030193a, 0x30029861400c0312], fw [0x216706009036004, 0x7435203b02040153, 0x204015d36002ab32, 0x1010a31401b23500, 0x14bb2300ca20201e, 0x720502c5a4301b1b, 0x520241b03034e604, 0x42ea04008424303, 0x13714014f63000bf, 0x22100f5a1301b1a6, 0x3010ea50012a3130, 0x3c20401cb320008, 0x564000f0a620039a, 0x41036e2050351730, 0x173224003232102, 0x91221035c340018d, 0x3010134b23003971, 0x502b421400e9a630, 0x87b020525b60001, 0x333200d6a0201782, 0x40336230008d321, 0x32920701a3b5405, 0x11a50023aa030362, 0x20702b2320028a30, 0x4027532101d67350, 0xec3130024331003, 0x520700daa6301642, 0x2502a92150441221], fw [0x1ed2040241a0200, 0x9123003a9e0303fa, 0xa3000af30500ba36, 0x14675000d23120, 0x27fb13037f31201e, 0x6b13000b30200b73, 0x3001e6a64000a332, 0xd0a50018526101, 0xac20702f72050132, 0x3130096305001836, 0x32a71403892210, 0x1dba530092360000, 0xb33102dd23502167, 0x350059306000a343, 0x2c42040039b6102, 0xe620402d821304d7, 0x3040006302020420, 0x40118a6101ceb430, 0xa7a6000d7224014, 0x133003b820701cea, 0x5200a1360004d336, 0x3a5604027c20504, 0x5204010420503f7, 0x220021ca0300f720, 0x7009833000523420, 0x47a3520044326011, 0x7315040ab6201703, 0x25014fb2302b7214], fw [0x2e022001a3b6401, 0xa3a13047e30602b4, 0x21500ad204000230, 0x202b32150037a620, 0x31523001a522101c, 0x32502b321601013, 0x210216a1400ea362, 0x325370044d23001, 0x63314005520201be, 0x304019ab6202bba0, 0x4027f74103e73030, 0x41220400f9204027, 0xc206001332703b52, 0x20014fa630039b21, 0x154302020360301, 0x95b230046210011b, 0x213030e23200dd33, 0x202903320191b230, 0x422100113203014, 0xba130306204017bb, 0x5000893320037631, 0x1b4206029323201, 0x48203016e20402b0, 0x30303e9206025634, 0x129312017ab230, 0x4af340017aa61013, 0x4a13023334003292, 0x6011430201a6603], fw [0x52c206035f33001, 0xcea6002ee3040042, 0x327007462401ceb6, 0x3015a212005aa130, 0x215340040aa32016, 0xd301023ab53034ea, 0x61014660401c0202, 0x2ab330023aa2400, 0x80204017aa63046b, 0x207005a6060037a5, 0x201eb32502a47120, 0x33330402a9207022, 0xf2030496b04010a2, 0x402bb606033ca50, 0x4a5a03046025000, 0x5e631023032100b9, 0x2050084220009e20, 0x40268313042eb030, 0x102370010024301e, 0x60501d9230031f2, 0x360040a6404a6606, 0x203a50001332102, 0xf5206010020201f0, 0x20700cd330009d20, 0x40191b0301a6a530, 0x39a6301eb203030, 0xc214011870403172, 0x4018c312005c214], fw [0xf0304021533002, 0x1630600ef33700bf, 0x20300ee306000820, 0x2010c20504b33040, 0x35b33202fa232007, 0xda23032f20701b53, 0x1300a22100080202, 0xc1212029b74101, 0x5d3210260a54035b, 0x226014fa21043523, 0xd0b6001a3a140, 0x23420400e2305007, 0x4a6300dc315004aa, 0x51008762102a9213, 0x16224035620300, 0x1622100d730600d5, 0x3250083621024ab5, 0x304a830401dbb620, 0x258205044e31202e, 0x4606024aa6402897, 0x3200cf204017bb60, 0x48d205012d33001, 0x95a6301743400016, 0x213015e20404f226, 0x12a36201f52510, 0x3962030191a63005, 0x8321014f74002e46, 0x1202bfb030045321], fw [0xc9203001a31202, 0xb922100aca2301b6, 0x204021cb23016c33, 0x16b36000a7a230, 0x219b630085b42011, 0x7337016835002bb6, 0x401cea5303ff312, 0x313b50009a24002, 0x89a54032aa0304b9, 0x351020f204041b60, 0x4009122002963600, 0x1a6b600213b63026, 0xa120045241032f2, 0x50026304027fb53, 0x150330027fa6402, 0xb1204000d202004a, 0xa310418330025a21, 0x5a602046a3400, 0xa3312015c36002e, 0x921701e724000c13, 0x20195b4100a8221, 0x40420704b720600, 0xf30401543600367, 0x340027030402dd21, 0x701b1a6201b62050, 0x14e243001b30100e, 0x13040229340014e3, 0x6001a921301b9312], fw [0xd8a6200fb21001, 0x4431402f921400ad, 0x206030221202e473, 0x200d0a6102e4a030, 0x14132100e963102b, 0x120700fc21400aea, 0x12023ab63002b321, 0x136335022e23003, 0xc732101563020186, 0x3210313731039f30, 0x201b620700d92040, 0x2ea350024aa03003, 0x520500c3a6300dc3, 0x402273310000220, 0x500204017d36000, 0xc371500da63400d6, 0xa0300d235002bb20, 0x40537203029bb530, 0xd66240085621022, 0x32030548b60021e3, 0x5000542250003220, 0x1a6a6204e320502, 0x24a5102bba0301a3, 0xa6201dba5202cb74, 0x500ed304048b3320, 0x18220703a9e02005, 0x4243038730302ba2, 0x12011c305027a204], fw [0x1e0b60019c, 0x321040420600a130, 0x201ed30300382040, 0x4b720400b230300e, 0x43120014341005d2, 0x60042660400b5327]]
def PTl7 : List ℕ := [fw [0x317210005a6000, 0x7040018b500012, 0x605000a104004675, 0x9f65001d2500, 0x19a230014703002, 0x47350006740000ae, 0x400094040002000, 0x2d4060018a2300, 0x21b72001cb610022, 0xb620039e02001fb7, 0x91010022a040, 0x30a500006a60000, 0xaf540008604001d6, 0x3001b6040001000, 0x2bb70000870400, 0x11621001a, 0x7300016a61002de1, 0x2001a6200009f400, 0x1bb230007704001, 0xaa500023746002a6, 0x30009f410047b40, 0x20604001b60500, 0x21b530021a620020, 0xb130020a75004270, 0x3001ab120010a700, 0x2d503002f703002, 0xbb300015a61003ea, 0x700028a700016704], fw [0x7b600046e3000, 0x23303002c735000e, 0x6070033b300034f6, 0x46f0400411000, 0x152210005000002, 0xc3400021b7300021, 0x100337040020b23, 0x18b400009f6000, 0x37704002b735002a, 0x7450014616003450, 0x29723002c2120, 0x2d5020024b01004, 0x100000400000016, 0x40024a640043e05, 0x31100004534000, 0x2cb400014a06002c, 0xa20002db60002360, 0x40009e30001fb710, 0x28731001eb72001, 0xba730043f0200277, 0x34000ea060026724, 0x1db730018b4100, 0xaf16001db420000, 0x60500033210046e0, 0x400367040016a500, 0xe6210023b73000, 0xa405001aa720023a, 0x15001b6030014206], fw [0x9f52000940300, 0x30a600000721002c, 0xa140021a63000e70, 0x3001eb600020a730, 0x3bb050023b23000, 0x41000037605002de, 0x410024605001f704, 0x38f04002e22100, 0x36b700006330002d, 0xe51002d4030025b7, 0x20046f6000203130, 0x24a21002ab63002, 0x9b41002ba64002aa, 0x21001fa61002d100, 0x7000002df6000, 0x45b500007100002e, 0x7350038500000ea0, 0x4001ea62002e6070, 0xa700027604001, 0x1b700022b720006a, 0x700024715001da63, 0x206150028a6400, 0x60000027b52000e, 0xa07001e3120027a6, 0x1000b604002f2030, 0x26a53002d723002, 0x5b5300413300025a, 0x620027b20003b705], fw [0x6b210028a6000, 0x15614001d6500010, 0xa210047b300009f5, 0x4000760500107060, 0x3d100000e206001, 0x6b210039f04003f1, 0x16b61000a000, 0xae650011a7100, 0x1260400127210021, 0x6210031735000635, 0x1da42002df620, 0x2d5000014203001, 0x46070022a02002de, 0x6200406060024b71, 0x10703001910000, 0x47630000ae30002e, 0xa74003a204003f70, 0x500090000010a710, 0x321000a403000, 0x9e540009f42001da, 0x70002df610025203, 0x6b50002f73100, 0x1010000371000020, 0x10000447050034e3, 0x33b20003c6040, 0x9e200005101000, 0x2106002da510021a, 0x3002cb62003ea50], fw [0x28a50004410000, 0x3aa06002a606002c, 0xb72001ea70001920, 0x3003da0400076020, 0xae32001eb20000, 0xe2070009e510011a, 0x21000b704001b621, 0x8b70000c00000, 0x24a610030b530036, 0xa030031a240030a6, 0x2002de42001ab400, 0x2bb71002ab73000, 0x3a700029b6100166, 0x1400051050045100, 0x2df63001c73000, 0x39f020015a720041, 0xb500037b70003e60, 0x4002e203000af650, 0x126060015b30002, 0xfb52000b0000030b, 0x70002fa640028b72, 0x8a50001632100, 0x39f0300197030000, 0xb600018b600014a0, 0x30027b72001b1000, 0x26b610014604000, 0xe707002de520023a, 0x1300327350025b73], fw [0x40a07001eb7000, 0x2ca120006a51002a, 0x2030006340000760, 0x40041b70000af150, 0x91050040605001, 0xb6060043e03000c1, 0x100256240038e04, 0x42303003fb4000, 0x2fb02002ba61002a, 0xa2300166040038f0, 0x20029a51000a5010, 0x373030009f64000, 0xea21003c6060008a, 0x200024221002de43, 0x3bb03000af6400, 0x9e500028a62002e, 0xb010016b50001110, 0x15a60002a1000, 0x16a710009506002, 0x7a62001b70300435, 0x26a51000ae64, 0x3a2050025a6300, 0x1d1020039e03000e, 0x2040007b70002cb5, 0xe0000032b620, 0x38a020009f51000, 0xa102002c320002fa, 0x7000206160032a74], fw [0x35b52003661000, 0x35a64001db720002, 0x103000a5050008b5, 0x23b03001da720, 0x43f04000ba21004, 0x5b60003e603002ca, 0x60003b3210032b02, 0x31321002522100, 0x1f6140034f63000a, 0xf0200095040018b7, 0x2105002df030, 0x34b420009f21002, 0xca400034a530031b, 0x60002ea710019a03, 0x37b600030b7300, 0x27b60002de130025, 0xa210012321002df2, 0x23707002aa700, 0x176030040205000, 0xa106001d203000e1, 0x402060008b30, 0x2a6050034e4300, 0x187210024a600034, 0xf020033a300034e5, 0x3003440100067210, 0x46e500034e50003, 0x3b52002fb72000e7, 0x5003b7400033a63], fw [0x32a72000510400, 0x127030039e620033, 0xb7200077050034e2, 0x10034f610038e630, 0x91000034f30001, 0x96040033b60002cb, 0x70001fa600039f63, 0x94050008a1000, 0x181000027a600036, 0xb710007603003161, 0x30a63000af340, 0x1b2040002a31003, 0x3a500000310000da, 0x60000ae150038b52, 0x1b50001da6200, 0x3c605001c7100011, 0x2210008a30001e70, 0x50021a6000461000, 0x1b2210020627000, 0x3a3000377050001a, 0x3200241000000604, 0x34f32004734000, 0xa130034f52002f, 0xa620009f310037b2, 0x30001b600015a300, 0xb10001fa72000, 0xc105002ca700009e, 0x640036a610036b63], fw [0x33a62000bb7000, 0x1ea600037b730005, 0x70300183400036b7, 0x30035b720013e530, 0x39e120023100003, 0x6b600038e530005a, 0x2100246150034e41, 0x39f64000010000, 0x2a7030038e240038, 0xf640013100001ab5, 0x34e62002c7400, 0x1fb30002fb70003, 0x9604002fb60000ae, 0x160004a300003a43, 0x7a03002ca3000, 0x39e52003a2070034, 0xe400034b62001834, 0x10038e1300051020, 0x436060014100001, 0xea3000363040009e, 0x650024b410024b61, 0x47b50003671300, 0x17020038f120040, 0xa03000a4060029a5, 0xdb600039f620, 0x2de400003b50003, 0x8f630027320001ea, 0x40001da52002e605], fw [0xab04001310500, 0x2eb410034f50002e, 0xb710019705004710, 0xaf24003cb230, 0x34e31002b615000, 0x9f530047b7000091, 0x3000a5030000a60, 0x1ea200033a6000, 0x39e140008a31000a, 0x1050038e54003d60, 0x3003bb230025a710, 0x43f03001ba04000, 0xdb700024a71001ab, 0x700038e62000b221, 0x39e600028a3000, 0xa5000034a52003a, 0xb230028621000ae0, 0x2000af600007a130, 0x18a300018a72001, 0x210000095030006b, 0x60001da030009104, 0x2500000b60500, 0x9f320038b62001f, 0x100000a7040007a7, 0x25a030000b700, 0x313600006a53000, 0xaf520016a300013f, 0x5300233070046f20], fw [0x346400031b2100, 0x2e606000c103001b, 0x3030031b70000af1, 0x2003ca7300146050, 0x27240001602003, 0xaa030040a04003ba, 0x730021b70002f605, 0xd1000039e3400, 0x1eb300015b700036, 0x615003ea600012b2, 0x10042b730034e020, 0x25a510001704000, 0xaa32003aa73000c1, 0x4002e6150040b23, 0x745002fa6000, 0xa50600256050019, 0x2050027b300017b6, 0x34a60003b7030, 0x16a600038a12000, 0x8a700019607003c1, 0x317050018740, 0x3fb730043e0200, 0x2fa030009505000a, 0xe520012b700009b4, 0xaf63001aa300, 0xa1030019605002, 0xb705002bb400037a, 0x630036a230035a62], fw [0x46e60000ae6200, 0x94060038e500030, 0xb600019a050000b2, 0x10030a710042b600, 0x39a500039f50000, 0xb100002160400047, 0x2400037210009f30, 0x2b510012a7000, 0x10704000ea530002, 0xa6300146060014a0, 0x50042a63000e6010, 0x307040024603000, 0x9b600031615002c7, 0x200009e320040a73, 0xa504000da4200, 0x14a04003e1000001, 0xb520015a500044b6, 0x16b600001a630, 0x43e540018a61003, 0xc6070000b63000ca, 0x310000a71002ea03, 0x9a30002ea2100, 0x9501003fa230014, 0x205000f704002070, 0x3000da7000171050, 0x206030014204001, 0x2706002db400031b, 0x41000ba530021a70], fw [0x6a750027b7000, 0x1310400072030001, 0xb720001b300009f2, 0xb6030000b230, 0x3b100000e603001, 0x7a20003a606001fa, 0x70003bb700047b60, 0xe7060009f5000, 0x5b4100095020008, 0x724000a730001bb0, 0x30005a5200207050, 0x39100003a100000, 0x4b500003b530004a, 0x630003a640007745, 0x14b71001160400, 0x17b40000af30003f, 0xb700010204003a60, 0x70045a630042b400, 0x67410043e34003, 0x1a71000ab02002de, 0x3000a401001ab20, 0x28a40002aa0300, 0x10a040010604001d, 0xb7100457300000b0, 0x3000ba700013e650, 0x38f030046b50002, 0xf70400406030044b, 0x70002df400025a70], fw [0x15a70001260300, 0x9e40000f2020025, 0xb700012a53002f70, 0x200297100011a430, 0x1da410013505002, 0x1a500009e43001db, 0x700009e530009401, 0x38e03002bb6000, 0x381000008b510008, 0xa630002720003670, 0x50010a430039e040, 0xfa020002610002, 0x77200008b100038f, 0x600004a50000fb60, 0x12a71001d10000, 0x13102002ca500023, 0xb0700106050007a2, 0x100426250007b230, 0x1ab300036100003, 0xb3050007a61003d6, 0x500436040003100, 0x15604001230300, 0x46e3400007030012, 0xb03001a312000972, 0x100406040003b700, 0x46f300004704003, 0x8e600034e600006b, 0x630033a71000f100], fw [0x3f703000770300, 0x6b230006a71000a, 0x40000212210028a2, 0x1000e704002e6040, 0x3e614000e746000, 0x9a50003d615003c6, 0x30000615000af13, 0x44b400009f6200, 0x17102000d735003d, 0x604001aa20004635, 0x603000b7030, 0x45740000ab52000, 0x5b610009e6200106, 0x210015a310021a21, 0xaa630034f4000, 0x2f33100142250014, 0xa530009e60003aa0, 0x40002a610030b500, 0x9f630027a70001, 0x1a600004b700003b, 0x73001fb600041730, 0x17104003070300, 0x44b30000e606000a, 0xe53002e100000070, 0x50009a53000ae630, 0xa4040001a62000, 0xea0500146250042b, 0x70000b7410000a73], fw [0x3ba610028b7000, 0x246040033a70000a, 0xe24003b303000af1, 0x4002da50000eb730, 0x2cb60001aa42000, 0xb20000ea1500237, 0x400076210014713, 0x5a51003a60300, 0x1ba21000db020041, 0xb40002de200043f0, 0x6000da640009e420, 0x216030040207001, 0xc1050019a53003a6, 0x5003a206000ba03, 0x8b71000940000, 0x9f61000cb41003b, 0xa710006b700003b4, 0x4a600003a630, 0xca530001a30002, 0x51000018a5300465, 0xaf320007b73, 0x8a60000af6200, 0x1e22000117030028, 0x10000116030009e5, 0x20045b300043e060, 0x3bb21000bb23000, 0xc500003d204000ba, 0x650016610001da40], fw [0xaf50001ea4200, 0x2f6030002102001d, 0xa4300317600041b3, 0x1aa6000256040, 0x39e500010715000, 0xf7340031b300041b, 0x600043a02000cb01, 0x15a21001420700, 0x1100002de50000b, 0xb730003a50001270, 0x4000ae54000ae120, 0x203030018a50000, 0xe2050008a61003b3, 0x40003fa610036703, 0x45b40001ca3100, 0x9e41002a6040046, 0xb60000ab12000ba6, 0x27a500041a720, 0x7a63000e605003, 0x3b50001863000207, 0x600301000003b30, 0xea03003aa0500, 0x3bb4000072210027, 0xa200034a02001ba5, 0x3003fb600006a730, 0x3b210008b60003, 0x9f600037b03001c1, 0x30027b500010603], fw [0xca51000ae5000, 0x6100003a6040023, 0x7030040a05000d30, 0x200016240012b130, 0x11b230013a52004, 0xa060012a250022a, 0x420011a640000635, 0x3da70001b60700, 0x2b1000015621000b, 0xb60002b605003950, 0x2df5000207040, 0x2f602000ba63000, 0xd6040010b6300157, 0x24000fb520015704, 0x42b030010a2400, 0x8b20000fa600003, 0xb10001da60001474, 0x6000ae340043f050, 0x21a230016b70001, 0x16050020a5300402, 0x3000eb230042100, 0x196060025a6000, 0x27704000aa620009, 0xe31000db72001832, 0x1002cb300014a070, 0x13713001eb40000, 0x632100127460016a, 0x310011715000cb61], fw [0x1a500018a2500, 0x46040038f500003, 0x6310013f63000673, 0x15100001db400, 0x25603001b746001, 0x7a520011a700033b, 0x700026103003aa07, 0x1aa700016b5100, 0x16a62002f6040001, 0xa60001a735002e60, 0x30027a3000003030, 0x34b610038b03000, 0x4b30002e6210006b, 0x300019741000a101, 0x4b60002071300, 0x15b5100211000015, 0xa63000e2210014b1, 0x30001b7000161000, 0x23215000b203001, 0x4a25002f7050023a, 0x530018741000ea13, 0x1a70000e20300, 0x2e7040018b300036, 0xb040000a24000261, 0x4001e60500177130, 0xda620006a30000, 0xfb70003360400236, 0x15001e6200016734], fw [0x341000006a2400, 0xd6050043e04001d, 0x721001a330000763, 0x50006750000a3040, 0x1fb50001bb13000, 0x4a70001a220000af, 0x4001ba75002a221, 0x20b03001672100, 0x402040016a510024, 0xa70002aa13002721, 0x2001fa500007a600, 0x45b700006631004, 0x6f500003b60001ab, 0x62001da500013b60, 0x1aa740012b7300, 0x97200011b730016, 0x714002a621004310, 0x2360300106060, 0xb621000a100000, 0x4a720027a120003a, 0x72000e6040026a31, 0x95000019b6300, 0x56130025a230019, 0xa25001c724004060, 0x7000210400146030, 0x23706000ae60001, 0xb73000fb720010b, 0x41002f3020018b63], fw [0x1fb51002562100, 0x9a6200102210021, 0x703001fa63002273, 0x50024621001ab600, 0x1eb12000f604001, 0x6b30001ea6400143, 0x130031b40001aa40, 0x18b73003a20300, 0x1db530020b70002d, 0xe6000237050046e2, 0x1da64000ca020, 0x10a030021203004, 0x77400013a500003a, 0x400012a230011a63, 0x38e020016b7100, 0x8a72002cb200014, 0x6150021741002661, 0x51030033a200, 0x207460019603003, 0x4a310017a50003bb, 0x6000453300010a23, 0x3d606000fa6200, 0x7a740006b40001c, 0xb510008614002c21, 0x4001d623002ca420, 0x15b710028221000, 0x3a6000436030014b, 0x73001e7350042705], fw [0x102030014a230, 0x377030012705001, 0x7050039603003b7, 0x210019b730018b21]]
def PTl8 : List ℕ := [fw [0xe510000f2000, 0xf500000f610000, 0xe610000f620000b4, 0xa520000e420, 0xe520000403000, 0x713000050100004, 0x60000e500000e21, 0x5030000f6000, 0xa2000005050000, 0xe400000f52000010, 0x20000f0300005020, 0x1040000f21000, 0xf400000e6500004, 0x50000f230000e64, 0xe10000050400, 0xf1300001050000, 0xf6400005060000f5, 0x30000e5300001000, 0xe200000f10000, 0xf5400000000000e, 0x540000f410000f51, 0x4020000f6500, 0x40400001030000, 0xf430000a61000060, 0x300005000000f420, 0xe630000101000, 0x4000000e1300001, 0x600004010000e62], fw [0xe230, 0xa500000e43000, 0xe600000b600000e, 0x410000e030000f63]]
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
theorem h_2_0_1 : span (Z 2) 1 0 = true := by decide +kernel
theorem z_2 : span (Z 2) 1 0 = true := h_2_0_1
set_option maxRecDepth 1000000 in
theorem h_3_0_12 : span (Z 3) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_12_12 : span (Z 3) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_24_1 : span (Z 3) 1 24 = true := by decide +kernel
theorem j_3_0_24 : span (Z 3) 24 0 = true := @span_join (Z 3) 12 0 12 h_3_0_12 h_3_12_12
theorem j_3_0_25 : span (Z 3) 25 0 = true := @span_join (Z 3) 24 0 1 j_3_0_24 h_3_24_1
theorem z_3 : span (Z 3) 25 0 = true := j_3_0_25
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
theorem h_4_156_1 : span (Z 4) 1 156 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_24 : span (Z 4) 24 96 = true := @span_join (Z 4) 12 96 12 h_4_96_12 h_4_108_12
theorem j_4_120_24 : span (Z 4) 24 120 = true := @span_join (Z 4) 12 120 12 h_4_120_12 h_4_132_12
theorem j_4_144_13 : span (Z 4) 13 144 = true := @span_join (Z 4) 12 144 1 h_4_144_12 h_4_156_1
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_61 : span (Z 4) 61 96 = true := @span_join (Z 4) 48 96 13 j_4_96_48 j_4_144_13
theorem j_4_0_157 : span (Z 4) 157 0 = true := @span_join (Z 4) 96 0 61 j_4_0_96 j_4_96_61
theorem z_4 : span (Z 4) 157 0 = true := j_4_0_157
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
theorem h_5_744_10 : span (Z 5) 10 744 = true := by decide +kernel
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
theorem j_5_720_34 : span (Z 5) 34 720 = true := @span_join (Z 5) 24 720 10 j_5_720_24 h_5_744_10
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_384_96 : span (Z 5) 96 384 = true := @span_join (Z 5) 48 384 48 j_5_384_48 j_5_432_48
theorem j_5_480_96 : span (Z 5) 96 480 = true := @span_join (Z 5) 48 480 48 j_5_480_48 j_5_528_48
theorem j_5_576_96 : span (Z 5) 96 576 = true := @span_join (Z 5) 48 576 48 j_5_576_48 j_5_624_48
theorem j_5_672_82 : span (Z 5) 82 672 = true := @span_join (Z 5) 48 672 34 j_5_672_48 j_5_720_34
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_178 : span (Z 5) 178 576 = true := @span_join (Z 5) 96 576 82 j_5_576_96 j_5_672_82
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_370 : span (Z 5) 370 384 = true := @span_join (Z 5) 192 384 178 j_5_384_192 j_5_576_178
theorem j_5_0_754 : span (Z 5) 754 0 = true := @span_join (Z 5) 384 0 370 j_5_0_384 j_5_384_370
theorem z_5 : span (Z 5) 754 0 = true := j_5_0_754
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
theorem h_6_1824_12 : span (Z 6) 12 1824 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1836_12 : span (Z 6) 12 1836 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1848_12 : span (Z 6) 12 1848 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1860_12 : span (Z 6) 12 1860 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1872_12 : span (Z 6) 12 1872 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1884_12 : span (Z 6) 12 1884 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1896_12 : span (Z 6) 12 1896 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1908_12 : span (Z 6) 12 1908 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1920_12 : span (Z 6) 12 1920 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1932_12 : span (Z 6) 12 1932 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1944_12 : span (Z 6) 12 1944 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1956_12 : span (Z 6) 12 1956 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1968_12 : span (Z 6) 12 1968 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1980_12 : span (Z 6) 12 1980 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1992_12 : span (Z 6) 12 1992 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2004_12 : span (Z 6) 12 2004 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2016_12 : span (Z 6) 12 2016 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2028_12 : span (Z 6) 12 2028 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2040_12 : span (Z 6) 12 2040 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2052_12 : span (Z 6) 12 2052 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2064_12 : span (Z 6) 12 2064 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2076_12 : span (Z 6) 12 2076 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2088_12 : span (Z 6) 12 2088 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2100_12 : span (Z 6) 12 2100 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2112_12 : span (Z 6) 12 2112 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2124_12 : span (Z 6) 12 2124 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2136_12 : span (Z 6) 12 2136 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2148_12 : span (Z 6) 12 2148 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2160_12 : span (Z 6) 12 2160 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2172_12 : span (Z 6) 12 2172 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2184_5 : span (Z 6) 5 2184 = true := by decide +kernel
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
theorem j_6_1824_24 : span (Z 6) 24 1824 = true := @span_join (Z 6) 12 1824 12 h_6_1824_12 h_6_1836_12
theorem j_6_1848_24 : span (Z 6) 24 1848 = true := @span_join (Z 6) 12 1848 12 h_6_1848_12 h_6_1860_12
theorem j_6_1872_24 : span (Z 6) 24 1872 = true := @span_join (Z 6) 12 1872 12 h_6_1872_12 h_6_1884_12
theorem j_6_1896_24 : span (Z 6) 24 1896 = true := @span_join (Z 6) 12 1896 12 h_6_1896_12 h_6_1908_12
theorem j_6_1920_24 : span (Z 6) 24 1920 = true := @span_join (Z 6) 12 1920 12 h_6_1920_12 h_6_1932_12
theorem j_6_1944_24 : span (Z 6) 24 1944 = true := @span_join (Z 6) 12 1944 12 h_6_1944_12 h_6_1956_12
theorem j_6_1968_24 : span (Z 6) 24 1968 = true := @span_join (Z 6) 12 1968 12 h_6_1968_12 h_6_1980_12
theorem j_6_1992_24 : span (Z 6) 24 1992 = true := @span_join (Z 6) 12 1992 12 h_6_1992_12 h_6_2004_12
theorem j_6_2016_24 : span (Z 6) 24 2016 = true := @span_join (Z 6) 12 2016 12 h_6_2016_12 h_6_2028_12
theorem j_6_2040_24 : span (Z 6) 24 2040 = true := @span_join (Z 6) 12 2040 12 h_6_2040_12 h_6_2052_12
theorem j_6_2064_24 : span (Z 6) 24 2064 = true := @span_join (Z 6) 12 2064 12 h_6_2064_12 h_6_2076_12
theorem j_6_2088_24 : span (Z 6) 24 2088 = true := @span_join (Z 6) 12 2088 12 h_6_2088_12 h_6_2100_12
theorem j_6_2112_24 : span (Z 6) 24 2112 = true := @span_join (Z 6) 12 2112 12 h_6_2112_12 h_6_2124_12
theorem j_6_2136_24 : span (Z 6) 24 2136 = true := @span_join (Z 6) 12 2136 12 h_6_2136_12 h_6_2148_12
theorem j_6_2160_24 : span (Z 6) 24 2160 = true := @span_join (Z 6) 12 2160 12 h_6_2160_12 h_6_2172_12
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
theorem j_6_1824_48 : span (Z 6) 48 1824 = true := @span_join (Z 6) 24 1824 24 j_6_1824_24 j_6_1848_24
theorem j_6_1872_48 : span (Z 6) 48 1872 = true := @span_join (Z 6) 24 1872 24 j_6_1872_24 j_6_1896_24
theorem j_6_1920_48 : span (Z 6) 48 1920 = true := @span_join (Z 6) 24 1920 24 j_6_1920_24 j_6_1944_24
theorem j_6_1968_48 : span (Z 6) 48 1968 = true := @span_join (Z 6) 24 1968 24 j_6_1968_24 j_6_1992_24
theorem j_6_2016_48 : span (Z 6) 48 2016 = true := @span_join (Z 6) 24 2016 24 j_6_2016_24 j_6_2040_24
theorem j_6_2064_48 : span (Z 6) 48 2064 = true := @span_join (Z 6) 24 2064 24 j_6_2064_24 j_6_2088_24
theorem j_6_2112_48 : span (Z 6) 48 2112 = true := @span_join (Z 6) 24 2112 24 j_6_2112_24 j_6_2136_24
theorem j_6_2160_29 : span (Z 6) 29 2160 = true := @span_join (Z 6) 24 2160 5 j_6_2160_24 h_6_2184_5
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
theorem j_6_1824_96 : span (Z 6) 96 1824 = true := @span_join (Z 6) 48 1824 48 j_6_1824_48 j_6_1872_48
theorem j_6_1920_96 : span (Z 6) 96 1920 = true := @span_join (Z 6) 48 1920 48 j_6_1920_48 j_6_1968_48
theorem j_6_2016_96 : span (Z 6) 96 2016 = true := @span_join (Z 6) 48 2016 48 j_6_2016_48 j_6_2064_48
theorem j_6_2112_77 : span (Z 6) 77 2112 = true := @span_join (Z 6) 48 2112 29 j_6_2112_48 j_6_2160_29
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_192 : span (Z 6) 192 1152 = true := @span_join (Z 6) 96 1152 96 j_6_1152_96 j_6_1248_96
theorem j_6_1344_192 : span (Z 6) 192 1344 = true := @span_join (Z 6) 96 1344 96 j_6_1344_96 j_6_1440_96
theorem j_6_1536_192 : span (Z 6) 192 1536 = true := @span_join (Z 6) 96 1536 96 j_6_1536_96 j_6_1632_96
theorem j_6_1728_192 : span (Z 6) 192 1728 = true := @span_join (Z 6) 96 1728 96 j_6_1728_96 j_6_1824_96
theorem j_6_1920_192 : span (Z 6) 192 1920 = true := @span_join (Z 6) 96 1920 96 j_6_1920_96 j_6_2016_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_1536_384 : span (Z 6) 384 1536 = true := @span_join (Z 6) 192 1536 192 j_6_1536_192 j_6_1728_192
theorem j_6_1920_269 : span (Z 6) 269 1920 = true := @span_join (Z 6) 192 1920 77 j_6_1920_192 j_6_2112_77
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_1536_653 : span (Z 6) 653 1536 = true := @span_join (Z 6) 384 1536 269 j_6_1536_384 j_6_1920_269
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_0_2189 : span (Z 6) 2189 0 = true := @span_join (Z 6) 1536 0 653 j_6_0_1536 j_6_1536_653
theorem z_6 : span (Z 6) 2189 0 = true := j_6_0_2189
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
theorem h_7_1176_12 : span (Z 7) 12 1176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1188_12 : span (Z 7) 12 1188 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1200_12 : span (Z 7) 12 1200 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1212_12 : span (Z 7) 12 1212 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1224_12 : span (Z 7) 12 1224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1236_12 : span (Z 7) 12 1236 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1248_12 : span (Z 7) 12 1248 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1260_12 : span (Z 7) 12 1260 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1272_12 : span (Z 7) 12 1272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1284_12 : span (Z 7) 12 1284 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1296_12 : span (Z 7) 12 1296 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1308_12 : span (Z 7) 12 1308 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1320_12 : span (Z 7) 12 1320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1332_12 : span (Z 7) 12 1332 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1344_9 : span (Z 7) 9 1344 = true := by decide +kernel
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
theorem j_7_1176_24 : span (Z 7) 24 1176 = true := @span_join (Z 7) 12 1176 12 h_7_1176_12 h_7_1188_12
theorem j_7_1200_24 : span (Z 7) 24 1200 = true := @span_join (Z 7) 12 1200 12 h_7_1200_12 h_7_1212_12
theorem j_7_1224_24 : span (Z 7) 24 1224 = true := @span_join (Z 7) 12 1224 12 h_7_1224_12 h_7_1236_12
theorem j_7_1248_24 : span (Z 7) 24 1248 = true := @span_join (Z 7) 12 1248 12 h_7_1248_12 h_7_1260_12
theorem j_7_1272_24 : span (Z 7) 24 1272 = true := @span_join (Z 7) 12 1272 12 h_7_1272_12 h_7_1284_12
theorem j_7_1296_24 : span (Z 7) 24 1296 = true := @span_join (Z 7) 12 1296 12 h_7_1296_12 h_7_1308_12
theorem j_7_1320_24 : span (Z 7) 24 1320 = true := @span_join (Z 7) 12 1320 12 h_7_1320_12 h_7_1332_12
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
theorem j_7_1152_48 : span (Z 7) 48 1152 = true := @span_join (Z 7) 24 1152 24 j_7_1152_24 j_7_1176_24
theorem j_7_1200_48 : span (Z 7) 48 1200 = true := @span_join (Z 7) 24 1200 24 j_7_1200_24 j_7_1224_24
theorem j_7_1248_48 : span (Z 7) 48 1248 = true := @span_join (Z 7) 24 1248 24 j_7_1248_24 j_7_1272_24
theorem j_7_1296_48 : span (Z 7) 48 1296 = true := @span_join (Z 7) 24 1296 24 j_7_1296_24 j_7_1320_24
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
theorem j_7_1152_96 : span (Z 7) 96 1152 = true := @span_join (Z 7) 48 1152 48 j_7_1152_48 j_7_1200_48
theorem j_7_1248_96 : span (Z 7) 96 1248 = true := @span_join (Z 7) 48 1248 48 j_7_1248_48 j_7_1296_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_192 : span (Z 7) 192 960 = true := @span_join (Z 7) 96 960 96 j_7_960_96 j_7_1056_96
theorem j_7_1152_192 : span (Z 7) 192 1152 = true := @span_join (Z 7) 96 1152 96 j_7_1152_96 j_7_1248_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_384 : span (Z 7) 384 768 = true := @span_join (Z 7) 192 768 192 j_7_768_192 j_7_960_192
theorem j_7_1152_201 : span (Z 7) 201 1152 = true := @span_join (Z 7) 192 1152 9 j_7_1152_192 h_7_1344_9
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_585 : span (Z 7) 585 768 = true := @span_join (Z 7) 384 768 201 j_7_768_384 j_7_1152_201
theorem j_7_0_1353 : span (Z 7) 1353 0 = true := @span_join (Z 7) 768 0 585 j_7_0_768 j_7_768_585
theorem z_7 : span (Z 7) 1353 0 = true := j_7_0_1353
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
theorem h_8_60_12 : span (Z 8) 12 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_72 : span (Z 8) 72 0 = true := @span_join (Z 8) 48 0 24 j_8_0_48 j_8_48_24
theorem z_8 : span (Z 8) 72 0 = true := j_8_0_72
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 100 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (44 : ℕ).testBit i.val, fun i => (45 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_107525__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_107525__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789792615507312370040936027127808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789792615507312370040936027127808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107525__k10.upper, PEqualNP.Outside.V_meta_107525__k10.lower⟩
