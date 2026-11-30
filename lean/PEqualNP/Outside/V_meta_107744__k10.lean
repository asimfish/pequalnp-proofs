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
namespace PEqualNP.Outside.V_meta_107744__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xffffeec0e0c0e0c0) 64) 0xff00000000000000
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
def rowsT : List ℕ := [76, 68, 66, 48, 40, 24, 6, 92, 69, 67, 49, 41, 25, 7, 104, 76, 73, 50, 42, 26, 13, 108, 84, 74, 51, 43, 27, 14, 85, 75, 52, 44, 28, 15, 92, 82, 53, 45, 29, 22, 100, 83, 54, 46, 30, 23, 101, 89, 55, 47, 31, 29, 104, 90, 69, 96, 73, 30, 108, 91, 85, 97, 74, 31, 98, 97, 98, 75, 38, 99, 98, 99, 80, 39, 99, 100, 81, 41, 101, 101, 82, 42, 104, 83, 43, 108, 84, 45, 85, 46, 88, 47, 89, 48, 90, 49, 91, 50, 92, 51, 77, 70, 70, 56, 56, 56, 70, 93, 71, 71, 57, 57, 57, 71, 105, 78, 77, 58, 58, 58, 77, 109, 86, 78, 59, 59, 59, 78, 87, 79, 60, 60, 60, 79, 94, 86, 61, 61, 61, 86, 102, 87, 62, 62, 62, 87, 103, 93, 63, 63, 63, 93, 106, 94, 77, 112, 105, 94, 110, 95, 93, 113, 106, 95, 102, 105, 114, 107, 102, 103, 106, 115, 112, 103, 107, 116, 113, 105, 109, 117, 114, 106, 120, 115, 107, 124, 116, 109, 117, 110, 120, 111, 121, 112, 122, 113, 123, 114, 124, 115]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x99, 0x998f6aab94fe2723, 0x7317f8199998f6aa, 0xb94fe27237113f00], fw [0xb4, 0xa1b06fdce377f8e3, 0xfcea346b4a1b06fd, 0xca273e8a2f8e2244], fw [0x40, 0xbe0ca319e6ffffff, 0x8f1a3c740be0ca10, 0x964f7df7d870a1c3], fw [0x55, 0xeb6644adf7f9c77e, 0xfbfdcb955eb62008, 0xcf3e9867aebdd8b1], fw [0xff, 0x56d9984baafbefdd, 0x74e1cb8ff5491100, 0x9a2db6dd554a14a8], fw [0xff, 0xfffffff65975d71c, 0x72e5c38aaab6eef7, 0x24934d30c3264c18], fw [0xff, 0xffffffffff8e38e3, 0x8f1e3c75556dddef, 0x7df0c30c30e1c387]]
def NN : ℕ → ℕ
  | 3 => 6
  | 4 => 52
  | 5 => 344
  | 6 => 1537
  | 7 => 1168
  | 8 => 70
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x93b3bd636c9b4a49, 0x3f6432e62d49ab11, 0x203ba69b131a62b1]]
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffcedf7bfd250d7d, 0xfb87444ffaa28f06, 0xf7ef3aa4f73bede5, 0xf150fe4af0a02346, 0xe8095fc2e45aa86a, 0xe3502296e140ad6e, 0xdcbe87a0d9fef610, 0xcd9dd937c638ae46, 0xbcc259efb4091634, 0xb2bdd852b0685621, 0xaf909639a813a3ed, 0x9894ef048d423eb4, 0x8c06464485aa698d, 0x833da0087b87875f, 0x765cd7fc731b7fcf, 0x6eaea51d6e151cf4, 0x6958cd1264958c1b, 0x5bca509b4eb790ec, 0x4d047e854a3040c7, 0x439285554316a901, 0x3f6e9e8b3eed7ebd, 0x3e0db5ab3e0332ca, 0x3539c118326465e5, 0x2eee158b1ed671c1, 0x161134cd15e2dc18, 0x38334ba02a44556]]
def HTl5 : List ℕ := [fw [0x3288598c2ef88130, 0x2ee9dc482d979850, 0x2d77cee62d32391c, 0x2c9dd5072b62f503, 0x2add061429c379ac, 0x2748f7fc26a68907, 0x257bde802514f7c6, 0x2514bcd424c3a3bd, 0x22e115ae2236a66e, 0x223381a32214a5e3, 0x21ee488a21308816, 0x210bcab72101ab66, 0x20afebfa208798b3, 0x2032921c1f830683, 0x1df49dfa1dd0691f, 0x1c69938f1c3339e1, 0x1c0611251b45987b, 0x1a53ddf219e83d82, 0x17c09afe1767c6a7, 0x16a40f4614eba34d, 0x147e9182144afbac, 0x141904fb1253e36c, 0x11fdf9f311ec4d1c, 0x11c3bb5c10907cf5, 0x1055673e1022e563, 0xfc5441c0f54f7e8, 0xe4f429b0e10d090, 0xda5f3900d44bcc7, 0xafa29420723c3cb, 0x6a1a99903cc4e66, 0x245ffb201c7d870, 0x155c18c00ab63d8], fw [0x6879a2bc68024fd7, 0x67a26cbe679a7962, 0x675f2b416620388e, 0x65e6baa16528b27d, 0x63f853396335aead, 0x631b64675e3887c2, 0x5d79209c5d6e2ec5, 0x5d5704e25d1e9237, 0x5ca9448a5b104b33, 0x597e22f359148531, 0x58e2afb7584f94cb, 0x567b450755103d91, 0x541f6ec052edd56c, 0x50100dca4fd6a4b7, 0x4ef014344ea4951a, 0x4e068e594d93316c, 0x4d2d925d4c6f6c1a, 0x4c5a6f4c4c55d21e, 0x4bf36e234a5150a8, 0x49b0ca5d498d47c0, 0x487179c647c4c07d, 0x470aaabe45cb2675, 0x458219964564f678, 0x450a412944969c4a, 0x447c08f944436422, 0x4441302b432969c2, 0x428e620f40938696, 0x3c8e612a3b8c0944, 0x3a01cd75377c7d43, 0x36500161360061c8, 0x3576e06f331c67fa, 0x32c81ff432a08ba6], fw [0x99075bee98b0257f, 0x97f630a6979d8692, 0x950d0bbd950221b8, 0x934b524892e36e18, 0x91d6233e91aee347, 0x907a42378fb6073f, 0x8f1781ba8efa7e61, 0x8dd6305d8cd27d84, 0x8c315c0c8a70f84d, 0x8a5569918a39f64f, 0x8a19111189984513, 0x881ed1a987eb342c, 0x87cc6ab687369966, 0x868da9ee850cd934, 0x8425c0d381cc43d8, 0x7eaea5cc7e8ccc29, 0x7d929ce17d04f3a4, 0x7ccc21597b85ba30, 0x7b4cbbf77a6ad401, 0x796ce51579225874, 0x775f8e6e76f918b1, 0x766c53b1758648f3, 0x75344c3274f6ffe0, 0x744ae3fc73dccbbf, 0x73a6721173977d60, 0x7389c9ca7305a910, 0x714caa407022912d, 0x6fe0d0cd6f5b7c3c, 0x6f3e73606f2780fb, 0x6e09bc126cc277ae, 0x6baa81ab6a2f1558, 0x698e20e068d60441], fw [0xbbcf9d6fbb730004, 0xbb2242f8b9e43f44, 0xb9714843b92085aa, 0xb6ac6b04b67169b5, 0xb648e4c9b5c290eb, 0xb5894851b4ec58cc, 0xb4c9113bb4b80b17, 0xb4a51b52b45a08c7, 0xb3d5ef78b347358d, 0xb339e658b1f163f7, 0xb02e84feb01ed075, 0xaf40ad92af10bc14, 0xaf05e651ae8098f2, 0xad971a9ead58eed5, 0xad3ff061ac614866, 0xac4c3c94ac3ebe88, 0xaa8393a2aa51bdc2, 0xaa07b164a9892fc9, 0xa930d115a676f101, 0xa5df18a1a55cfe6f, 0xa4a93742a35959a9, 0xa337fc63a287a33c, 0xa247baf7a1dcc75e, 0xa0af0098a00742c7, 0x9ff238c69fde5b27, 0x9e1df9149e11c310, 0x9dd9a98e9d29eefb, 0x9cd0b4699cd09ff0, 0x9ca2473b9c15a30c, 0x9bdc9aed9b597c6d, 0x9a8db00099f7f95f, 0x99580192994ce319], fw [0xeeb816a7ee40ad0a, 0xed857650ecaef022, 0xeb1126f4eb010bfa, 0xeadab070e7791d49, 0xe6a79b8fe6801553, 0xe1a0d749e0dae0ef, 0xe0990e15e011f62c, 0xe0099224df63f607, 0xdeacd8bcde2cbc54, 0xddfdb060db4e750e, 0xd8584065d8580573, 0xd81605c6d74485a8, 0xd630cbeed627e395, 0xd4eb1d36d31ed58e, 0xd2fa58e4d24ced8a, 0xd0ca9013d024ac3f, 0xcf09a5d3ce641edd, 0xce456ad6cde20a91, 0xcd52ac7fccef2cd0, 0xccdd5ab1cc0a7787, 0xcbed8df2caab0f46, 0xc9bc93b7c988d8b5, 0xc8a3d666c842718c, 0xc764e3b3c6e40340, 0xc55476f8c4903352, 0xc487ae5bc439aab5, 0xc2898930c2661fd4, 0xc0e969e1c0468126, 0xbfb972bdbe0093ce, 0xbd27bbdcbcf01dae, 0xbcdf4889bc8bbdf5, 0xbc57bf8fbbfb2abc], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffcd85ecfe7a6cbe, 0xfdea981ffd365916, 0xfc952d62fc29839b, 0xfc1259b8fb87444f, 0xf9ec7cb2f9e72990, 0xf8fb75e4f80c2b5a, 0xf7927363f75a11de, 0xf73c8830f671dd81, 0xf5c25d05f4f0d4b6, 0xf30d175af30acb98, 0xf200a420f0d47772, 0xf02d4872efb24a47]]
def HTl6 : List ℕ := [fw [0xacf7b200ac66ba9, 0xa9eb1530a72d2f9, 0xa500fa809e5f3ba, 0x9bb8ea909b17d1f, 0x989bd260958c0d4, 0x9589038093de889, 0x93b512c08eaa3f4, 0x8e361b208d21f80, 0x8a6534308a172ed, 0x86f79880869d7f6, 0x80901710808ed81, 0x7b72e1507abec7e, 0x78c1027074a7da3, 0x72efc7c07168caf, 0x70ba3da06f1a94c, 0x6e8d70b06a7c437, 0x674e6380654560c, 0x645d2b6062df1eb, 0x5f860c205e05944, 0x5bbda2d05b93062, 0x5430f3f04dc060f, 0x4d27920047f220b, 0x47585f204520809, 0x42d629f03a66edf, 0x3a46b3d039c0c41, 0x391c1e20360ef4d, 0x35858a9033a7bfc, 0x2b74ae4022bfadf, 0x21ab74501a0181a, 0x1944a54018289f2, 0x14d9e0101391fd9, 0xe7714c006d964a], fw [0x174627a516d2daa1, 0x169d80fe16256ac4, 0x15f15cd215ab8430, 0x15ab4ca31558cbbb, 0x15491cbd151ae47c, 0x150875971505c125, 0x14e363e014ad25c9, 0x14a73518149eda6b, 0x149e9f791457ebef, 0x142c260b13cd00f9, 0x13c1c6c21304853d, 0x12f9368112f785f1, 0x1279abd9125141cd, 0x11c678bd11c1d78b, 0x11bd644811b77f0f, 0x119e8888117773a2, 0x11575da21154b13a, 0x11150ef511067ae1, 0x11033cd610ccf108, 0x10c34c961074af84, 0xfde6d8c0fbbb71f, 0xfb208da0fa9a119, 0xf7361b90f0b07ff, 0xeea192d0e5f4020, 0xdda0b960db7e096, 0xd7e809f0d7cb2a7, 0xd6af76b0d5b6439, 0xd4d2c570d101aca, 0xcbb31580c9fdf82, 0xc51dc910c4ad03d, 0xbd110930bc895d8, 0xb6946070b5cdfb3], fw [0x22880d3422858583, 0x22520299218c96d8, 0x2177f64b21605f9d, 0x21571cdc214eac0f, 0x20736cdb2057fcb5, 0x20483d2a2012750e, 0x200654161ffd20c4, 0x1ff8b2c81fc6c716, 0x1f86b1fe1f769f45, 0x1f6e76da1f20d497, 0x1ebe86ad1eb40203, 0x1eaf15391e77b30c, 0x1dd3c2081d9c4f13, 0x1d57437c1d321c01, 0x1d1c2e641d1c2c9e, 0x1d01b18b1cff65c9, 0x1cda9ca51ca7f2f0, 0x1c8e38dc1bf53e51, 0x1bc60b0b1b966aa3, 0x1b90cd121b46985d, 0x1af530411aecd7a8, 0x1aeb1ef61ac911a3, 0x1a7726b31a5e6dd2, 0x1a44c2ff1a3909a2, 0x19e251d419cd7806, 0x19c2692319c17aa2, 0x19a6e4781921f9c1, 0x191295aa18fd9499, 0x18777c751857d853, 0x1829947517f33e3c, 0x17adf940179a9144, 0x175c9689175c90f0], fw [0x2c7b93152c7833b4, 0x2c52c3452c1c6997, 0x2ba861902b977548, 0x2b7ba0962b6d9c24, 0x2b27e71d2b1b2d2d, 0x2ababd232a83fd9a, 0x2a7c6db22a30abdd, 0x2a172b0629c2201d, 0x29824f3f29517418, 0x294f14c628fba887, 0x28c0a13528acbbcf, 0x289eb8092870b63f, 0x285959cc28418488, 0x27df325027d173c2, 0x278733b0277bfebe, 0x2776521127538486, 0x271e79842714de4b, 0x2700c40d26d4b221, 0x26ccc56026c2b3ed, 0x26acabf1269841e9, 0x266c222526539c2d, 0x262593bd260b82c2, 0x25e733f8258d0f22, 0x257bde8025567e36, 0x2500c31424f3cf75, 0x24ee4aff248654ac, 0x2460e98b2446ac3a, 0x241ffb1323daa1f6, 0x23cd5595235c304d, 0x2304e98823006abb, 0x22f8425022e115ae, 0x22cb5af12297d7db], fw [0x37e93cd837debc18, 0x376c035337453fcb, 0x3720bbec370f78b6, 0x36f0d69736db9967, 0x369402973692d447, 0x364e3e6a3626ad3c, 0x35e2904135b905ce, 0x357a8d5a3577b454, 0x35747bfd355023eb, 0x354ef2fc349423ce, 0x345f716234400633, 0x343ed02b33fbb1b6, 0x33c5909933c3721a, 0x33b26b1c3399c6cc, 0x33899dfa32e8e537, 0x32b6ad8932714276, 0x3267507e3219738d, 0x3207a16e31e2dc9b, 0x31cc1ea631b0d469, 0x31a7f7a9319c366d, 0x313fcde2313e3d46, 0x311c863530a8ac35, 0x309319c5302f97a8, 0x2fe2cbb22fbb8bbb, 0x2fb41a562f0017e1, 0x2ec6d4792eb23af0, 0x2ea12c562e94324f, 0x2e68128b2dce1d23, 0x2dc568fd2da35f93, 0x2d9eca012d9dbd85, 0x2d7533f42d2be128, 0x2cefbfdb2cb359b7], fw [0x4198c63e417ad81e, 0x416a0ac0414f9c94, 0x40c3154b40af5c35, 0x4055f632404364d1, 0x402a5a403ffe0c33, 0x3ff9fdf93fc81fcc, 0x3fb613443fb4b846, 0x3f60875c3f56d6e6, 0x3f2ce32f3ef90d53, 0x3eecc6fd3ee8f3d7, 0x3eaad5db3e74e527, 0x3e6ee4603e0d9f27, 0x3dc9dbcf3db661dc, 0x3d9ecde63d9070fe, 0x3d837f6a3d7c55f4, 0x3d5c71243d576112, 0x3d0211f33cc63ad1, 0x3ca771023c6ecc65, 0x3c487d983c02bdc2, 0x3bf94ebf3be0e748, 0x3bcd0b703bc5aa92, 0x3baa13c33b8f9e82, 0x3b7ff4033b7d50c8, 0x3b7062473ae8d0a7, 0x3ae6624c3a851721, 0x3a6340e43a4f7eb9, 0x3a177f8f3a1563f3, 0x39db334d39b57707, 0x397e907a39172a65, 0x38ff5f5d38d48fce, 0x389fc11e3850ce6a, 0x38491c4b37fb5c6b], fw [0x4c26446c4bc0bfb3, 0x4baeed944b9169fa, 0x4b141a184af915dd, 0x4af645924adca1e6, 0x4acbfeb14ac03d14, 0x4aa486264a9a2dd8, 0x4a7e5aa749e3d8a2, 0x49d4fa3549c318db, 0x4976c88449519634, 0x490fd6a148f0f5f9, 0x48ba8a1548a091a1, 0x4875d8aa487179c6, 0x47edeae047da3ace, 0x478d794047756949, 0x475a261d4728d395, 0x46ffa91b46ea2a10, 0x46aa00f6468ddd73, 0x464c27e3462d6931, 0x4627d40d460527ac, 0x45e469c745d5ba0b, 0x45c3907545abf639, 0x4505f6f944ebd9ae, 0x44d4562f4491710b, 0x44455ad5442a4de8, 0x43dcd7ae43d71f79, 0x43913e4f43013211, 0x42f4e8a842e90285, 0x42e6efd342b2dcfc, 0x428f0897428a8bad, 0x426da4df42684847, 0x42681afe424a2e45, 0x4237176041b1676d], fw [0x56e812e856d6bc9d, 0x563be1c55616188b, 0x55febe2f55fe0f8d, 0x55e4cf5b5571784b, 0x5557a10e55157af9, 0x54dc910454a4e67a, 0x5496bc465448c783, 0x54338d4353f8d526, 0x53eee6d953cdd1af, 0x53c555ba53bcb019, 0x537d4d42535e4772, 0x53342c5952b1c3c6, 0x52b188d452978f56, 0x525d77bf5216fb0d, 0x51fc81b751f06871, 0x51ef519e5102e502, 0x50f41d5250ed5bbc, 0x506850125040e2cf, 0x4ffabd454ff769fa, 0x4fd6a4b74fce3f09, 0x4fbe0c3f4f4a8b29, 0x4f4a50374f3b512b, 0x4f27f8504f162631, 0x4f06affe4ef63f22, 0x4edd71e34e75bcee, 0x4e666d5c4e463db5, 0x4df599104d8fd3b1, 0x4d5976714d58b6f0, 0x4d247ea84cde849c, 0x4ccc98784ca874dc, 0x4c49496c4c3440c9, 0x4c33272f4c2b409a], fw [0x60d68ce560d4d720, 0x60afbeae60a36469, 0x608d85d560871162, 0x60747d27604d666a, 0x60449b8d60299a8f, 0x6025630c5fc1f34c, 0x5fae586d5fac73d2, 0x5f6fe9085f411b81, 0x5f2abef65e6baf6c, 0x5e66d0895e30487f, 0x5e2e68a15e16fb33, 0x5df353905dd99a72, 0x5dd735505d87408e, 0x5d7e6b9f5d539174, 0x5d0d448a5d0c755f, 0x5cada2d75c8d8b0e, 0x5c84589b5c4fee13, 0x5c4c5a535c014293, 0x5bcf512f5bc9a555, 0x5bbc973c5b522617, 0x5b1beb6d5b182c07, 0x5b096a715aadb42c, 0x5aad793a5a76fafc, 0x5a5968255a0be7c0, 0x59e4c1c559e21400, 0x597d512859355ba0, 0x5924f81e5903bf98, 0x587c2cde58351255, 0x57f35a6057d6f8ec, 0x57c85aa1578c327c, 0x57467b8f572aeadd, 0x5723e8b65721fa44], fw [0x6baa81ab6b251c4f, 0x6b0f9cd56b0714a5, 0x6af51b026af02578, 0x6aeeaff26abddd28, 0x6a9d6bf96a44d5dc, 0x699a9c86695e1927, 0x69567c936945da33, 0x6911851268cc718f, 0x68b8e0d3689f54cf, 0x68706d8d683f6b4f, 0x682f65e868229edb, 0x678cdf6a67754da5, 0x6714375f66a348b0, 0x66951add6682fb56, 0x65ff840365f1cd3f, 0x65edc2cc65e59a61, 0x65e0112165d5aa90, 0x65bd2a2965b5e7e7, 0x6570c43f656538f2, 0x651cfede64f7cca9, 0x64d55a3a64a59a72, 0x63f8aed363b5fedb, 0x63b49f0763a3e4b6, 0x632e08f4632de240, 0x63292be96314dedc, 0x6313ac6f62c73517, 0x62b80f836272d702, 0x6216e29861e5b247, 0x61b85a4a6179418e, 0x615a8c2d61598a8b, 0x61290f45610cadd1, 0x6104cbee60e5a43c], fw [0x754786f475439718, 0x7508c4b07502856e, 0x74c1422a74597d6d, 0x74396fa073c652fc, 0x73b830b973a67211, 0x7389c9ca73736cfa, 0x73504f0f730d42f2, 0x7308879972f88a65, 0x72e92fcd72cb8b42, 0x72aa5919728b5729, 0x725a36ca71eb15c7, 0x71e61a8671dc5e7b, 0x71dae3b2718f697f, 0x715c0b127120532c, 0x7112fc6870f840ae, 0x70f6b3ff70d23703, 0x70c861f570ab672a, 0x709f872e709e0a05, 0x709b8ba5703a68ef, 0x701e8f41700f89ef, 0x6fa60a556f79ab91, 0x6f43207c6efc1431, 0x6ec3ad266ea32e64, 0x6e91d77c6e910b43, 0x6e83dd2a6e82de15, 0x6e3888716e27376f, 0x6df19cde6de18ac7, 0x6dd25e4d6dbe1494, 0x6d9687b66d625052, 0x6d1e03ee6c92ddbc, 0x6c8a6e096c799bce, 0x6c65009a6bb1ef41], fw [0x821945cb8206516c, 0x81b8180081b5aa16, 0x81966d7f818ecdc4, 0x8164fba4815d8099, 0x8138c5ec8129aef5, 0x80669abe805f43ad, 0x8047d7e08023639f, 0x7f0ab7347eef36ee, 0x7ee30c8d7e9f18cf, 0x7e4ceaef7e3ced6d, 0x7dfbf3587dd9efeb, 0x7dc038397dbafb02, 0x7da510d97d45f310, 0x7d3f877e7cee2f90, 0x7cec1a6b7cd57837, 0x7cbc2b027cb58905, 0x7c3560067c12bcff, 0x7b74d9ea7b093358, 0x7ad694e97aaeaa48, 0x7aa6497f7a247984, 0x79f234da79f02ff1, 0x79e585ee79bc279a, 0x7992dd5e798b3244, 0x79434bb378e4ae60, 0x78dc675a78d82a18, 0x77fb2885777e2a24, 0x76f3468876cc74b7, 0x764a6c4a76494339, 0x763e442b762ba4c1, 0x7606f48b75c322db, 0x75bac3ad7570d130, 0x75605fb3754d2c1b], fw [0x8c6ea08d8bff6848, 0x8bf6e3208b945ec2, 0x8b66b8848b667d92, 0x8b364bbc8b18ad28, 0x8af04d788acd4478, 0x8ac6fa648a0241d2, 0x89ff2ae789f703a1, 0x89e3632e896acc5e, 0x88ecbc4688d6c5be, 0x883e574e883a0824, 0x8822bfff881f5405, 0x87f42fcd87dced0e, 0x87cb1aef87b0efce, 0x87b0cd4a87a206b3, 0x8768b7e987660bdb, 0x8764a3638760ed26, 0x870c69b9870b05c8, 0x870237c886da1663, 0x86d2769386387a9a, 0x862bf21e85da32b2, 0x85792cd9851c7022, 0x84e0eba984b44403, 0x843ace16840bdc49, 0x83e7996283e48aaf, 0x83ccb85983b1cd73, 0x839eca758395a760, 0x8382375183698fd4, 0x8364a1cb835b8990, 0x832b72c3830e0738, 0x83091f5d82f819f2, 0x82e42f5382d534ed, 0x82a8534b82442ef7], fw [0x96bc5f799686e4ed, 0x9651d07695de63fb, 0x95c92b2595b39da6, 0x959f1bd795464342, 0x9545fc2f9535c874, 0x94e1fb5d948caee7, 0x942029739419953b, 0x93fe75c493eaa291, 0x93b738fd93abfba3, 0x939b510e93813d78, 0x936da6c99355a823, 0x92f40d9f92f36687, 0x92ea97d992c94870, 0x92c934de92c1df08, 0x92ab6450925bb0de, 0x924c650992433b33, 0x9237e33a9196e930, 0x917ac2c09166aa03, 0x9153c56d912776d7, 0x9125764a90fe1cf9, 0x90fb065a90af8042, 0x904f50b99042d2c7, 0x9038e33d90119c15, 0x900cf6638f9df719, 0x8f91256c8f620fd3, 0x8ef478418ece66f9, 0x8ecbd1118eb79747, 0x8e48e7578e2e935b, 0x8e2211318e105a74, 0x8dc03e3a8d7fde0f, 0x8d7044248d2a6260, 0x8cdc206d8cb3d1a0], fw [0xa154289aa12a14ea, 0xa1236f58a11b46ed, 0xa108394ca105822f, 0xa0f1032da0d60c1b, 0xa0bac2d9a0a53281, 0xa08e7235a0718e54, 0x9fdba81c9fd7c662, 0x9fd33e449fbcb4fc, 0x9f9817259f817ed8, 0x9f7ae31f9f45a56f, 0x9ed5b5879ea9ef4d, 0x9e6c055c9e68762f, 0x9e4dc0dc9e3f7e28, 0x9dfb329f9d9b0c3d, 0x9d6ed37e9cddebc3, 0x9cc9d3069cc2bbf2, 0x9cbe59049cb50d6c, 0x9cad90119c8d04ff, 0x9c889f4d9c68688a, 0x9c2b0d719c2466cb, 0x9bc8a12d9bbf4d32, 0x9b7a48199b1afff0, 0x9b0bdcae9b04ccbf, 0x9afa222c9acebcfc, 0x9ac538d69a57a144, 0x9a5135369a33d3a0, 0x99dba06799d56af9, 0x999c5dbc99400790, 0x9923673d988fd436, 0x9879ff7698683d67, 0x9824e3c89735c719, 0x96fdb0f396f2cd1b], fw [0xacb1788fac9f889b, 0xac9a80b6ac95606c, 0xac6b624fac692b2e, 0xac38077dab9ae17e, 0xab49f1eaab366747, 0xab1cbdf9aafeaa5a, 0xaa21121fa9ba83cf, 0xa9b7a217a996ae8f, 0xa92e27cfa8eeeead, 0xa8aa684fa8a33ff8, 0xa853b07aa8440234, 0xa8400c2ea7d1a711, 0xa79a526ca79771bd, 0xa76a7fd2a737d2d3, 0xa713661ca7039878, 0xa6f42093a6f00137, 0xa6ac4870a6a13712, 0xa66c629fa66abbd1, 0xa6559837a5febaa3, 0xa5fb4c5aa5d2c76e, 0xa5bc1908a579f7d2, 0xa55cfe6fa4aab027, 0xa49e1f1da46f71e9, 0xa42efdf7a4270ca8, 0xa3ff5465a3fce0df, 0xa3c4c48ca35fd21d, 0xa33a76e1a3177a5c, 0xa316f2a0a3128171, 0xa307cd14a2e8b775, 0xa2e4ee53a2caad62, 0xa287b19ca287a33c, 0xa1e4fba0a1ae57f9], fw [0xb60c4175b5cb42ec, 0xb58d25dbb56b2e75, 0xb521943fb4c5e095, 0xb49150d2b466a179, 0xb43ad851b41ec120, 0xb41a15f7b40f453e, 0xb40dab3db3f66eeb, 0xb3f633f9b3e49ccc, 0xb3e461dab38cdf3f, 0xb36f281bb35ba632, 0xb3531e9fb339e658, 0xb247d21cb238c877, 0xb22bb7efb2136bd5, 0xb1f6d738b1dd580a, 0xb1ca6ed7b197c343, 0xb169427bb13c151f, 0xb12a1835b11bac5c, 0xb1148f80b0b70bd8, 0xb0b6e62cb0b61360, 0xb0a26228b09e662e, 0xb0902ef2b08f364e, 0xb07d2c61b0662b84, 0xb05ad156b00e9be4, 0xafd063cbafab1881, 0xaf9a754caf8ae8da, 0xaf8845deaf26ac9f, 0xaf017360aeb5f996, 0xaeb560aeae9d6215, 0xae85288dae7fa966, 0xae5d9abdadc0273d, 0xad63e594ad163e29, 0xacce8272accc0a6d], fw [0xc084bd42c076c857, 0xc05b81d0c0468126, 0xc0334b21bf9377d5, 0xbf741895beec18b1, 0xbebd593bbe938878, 0xbe709333be5e2b1e, 0xbe565e21be4bc7c3, 0xbe31f41bbe29cbb0, 0xbe148fdcbdf77bbc, 0xbdee0182bdce5471, 0xbd79db83bd3e527b, 0xbd3307e2bd231d08, 0xbcdc8f24bc8bbdf5, 0xbc790f75bc4da78a, 0xbbf25f51bbbba621, 0xbb925be5bb4ceeb8, 0xbac1fc4dbac1b344, 0xbaaa525aba34f1eb, 0xba2617a9ba12a2e6, 0xba03140cb9fd8c19, 0xb9b08517b9327b89, 0xb92da86db8f45e78, 0xb8bc8064b88c1f58, 0xb888ccdcb85f916a, 0xb845c8aeb7d89baa, 0xb7cc5431b7ca086f, 0xb7bc308bb7ae67db, 0xb7a210eeb77310a7, 0xb743159fb72bee5a, 0xb7297a80b69c4c33, 0xb6494c7ab638ee27, 0xb625f638b617eb5f], fw [0xcb10a59ccb009b4e, 0xcab20846ca76106a, 0xca6f610eca111cb4, 0xc9d4b1e8c989900e, 0xc9674a00c937c288, 0xc92a43c5c90222e9, 0xc8a1f00dc87c3ce3, 0xc80ad415c7e2230a, 0xc7e1e818c7d9c602, 0xc7ce43bac79fe86b, 0xc77692cec73f65fc, 0xc72a4586c714aea2, 0xc6fcd95ec6d2566c, 0xc6c53a1cc6c0d149, 0xc6a9f5b7c6a15ea4, 0xc696e167c62de481, 0xc625bc16c5b41ad7, 0xc59aea4cc562353d, 0xc50695a1c483c055, 0xc46dd70ec4585794, 0xc4576e0fc4468575, 0xc43dd99fc411d30c, 0xc405cff3c34c9bbe, 0xc2da5e59c2843b89, 0xc27a04d0c26aa8e2, 0xc22a4f61c1fafca0, 0xc1f469d3c1d8c182, 0xc1b9284cc1ac757d, 0xc1a262fdc1319528, 0xc12fbcbdc12e6bef, 0xc1059f23c0f04ede, 0xc0d1c4f6c0aa9a6f], fw [0xd6f7ff58d6b98c62, 0xd69a128bd6317e34, 0xd5f5a75dd569802c, 0xd50b1785d4f20dc0, 0xd4cf50b1d478a9e6, 0xd451ee17d44cb122, 0xd40e4db8d3d0024e, 0xd3c47d9bd3c1b02b, 0xd332d9eed32fc0ec, 0xd32f78f0d31ac638, 0xd243448cd18f4239, 0xd17f1414d128dfaf, 0xd1170aa7d10dea69, 0xd10b7264d0f7add7, 0xd0d4c863d0b422da, 0xd08be64dd086e592, 0xd0486049d036927f, 0xd002bbb7cfc23b4e, 0xcf9f71aecf9bd8d1, 0xcf595c10ceef3533, 0xcee28dcecea51ac1, 0xce9bac58ce8b54af, 0xce72009ace541095, 0xce4747c5cde110dc, 0xcd74b047cd6d8fc6, 0xcd6252c0cd5e25a3, 0xcd5c812ccd465269, 0xcd17044cccf11576, 0xccef2cd0ccbef6bb, 0xccb9e3abcc8971f9, 0xcc82585ecc0dc372, 0xcbf58d7bcb33888a], fw [0xe09071dee05ed8c3, 0xe026a7a2dff8875f, 0xdfb72b17df3c7ab5, 0xdf235b84dedda572, 0xdeaca543de93c276, 0xde8a9e35de679a6b, 0xde63fbebde6153f9, 0xde611907de4ea2f3, 0xde4c9f2cde26dad8, 0xde1423e6de1114e6, 0xdd93aadcdd819214, 0xdd76eb6ddd40f5f2, 0xdc89d526dc8530a5, 0xdc607318dc5a22bc, 0xdbe1945fdbcec8a0, 0xdbc1bd23db6924a9, 0xdb24f5ecdb16b69e, 0xdab08fabda886046, 0xda84720cda4b0c19, 0xda2ed64eda2c80d5, 0xda231f2ada21127f, 0xda120db3d9df9bd9, 0xd9a4257dd99fa2f9, 0xd9752ab4d969ad04, 0xd9666b35d9532560, 0xd907e63bd8f2ea1f, 0xd8e1f86ad8d0b8c9, 0xd8923ba3d845208a, 0xd837f1add7dbb98d, 0xd7cec646d79edb30, 0xd784409dd7781593, 0xd72127a9d6faf2f0], fw [0xeb87ed4eeb1126f4, 0xeaef959feab9016a, 0xea9ce379ea8abc07, 0xea7c1489ea3580fb, 0xe9a30401e997f6bc, 0xe949b549e945a3a4, 0xe92a99dfe90d8d7c, 0xe8e6b1d8e8ad92aa, 0xe8855889e8810246, 0xe880440ee820b4b1, 0xe817a73ce771e1f0, 0xe71c5608e6e3f483, 0xe6d4c807e6b819f3, 0xe6801553e6526a85, 0xe63eb9c1e630be1f, 0xe60724bbe5fbc026, 0xe54c3faae53f1773, 0xe4f67898e4f1da3a, 0xe4da5285e4b58f4c, 0xe4919352e4910ee1, 0xe481210be47ee54b, 0xe4561322e42abc3e, 0xe3f0babee3db3702, 0xe3d8ec84e3884f15, 0xe365e26fe346bf50, 0xe323962fe30bc33f, 0xe2ee7f52e2ead45f, 0xe2ad7ba8e294ae3d, 0xe1d11c75e1b76aa9, 0xe18e1375e16be780, 0xe1680ec4e14baec0, 0xe117acaee0bb2e09], fw [0xf683af77f675d4ca, 0xf631214cf62fbb1f, 0xf5df3d8cf5dd4f1a, 0xf575a0baf52f4db6, 0xf506ed41f4acde4c, 0xf47476c0f457dbd1, 0xf410bbadf40df395, 0xf396a773f395c9d8, 0xf3932355f38e89e4, 0xf38c91aaf383ddb4, 0xf37c8e5ff31c76da, 0xf3042c20f2eb8605, 0xf2987092f27804ef, 0xf23ebabff2199c48, 0xf1fc8337f1ef812f, 0xf195f57df189559e, 0xf151bb10f1502678, 0xf136e1f5f0dfa42c, 0xf0b4ca04f02f4d8d, 0xf0174bc4f0107c36, 0xeff66487ef576891, 0xef4357c9ef25e4c1, 0xef0ca0bdeeecd78c, 0xeec33ca2eec28bcb, 0xeeb263abeea62103, 0xede34d26edd9ccc8, 0xedcfa958ed84749b, 0xecdacf9decc03bbb, 0xecb0ede6ec7ad5b1, 0xec67e0d3ec4a3c0c, 0xec42a713ec14cb47, 0xec11ef9deb99d972], fw [0xffb0b081ff9d3397, 0xff3b5928ff1a9c44, 0xfeea1102fedfb762, 0xfe8eb507fe82484a, 0xfe72d4f7fdfc7057, 0xfddaedf9fdd71fa1, 0xfd8038aafd79debe, 0xfd5620bffd136fba, 0xfce73ab6fc9c1add, 0xfc895a1efc5087d3, 0xfc136821fbb342d9, 0xfb9f33e0fb875ad8, 0xfb68f7adfb5b23ef, 0xfb21fabcfb204711, 0xfa9825e6fa9537ba, 0xfa633573fa61715c, 0xfa19466bf9fb3e14, 0xf9d0ed99f99a00a8, 0xf99859e9f978c5c0, 0xf9736b3bf95b2582, 0xf8f7ac31f8f5fe86, 0xf8534a28f840a860, 0xf829abe9f80c5fb4, 0xf7f3eb52f7f0b076, 0xf7dc4874f7d5deb3, 0xf7bf146ef7b338a6, 0xf7a6bc47f797bf0b, 0xf7967b9bf76603ba, 0xf72a2779f729ec87, 0xf6ee209cf6e3c6fc, 0xf6d1f4ddf6bdea74, 0xf6bd0412f6a3e70a], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff287de]]
def HTl7 : List ℕ := [fw [0xcc499290c89486e, 0xc51dc910c2fcf21, 0xc1b08430c1a47f4, 0xbd110930bcb2965, 0xbb1c5930b73f1b6, 0xb73a8820b4fedb0, 0xaa1340409ff846b, 0x9f9738f09c54987, 0x993c21c0958c0d4, 0x9575aab094b5d47, 0x881a6d50880475b, 0x85cc1d8085677d2, 0x830af3e07e1baf8, 0x7a225680788450d, 0x76b859e07359023, 0x6ce093106b55c47, 0x675b8f506458daa, 0x6379953063492e2, 0x62763a305edf4a7, 0x5edaed5055b3065, 0x552f64c05503815, 0x4925ffe03e1ce94, 0x3cf38ff037307ce, 0x360ef4d03443dbb, 0x32001f7029685b0, 0x23d7b1701fcb2cb, 0x1db24720178dace, 0x167adde01668a53, 0x13259640130819b, 0xec998900e7714c, 0x85b66f00680062, 0x34bed80004d6b4], fw [0x1f2dd6281f27d2d6, 0x1ea1340a1e196d35, 0x1dc93d971db2d294, 0x1ce9d25c1cda329f, 0x1c5576c91c1d37c3, 0x1b90cd121b5ed246, 0x1b1d9ceb1a31ff84, 0x19ed78b819ddc12b, 0x19bc8c991972e52c, 0x196006e6194c02c2, 0x18c33b561895f134, 0x18777c75184a83da, 0x17922dc7177ec7af, 0x17232f431721e811, 0x16bb5c7116911d16, 0x168cf2b9165e9a04, 0x164c9692164c686f, 0x161349bb15e919b6, 0x15c988fa154b9ca6, 0x1505c125147f5638, 0x14178f12133b1335, 0x133a3dd5133190fb, 0x13283aef1323abb2, 0x12ea6dfa126376bf, 0x1183afcd113c204e, 0x10d88eb410acb424, 0x1097ba7e0ff9258d, 0xfb208da0f99e03c, 0xf10ecf20df9e457, 0xdec809a0d9523bb, 0xd4d2c570d4c287b, 0xd0cb3cc0cecb80f], fw [0x2e6209452d90344d, 0x2d3739b02d157259, 0x2c91ba202c41ccf1, 0x2b6e81eb2b5002d3, 0x2b4c9cf02b0f8bf3, 0x2b09d6a82adacea3, 0x2ababd232a23666c, 0x29ead7c729d31dec, 0x29ae39bc29964ab2, 0x2991fedf293e597b, 0x2928ccb7290f3675, 0x28dce15928c6c30d, 0x28a1e92928834f38, 0x285e72732856deaf, 0x27c2d17a27a44b8d, 0x26b6ec5f269841e9, 0x266c2225266be54f, 0x264855d326340c1a, 0x260c7f3c25c1941a, 0x25b48e0525b217f6, 0x2554781f25519811, 0x24f3cf7524cd1339, 0x248ac18523eda603, 0x2385945b2354126d, 0x22ef761f22880d34, 0x224d63c52247e459, 0x2244cff522284c80, 0x21a35632215068a6, 0x212406712100f60f, 0x20f9de2620429ff4, 0x201bbf801fecd9d0, 0x1fa703391f7ab815], fw [0x3bf4afeb3b4aa258, 0x3aba8fb63a67d5ba, 0x3a3c9b4739f9976e, 0x39b9586a39b57707, 0x39b0cf84399e3b45, 0x3991e0b03967fbe5, 0x3938947538cf1efc, 0x37fb5c6b37f4e323, 0x37dc34b737a6e3f2, 0x377239f137590413, 0x3753a54a374616f3, 0x3741c68336fe2f55, 0x36f0d69736afcb84, 0x3658d2133533b0e1, 0x34b823fa3447720d, 0x344626b93427b645, 0x33da8de633cf617e, 0x33ab6b4d338a61db, 0x33508b8732de360b, 0x3267507e323cbfa1, 0x323b4a313219738d, 0x320a0ab7320057f8, 0x31dc1ffa31cf0e52, 0x31a086aa3124bd1d, 0x310b26db3096663d, 0x306573a8304997f8, 0x2ff8f2bd2fe2cbb2, 0x2fe0e9232fdc4f03, 0x2fc6c0112fc42bd7, 0x2fb206d92f4c9f19, 0x2f047aaf2ef24415, 0x2ed96cc62e768c82], fw [0x49839b2949631106, 0x48aedac3485e8796, 0x483617eb4809556b, 0x47d64c0f47bef4fa, 0x4794c7f04757d8ee, 0x4710c6ca46adcb5b, 0x46ab7f994666bfc7, 0x45ebe91d452c4796, 0x44b2d05044426f9e, 0x443247ff442cfc4a, 0x441c4014440afc7a, 0x43ac21a843ab8743, 0x439513184378c97e, 0x4370a9af434f385f, 0x4320eb8d42f22ec5, 0x42e44e7142a1322a, 0x42765ff5426b3caf, 0x424ff9e44227596a, 0x42092c544186645c, 0x414b97b340f0b22d, 0x4062973040097112, 0x3fd8251d3f60875c, 0x3f5be8883f3037f0, 0x3f2ce32f3ec020cd, 0x3eb1daf53eaf3490, 0x3ea1bff53e941551, 0x3e07ccc73e073758, 0x3d47fa303d4323e0, 0x3cfb5e933cd48686, 0x3cae875a3c7167a8, 0x3c580df93c365799, 0x3c2246153bfb58ea], fw [0x5481af4e547b617e, 0x547107de542953cb, 0x53ebb96053e6f7e3, 0x53de90c053a0e394, 0x536cb418536c7e6e, 0x52dfe09b52b1c3c6, 0x52b188d452884ac7, 0x525de98c525d77bf, 0x51b5ff16514a477f, 0x50e9f62150e36d30, 0x50dde64150c21b2e, 0x507bba61502d470e, 0x4ff769fa4fb502c4, 0x4f72f9074f4a8b29, 0x4f46ad6a4f27f850, 0x4f1626314e71a467, 0x4e6fea614e2149a8, 0x4e0e73634dcf3c22, 0x4dcd29f04d98982a, 0x4d76ada44d3966ce, 0x4d0f9afc4cecdc7c, 0x4cead3c64cdcc26b, 0x4cdbec744cdb2857, 0x4caec0b64c8f8cc1, 0x4c511f064c18307a, 0x4c0e3b404be260b0, 0x4bc0bfb34bbce1f4, 0x4b708e084b349cb0, 0x4adca1e64ad0d27b, 0x4a9fb6154a4c96e1, 0x4a354b0f49e0ff08, 0x49bb6142498fad34], fw [0x62556de7623152df, 0x61ca619461b8fc83, 0x617969fd61664120, 0x612cbb3e60e5a43c, 0x60e365fa608710e4, 0x60747d275fd72a6d, 0x5fd49ec75fcc765c, 0x5fafb6ed5fa68c42, 0x5f836fb75f79c172, 0x5e77ddf55e74b229, 0x5e43099e5e2a55bf, 0x5d7d90e55d72e73a, 0x5ca362c15c603d3d, 0x5c487e505c1288d5, 0x5c037e735ba56e95, 0x5b500a645aadb42c, 0x5a0fc9b459bd0c1d, 0x59a8b482598bcae9, 0x597d51285930cad8, 0x592048d058e864d1, 0x58d9d6a758964792, 0x582937745797f9bf, 0x5730375557259acb, 0x5723e8b657081c31, 0x56c5435c56b556ad, 0x5685fe3e5655d380, 0x56471938561103c3, 0x56016d8955c9923b, 0x5590e96e5569f3c6, 0x5557a10e553fca8c, 0x552cc4ff54f95d26, 0x54e6c42c548f936a], fw [0x6eb28ec96e39f501, 0x6e28fb746df87ae4, 0x6dd7dc0e6dab25ba, 0x6cd633366cc96a23, 0x6cc387876cc31811, 0x6ca512476c83a2c3, 0x6c40d3676c2bb18c, 0x6baa81ab6b904100, 0x6b7e6f246b7852a0, 0x6b4436c06a90ca3b, 0x6a8cb48e6a4c10ed, 0x6a43dc5a69bd1cf0, 0x695e5170695c4eea, 0x691cc00368f0e573, 0x68eda77f68e9b259, 0x68cc718f689f7007, 0x689daf9a68229edb, 0x6817368767f7de8e, 0x67ea36cb67aba753, 0x67850b2a67781996, 0x6775b1d866f09ae5, 0x66951add66003caf, 0x65e59a6165b58766, 0x6589acd66569921f, 0x65542d0a6513e424, 0x6503357364cd79bd, 0x64cd6f8e647296a8, 0x646335746444e301, 0x643c7a7163b8fbc4, 0x63ac5ecd635035a1, 0x63457c4563292be9, 0x6313ac6f62945b4a], fw [0x8023639f7f35e0c0, 0x7f0cb13f7ec116f6, 0x7e27db517dec2f27, 0x7d6ad2697d67d45f, 0x7d6358bd7d6047ea, 0x7d3a07287d08115a, 0x7c4d3e4a7b97758e, 0x7b226c507a8c15a8, 0x7a816bfd79d76c81, 0x79bc279a7992dd5e, 0x7992b8d5798c2477, 0x78eb6c2a78c372d4, 0x77c80cdc77b8afb9, 0x77a6eae8778f7867, 0x7773197a7724dd0b, 0x7710c0d976f34688, 0x76ddfd577663f908, 0x763de39876275e06, 0x75c25d3f755ea492, 0x7543971875075739, 0x74edb00974d3e7d1, 0x74bf77ed74bd70e4, 0x749b06ce748f33e9, 0x74396fa073a9883c, 0x737a5f8a730d42f2, 0x72aa59197277730f, 0x7235d19c71edc2cc, 0x71eb15c771e57810, 0x71af7e6971903411, 0x7118b06970ecd5d9, 0x6fd1ba856fcfd9cf, 0x6f4f959d6f103a72], fw [0x8e7b33f78df74352, 0x8dd557bf8dbf7c5a, 0x8d3c841e8d22a320, 0x8d1a77d88d056ec5, 0x8c92404b8c57e13b, 0x8c5569368c34c10c, 0x8c1ebf358c00454c, 0x8ba89fe08b8cc436, 0x8b2f2f0c8b17c911, 0x8acd44788a822001, 0x8a6d77dc8a3f0170, 0x89f3ca1589e4b7f9, 0x89ca8003894f582a, 0x88dfb62a88c370ed, 0x88b78698884fbaf9, 0x8822890887f0c39a, 0x87a206b38726e531, 0x86c875e2869c0a2a, 0x867d7f5c865551c2, 0x861edf4185e81f8d, 0x8589b6e6855f4923, 0x850fa0e484f10dce, 0x8498bd9284898afd, 0x847ab3d884216a82, 0x83b1cd7383a846ed, 0x838980618361848d, 0x8335de488288060e, 0x8280603e82739dcf, 0x826215b782374ba7, 0x8225e16b8206516c, 0x815367c480c78087, 0x80b3e2e680307bf1], fw [0x9bcca5f09b89dbee, 0x9b3660149b0cd6f9, 0x9b0bdcae9acebcfc, 0x99fe2d5b99de5cfa, 0x99c1bb50991dc1c3, 0x9890cb48982d229d, 0x981752c198161c4e, 0x97cf27779795e9c9, 0x9781e83896efed39, 0x96e5f144968fcfda, 0x9651d07696500a9f, 0x9635f2c596318e22, 0x960375ca95ac225f, 0x959f1bd7959db24b, 0x956d21e99543364d, 0x94de610e94c76958, 0x948caee7947e1774, 0x941aaf9b941a4ebe, 0x93a49046937eb8a7, 0x932a4bf592c94870, 0x925eaae8925bb0de, 0x9237e33a9234057b, 0x91e26c9491e0a85f, 0x91ac2d34914b4890, 0x9146b04f913d9de2, 0x912776d790375f5a, 0x901a13d68fda348d, 0x8fbf19d88fbe46a2, 0x8fbca1d38fa6b46a, 0x8f85f7d28ef3fcd3, 0x8ee5af4f8ed79672, 0x8ecb3e8d8ea19487], fw [0xa971db53a96fa18d, 0xa94e0090a92e27cf, 0xa8c35435a869e2c3, 0xa841851ba7f08d84, 0xa7bc8bc1a7b94f4f, 0xa7615e18a753eb14, 0xa679e34ca6136d71, 0xa5f77b75a5a6a711, 0xa5310dcba530d2d9, 0xa50399f4a4f1106b, 0xa4dd3391a4c8200f, 0xa4bccce3a46f71e9, 0xa42a5f23a3d51c93, 0xa3805190a33a76e1, 0xa332507aa2e8b775, 0xa2adc622a290c830, 0xa1ff9291a1f3f22d, 0xa1d1b4c1a1c9d52e, 0xa1a74255a1559446, 0xa104ce34a0ed24e6, 0xa0db3eada0d60c1b, 0xa0c5f7c4a0a093ad, 0x9ff6861a9fe4b3fb, 0x9fc1f72a9f98e1c0, 0x9f8ee5019f54f819, 0x9f50e65a9ee1e1aa, 0x9e9859f49e6c055c, 0x9e44ce479dca07d6, 0x9dc0c3909dafd664, 0x9d9b0c3d9d7b02be, 0x9cfd21c59ca8bd76, 0x9c3121d39bff3adb], fw [0xb77153fcb6d59493, 0xb6512578b64ab3ee, 0xb60c2f16b5ac5cdc, 0xb5a875eeb5233be5, 0xb4b4231fb4b12993, 0xb4a46e8cb4a009d1, 0xb3f66eebb3e99fe4, 0xb39dbfe4b329169e, 0xb2f3c72cb2ac370e, 0xb2490eb4b2229166, 0xb21a5f8ab218b5c2, 0xb21315f4b1ece5d1, 0xb1c4f061b1b94a61, 0xb1739024b15987d0, 0xb0cb910fb04bd639, 0xb03f04a3b0235c95, 0xafeab89cafdc2b0e, 0xafd063cbafa3721d, 0xaf00e7abae85ad34, 0xae75fb56ae553512, 0xae2f7eebadd79f56, 0xadd74b88adb49f54, 0xad2cfe31ad29c111, 0xacf9ad5eacd913f0, 0xacb5392dac95606c, 0xac7ab733ac35a40a, 0xac2f9201ab8b07ab, 0xab14a3b8ab0a22c8, 0xab068b05aafb6b7b, 0xaaedfc75aa7a60dc, 0xaa4bdef2a9ff4d24, 0xa9fb82f7a98146eb], fw [0xc47e2d88c46fe2db, 0xc46a3780c448380d, 0xc411d30cc388680f, 0xc316edb3c2d47cff, 0xc242f14cc1687a4e, 0xc1609b75c131d8ce, 0xc108aa3ec0f46212, 0xc0eb3767c0e4250a, 0xc0e3a156c0dec088, 0xc0be6c97c04bcab5, 0xc03e057fc0212f72, 0xc0174c22bfc07524, 0xbfc06898bfbc4ae5, 0xbf3a965bbf3731f2, 0xbe8b82b8be31f41b, 0xbe29cbb0bdff4173, 0xbdd685f2bd892393, 0xbd7c68b9bd79db83, 0xbcf8ea7dbca05ef2, 0xbc64c2f4bc551248, 0xbc1203c2bbd692cc, 0xbbc8ad19bb66287d, 0xbb4bbb94bb158fd3, 0xbb01b742bad88c99, 0xbacf4853baa1410d, 0xba958d5aba7575fd, 0xba1a271cb9e8d637, 0xb9b08517b9327b89, 0xb91464e2b8f45e78, 0xb888ccdcb864e466, 0xb84cc756b81b5bbc, 0xb7e47686b78bc45d], fw [0xd0e49b63d0d59165, 0xd0d4c863d0c20d40, 0xd0647e91d04ce5bf, 0xd03799f6cffceeb9, 0xcf97248bcf798f8b, 0xcf02eadbce9761a5, 0xce8214e7ce7a16b6, 0xce58bf44ce431b43, 0xce0832accdeb369e, 0xcdeafbaccdbf5c0e, 0xcd7b663fcd6d8fc6, 0xcd6cd391cd69b207, 0xcd35225dcd31e158, 0xcd1ba008ccc3c478, 0xccc31a49cc6bd341, 0xcc555dffcc42f87a, 0xcb96c7bccb8e5d60, 0xcb845875cb790b73, 0xcb6b7704cb33888a, 0xcb1adc4acb0fe119, 0xcabccab5ca640882, 0xca616b28c9e8e47d, 0xc9de5e62c9caa8bb, 0xc99bf058c91a229e, 0xc914c43ac8df91bc, 0xc8dd0805c8584fac, 0xc83aec90c7dfcf4e, 0xc7b83b4bc6ae3d44, 0xc67e2650c65d02b6, 0xc6283d24c61224e2, 0xc5b7cc8dc562353d, 0xc529a31ec4c7d412], fw [0xe28640cae20c2bac, 0xe1ff9bd2e1c5d185, 0xe10b3c85e0cdd0dc, 0xe0c88d43e0709da6, 0xe06a324fdf939249, 0xdf5f18b3df5a8c43, 0xdf486588deb4b040, 0xde9b8b3ede4d1f47, 0xde4cbc7fde39b7ae, 0xddfefcd7ddb844a7, 0xdd81ae2edd4c8e7d, 0xdcc3219ddc8530a5, 0xdc5a22bcdbd0c0cd, 0xdbc72860dbb1f1f7, 0xda886046da3ffba5, 0xda2150b8d8d0b8c9, 0xd8b47c84d8977021, 0xd874ad40d856c454, 0xd85234e9d832ce51, 0xd8060fe6d7b4c169, 0xd7496877d7201e3b, 0xd6ea5d10d6e6aa5a, 0xd67f3da9d67e054d, 0xd65eaaacd568c3f7, 0xd5509426d52dd1be, 0xd50d74a3d3b49ee3, 0xd362cf29d328d127, 0xd31ac638d2ec893d, 0xd2d4df36d2d0d7f5, 0xd2d0a1f5d2b86409, 0xd215b479d1c6b07d, 0xd191fe22d18eec98], fw [0xeeb4b7b4eeb32e94, 0xee98f69eee1dcec5, 0xee0736c0ede34d26, 0xed8b26b3ed82e374, 0xed636a5aed62c4d5, 0xed0a1b4fecdc9e7e, 0xecb0ede6ec88144e, 0xec6e9efcec14cb47, 0xec133cc3eb99d972, 0xeb8cbb8ceb87ed4e, 0xeb86c32beb29631e, 0xeb154f00eaef959f, 0xeac241b6eaa7e259, 0xea94034fea7c1489, 0xea7836caea317cd3, 0xe997f6bce97565e1, 0xe8efe11de86977bf, 0xe81e65dce7cfb04e, 0xe7adc2ede7acd7f1, 0xe7195b2ee717b734, 0xe710fe2de6e428d4, 0xe6c0b437e685177b, 0xe66da9a1e64e18ee, 0xe621de5fe5b20ff8, 0xe595f722e566d46f, 0xe4b72d3fe49176bd, 0xe47ee54be3f22645, 0xe3a6c0dce39f7a69, 0xe397d63ae38f8d91, 0xe37731a7e3263a10, 0xe2c65150e2bb1f1f, 0xe29812e9e28d2287], fw [0xfd1e7dcdfccd8636, 0xfc7b0b39fc70fc3a, 0xfbb467dffbad71d4, 0xfb5b23effb066675, 0xfae47691fa7042e7, 0xf99859e9f982984e, 0xf957991bf8d0ae6d, 0xf899b4edf86d4452, 0xf82a9c69f7d4ec21, 0xf7bf146ef792e411, 0xf6ee209cf6e3c6fc, 0xf6ba141ef6b0e32f, 0xf683af77f67aa3cf, 0xf5df3d8cf5ba6f00, 0xf5415314f4f5357a, 0xf4d88ee4f4a6a272, 0xf48b186ef455bed5, 0xf4546e6df40904ab, 0xf3ed6dfff3c2736e, 0xf3555620f32c5cb4, 0xf32717b9f325153f, 0xf2e7ff90f2e23b49, 0xf27804eff2761fd8, 0xf2742730f219efc4, 0xf2199c48f20fa8e0, 0xf1da1a77f1cc6ea5, 0xf19a14a1f0ed35d0, 0xf0d4be07f0caa2f7, 0xf07153ecf0656825, 0xf038a7f8f03755ea, 0xf01a5642efe8f1bb, 0xefc95eccef214a59], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff745c6ffd6547c, 0xffa0522bff955044, 0xff14aa71fec92bf8, 0xfec3eaddfe71b6e9, 0xfe3ba8e8fe1182b2, 0xfe02e7e4fdfc7057, 0xfdbf0fadfd41c336, 0xfd3d437afd261491]]
def HTl8 : List ℕ := [fw [0xea7836cae81e65dc, 0xe566d46fe2c65150, 0xd874ad40d0d4c863, 0xce8214e7cd31e158, 0xc67e2650c4c7d412, 0xc46fe2dbc388680f, 0xc0e3a156bfbc4ae5, 0xbad88c99b81b5bbc, 0xb4a46e8cb1ece5d1, 0xae553512acb5392d, 0xa5310dcba1ff9291, 0x9b36601496e5f144, 0x959f1bd791e26c94, 0x8f85f7d28ef3fcd3, 0x8c1ebf3589e4b7f9, 0x894f582a815367c4, 0x80c780877a8c15a8, 0x719034116cc38787, 0x6b7e6f24691cc003, 0x68f0e57364cd79bd, 0x5fafb6ed5f79c172, 0x59bd0c1d5930cad8, 0x57081c3156471938, 0x52b1c3c650dde641, 0x4f27f8504cead3c6, 0x4b708e0844b2d050, 0x406297303f5be888, 0x3eb1daf53c365799, 0x2ff8f2bd29d31dec, 0x2928ccb72354126d, 0x177ec7af03cf38ff, 0x85b66f0034bed8], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf5df3d8cf5415314, 0xf07153ecede34d26, 0xecdc9e7eea7c1489]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 6
  | 6 => 25
  | 7 => 19
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0x131a62b1
  | 4 => 0x2a44556
  | 5 => fw [0xefb24a47bbfb2abc, 0x994ce31968d60441, 0x32a08ba600ab63d8]
  | 6 => fw [0xfff287de, 0xf6a3e70aeb99d972, 0xe0bb2e09d6faf2f0, 0xcb33888ac0aa9a6f, 0xb617eb5faccc0a6d, 0xa1ae57f996f2cd1b, 0x8cb3d1a082442ef7, 0x754d2c1b6bb1ef41, 0x60e5a43c5721fa44, 0x4c2b409a41b1676d, 0x37fb5c6b2cb359b7, 0x2297d7db175c90f0, 0xb5cdfb3006d964a]
  | 7 => fw [0xfd261491, 0xef214a59e28d2287, 0xd18eec98c4c7d412, 0xb78bc45da98146eb, 0x9bff3adb8ea19487, 0x80307bf16f103a72, 0x62945b4a548f936a, 0x498fad343bfb58ea, 0x2e768c821f7ab815, 0xcecb80f0004d6b4]
  | 8 => 0xea7c14890034bed8
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl3 : List ℕ := [fw [0x19223000, 0x8231000134200022, 0x4100052230000223]]
def PTl4 : List ℕ := [fw [0x36331001a2, 0x4100333310118212, 0x5231002a34200, 0x1e35200972310013, 0x331000b342000833, 0x4121300e82050, 0xb9224010523400a, 0x1225005623100c72, 0x5000a321300cf215, 0x45231008b22100, 0xa9232005b3340072, 0x2310023341010521, 0xd32400562340, 0x4f2130011242004, 0xf215003b34100182, 0x15003a231004f214, 0x49234000b33100, 0x422340002324003e, 0x234000f231003c23, 0x4000f20500052140, 0x4214006b342004, 0xe304003023100c72, 0x23003b3530049201]]
def PTl5 : List ℕ := [fw [0x186320056822000, 0x57320020434100a1, 0x246007934001a320, 0x6009624600c2a230, 0x2231007e21505d, 0x206007422500702, 0x46006f23503d5a52, 0xa333101c034100, 0x6323600612460061, 0x30200d1b0400de22, 0x6010f23201b53130, 0x305302007f21400c, 0x6332004d23500973, 0x21001a22600b0214, 0xf6330003f24600, 0xec221018f3400026, 0x2260022225001c21, 0x6001321300fe2050, 0xb123200b6213010, 0xf21602d020500243, 0x120003225014e350, 0xbb320014b35100, 0xa8223044b22500a1, 0x21403e8260034523, 0x222232005b2260, 0x24c21403d5a5403c, 0x2a540461225008c2, 0x1500da33201a3203], fw [0xfd21400b823200, 0xd6314041421400f3, 0x31505d02050565a4, 0x20154206002c2250, 0xa930302db303000, 0x3241001a225037f3, 0x40010b20601c4236, 0x1c1231008c32400, 0xa522400f323400a1, 0x3300300331019a24, 0x602a534100132060, 0x7a21200bb241017, 0x122500b622300643, 0x1500ad2410154221, 0x187203015924600, 0x9e23202c93420152, 0x216001421501f830, 0x3009724100012150, 0x4c7a240019323015, 0x42050000204009f2, 0x32003121500c9324, 0x154214007923103, 0xaf312028533105f2, 0x20401d4203026434, 0x204cb20500602320, 0x22734000b0216024, 0x221400cf23602f72, 0x4100bd24501b4214], fw [0xb023001e321501, 0xe232023f2120147, 0x215010f21001e333, 0x4033222301d9b030, 0x1d964101a320401b, 0x2225006c206028f3, 0x4019d22502c8226, 0x441320018923503, 0x4833200a83150024, 0x34302eb321042634, 0x20c20600c2a030, 0x14631204bb214040, 0xb33100c2a5400d1b, 0x1028d21600ec220, 0x12221030622601, 0x5233401282230131, 0x22501d9b04011c22, 0x503c934100b02150, 0xd1b24007f204010, 0xf215004d34001743, 0x12007233200fd215, 0x24232036a30300, 0x2723100f9235021f, 0x2020128225004734, 0x2006c20502b5b020, 0x131224011c224021, 0xd232001220101542, 0x3046a34000e3324], fw [0x187223004730201, 0xaf20602ab21600b6, 0x21502e5302031d25, 0x100ae34103252130, 0x28d22502b5b03000, 0x5223014721602fb2, 0x501d9a5300c8341, 0x3cc22501bc34000, 0x18323035d32402fb, 0x22103d5a0304bb21, 0x500f331005d43300, 0x3da30202d632102b, 0x6a12003121400ff2, 0x1203cc2140397236, 0x38c323038b21601, 0x4531301e221503db, 0x331042aa50000421, 0x4007f210042c2130, 0x14d232021f205006, 0x730100c2a51025c2, 0x14020b221034f231, 0x3d920605ef20502, 0xb5b04027a2150053, 0x35100d1b31010b20, 0x5028d21402eb3040, 0x42a602033a235042, 0xb203018b215022a3, 0x200377205025f215], fw [0x184340042d34000, 0x2723200222400074, 0x33003e233003d022, 0x5028d22301d96310, 0x5832103d6213003, 0xf3510012204026e2, 0x601542040035320, 0x2e34003a232401, 0x724100173410128, 0x22404af236023c21, 0x6000234003753340, 0x42820502b6a5400b, 0x232009b22401ac2, 0x1400bd20203e7221, 0xd1a51031c22503, 0x9524102c822501d9, 0xa510097320013333, 0x203b430204383400, 0x2b5b520599340030, 0x221404c7b0402fa2, 0x36020c20504fe340, 0x37f231006e23204, 0x66a5201a13120066, 0x232044330301af20, 0x5005d21002982060, 0x3c2a03054832404d, 0x230102c620600282, 0x201a322102bf205], fw [0xf03410, 0x53822100e534301e, 0xd306006a33001303, 0x4004cb20600d1331, 0x40120201a320501, 0x53225037720300a0, 0x33500b835102eb22, 0x3008c21400d17310, 0xb221400a135200a, 0x341009c34000943, 0x4001a86350028213]]
def PTl6 : List ℕ := [fw [0x4d227008334000, 0x39a02014bb04048b, 0x2040043a61022137, 0x314214014d2210, 0x2e000019924102e, 0x8a62028922102583, 0x130004a15030b206, 0x1c2a6001b861404, 0x8c20500572130372, 0x312006322100d420, 0x4000e33000442170, 0x36823103f220700c, 0xf350026023002f43, 0x12047a2040029303, 0x368205021037001, 0x3b232037b6160301, 0x2240172232020131, 0x2007a20404622050, 0x30b20400a1350005, 0x4221030330601f1f, 0x5000c0206029b221, 0x252230035721203, 0x773130003321032c, 0x3120021205007e21, 0x2012b212012a2210, 0x4442060301226006, 0x9a600114a01019b6, 0x3100040000208302], fw [0x1f1e50021b20500, 0x1b21603fa303037b, 0x6150213206028d60, 0x500d9b320043a630, 0xcc20602a9206003, 0xe2100065205010d3, 0x43016d321031da63, 0xb5214001421602, 0xfa31500273130297, 0x321039c203039434, 0x6520704622040, 0xb2320221340014, 0xbb2001c1a04023d3, 0x700059a63009e212, 0x315207029d31303, 0x1da2500a133000b5, 0x2320371204000a30, 0x2002420401de6140, 0x1af212002221000f, 0x634000f4341003c3, 0x3101dc2030210340, 0x30ea6501bb31203, 0x1d6300478350025c, 0x204006f205002430, 0x100b420400e63400, 0x194321003d000004, 0x9a62000132102a12, 0x20048c2040011a63], fw [0x7d203006130301, 0x14b430095a62022d, 0x63502c7204013224, 0x4d2460069a640, 0x144341007c360029, 0x136001353210185a, 0x602c22150141343, 0xb920500f926001, 0x3e350008ea6300d6, 0xa04018c312014120, 0x40191b20031d6250, 0x6a304002120703f, 0xb21300f434001353, 0x410059a64003e236, 0xd2212023221603, 0xd435002116150034, 0x22600b3604006620, 0x50167b0200d66050, 0xf1b4301ee20701e, 0xc2410094304005e2, 0x1503b435001bd352, 0xe7b43001020402, 0x3d340002c23600d1, 0x22400f631203b820, 0x4012233000690000, 0x26221005722502c, 0x22170049a6300a13, 0x400388307020b230], fw [0xcaa6300d671500, 0x5b207018a34203b8, 0x20502fa3140004b2, 0x4000a34301fa2070, 0x11a20400ab303008, 0xea64017d3530382a, 0x6301bc312006c243, 0x1d0306026220401, 0x2620602bbb310068, 0x2160271240017934, 0x262203033e3040, 0x388304019d204020, 0xea21028920500b62, 0x15012e232009a324, 0x3330301bf23001, 0x1b33001deb01012c, 0x217005f236012621, 0x300a000000132030, 0x8720502b8330025, 0xc207026520402413, 0x40005922500d6a60, 0xb5217009500001, 0xa922102b2230009f, 0xa600145340027620, 0x5015c34101a12050, 0x1012020002225010, 0x8250015634001113, 0x3000d52070074221], fw [0xae20400caa6403, 0x1c214048f304038d, 0x2050250212001320, 0x601d572003242060, 0x2f235000f8a23016, 0x821201b435302b73, 0x6012c2320070204, 0x248203024722100, 0x3f2430435225009b, 0x2060092360026520, 0x5009123701d43320, 0x3c3210324204008, 0x8207000222701662, 0x3100b3a63045b207, 0x13221008922601, 0x4d24301c52260106, 0x221002422102de23, 0x71240009d2040, 0x17726000d5205029, 0xb240012536001c92, 0x4000ca00003c5250, 0x19d353000224301, 0x9434000d6a610074, 0x30400a0a61003822, 0x500d6b2400602700, 0x19434101fa204008, 0x5204011b35001163, 0x600095a630153360], fw [0xb6217016823101, 0xf63300043a510295, 0xb02018f20501c720, 0x400da2040348a600, 0x15d20600a9304015, 0xf20302ce34003592, 0x1501140000261224, 0x522001d310100, 0x38227006022101e0, 0x34002e1203034f20, 0x4005971002532430, 0x14e22103e7a6501d, 0x934001d834000202, 0x3101ee2060006214, 0x1e320302d033001, 0xd6214003f262019d, 0x20700f52300114a6, 0x400cf31202532250, 0x111a2302e020601f, 0x1f3000b5236011a2, 0x7004f303033e305, 0x3e9250029863600, 0x382430092330004d, 0x22600d6a64045c22, 0x500882020039a040, 0x1382030361a0300a, 0x52160043b4103383, 0x21010134300f1000], fw [0x116321004820501, 0x61a63004d2200030, 0x3120043b61019d22, 0x1004630500882060, 0x44e2040217205002, 0xc31403ca20701962, 0x3200b3a600083330, 0xf172003d320602, 0xbab0300253340006, 0x2150346a60007023, 0x1000421502453030, 0x2672210298a21014, 0x7a6401f1f400111a, 0x240043a6003ca204, 0x18334006f20601, 0xc522702a82040141, 0x205014d227012232, 0x103712050333b400, 0xec2140056221028, 0x8204008b20400312, 0x401f150300df320, 0x29b24201b8b3103, 0x5521404263400021, 0x224002a3030004b2, 0x300d821601f1f520, 0x2ba635048a230020, 0xe630007022103ec3, 0x401f234000f8a24], fw [0x44fa12037630301, 0xf1f12009e272020e, 0xb4300d520600fd34, 0x1f1500005b3010, 0x1e320201f9224044, 0xe207004121500442, 0x1603c9b0301b0212, 0x12621600d820600, 0x4606014ba150363, 0x3300445360046ab2, 0x332000f2020, 0x30b20500b0221042, 0x1a60011a216005b2, 0x1403486040088212, 0x1ac312036820400, 0x63204038520303b4, 0x3400167000011422, 0x501c2a010428a120, 0x522030173a63004, 0x5334001020101610, 0x37ba03009e243, 0x486330010920600, 0x4f30601d03050228, 0x22401fa20502c432, 0x4017930501f1e300, 0x54205034024001c, 0x1a0301f11050428a, 0x65038d20700a6362], fw [0x14d220005f33001, 0xb02070168217026c, 0x340044e20500ec21, 0x11634001412070, 0x37f3210127207018, 0xc342041633000912, 0x1501322500010205, 0x41a240008b21300, 0x21206041636001f9, 0x2030061216021036, 0x11b34000f86050, 0x15820501b8a23005, 0xb21501b5a2300b12, 0x2600743140063205, 0xd6734006520601, 0xbf22702a920700bd, 0x232035ca60008122, 0x10108221021a2410, 0x3f22002e6224005, 0x22040173a6103d73, 0x1400d22430400204, 0x6a31402e122400, 0x70230022db03009b, 0x2040054206032720, 0x700d66350167a630, 0xc421200f9221004, 0xd2210164a130211b, 0x31004820602c0370], fw [0x4330101bc34200, 0x91212041034003e2, 0x20400d9a1200e023, 0x20158204002ea650, 0x11b370006b207000, 0x2221023d36000da2, 0x3017221700ac301, 0x1b2204019173001, 0xb5a2101f15020011, 0xa620030210044420, 0x700d520401eb3030, 0x97313000e210005, 0x9b1403e220703f12, 0x402402400024302, 0x18621603ca20500, 0xae2240004a130185, 0xa0200ac213032721, 0x2017f24300b22030, 0x11a540444204027, 0x1250012534003222, 0x1201d3b2101d5a62, 0x19e330023fb4300, 0x91210022da6003d3, 0x204008731402d932, 0x9833001653400, 0xd22720221360016, 0xc23103973300185a, 0x501f634000ed210], fw [0x147720013323001, 0xcf30202453040038, 0x221033a312021100, 0x1c421301ea3120, 0x1f1a5201c1226008, 0x720403dc20400662, 0x602c334200b9215, 0x33035001bf23101, 0x6b31203e92400322, 0x2070018210030923, 0x14b636005e2160, 0x24c304011175000a, 0xe22100c631301476, 0x250049a540211a63, 0xac214023122101, 0xcd313006f203015a, 0x36000caa6001dea2, 0x3019bb0500572260, 0x1032160159343021, 0x4304032720600ef2, 0x120043a5401d5a63, 0x209a62038b30401, 0xf1e5400d4221015d, 0x20401d3a63009d21, 0x2009c212003da650, 0x5b2060058226027, 0xe320044c20601a32, 0x170476220029b250], fw [0x34e360020622101, 0x91b2503d437001f1, 0xf41020523703fb20, 0x4025422501146400, 0x1ee20403e2205007, 0x5a230203213012c2, 0x1001da3300220a24, 0x3da0201fd24300, 0x43612009a33001f1, 0xe53012c215010431, 0x40244b0401453300, 0x4f3050191636036, 0x273001fc3210075a, 0x61023fa240330360, 0x211a64000e23200, 0xd9a15008022601f4, 0x20501c7205019734, 0x300fd35001f02060, 0x1f1e02006b204004, 0x6304004423001422, 0x6202abb310059720, 0x2b7340006220401, 0x3e241029fb43006a, 0x210018c3040059a2, 0x50254203048c2070, 0x14b73500e3312035, 0xe2050298b430147b, 0x140291340014d226], fw [0xa531200b3a5201, 0x1522101bf22100a0, 0xa6302dd214025c20, 0x6035e204017c2210, 0xce2300388306022, 0xa243012c21601f1e, 0x103383400150205, 0x1b7303018620501, 0x56321011a2050043, 0xa03023fa2501a732, 0x100a0a250161a130, 0x16d231009fa25000, 0x3020011a03026da, 0x63003432101c6362, 0xb6214031e34001, 0x70a12021e2320168, 0x204008a32102a124, 0x302e2b1302493030, 0x50312046636003c, 0x5240025fa21040ba, 0x302bb60300d9b04, 0x8ea52006421001, 0x1d31401b020603f9, 0x340027c30400d732, 0x1004232103466230, 0x36b230005962503f, 0x12130444205011a3, 0x3400b62160398224], fw [0x231204009235001, 0xaf20201383120251, 0x2300289204000531, 0x2037420301f1f530, 0x8d3200221350019, 0x6210021032401502, 0x12015c34003e9230, 0x3d320701ce21302, 0xd0340006b206021a, 0x232019d20501dc20, 0x401e032102aba630, 0x26202026da61014, 0xd22500e634200442, 0x1002762040196215, 0xdf232005e21702, 0x103500164616017d, 0x3060046303029fa2, 0x400252050039a050, 0x3bc350020b24001a, 0xa204003d60601502, 0x40310212025fa23, 0x38d206005722701, 0xd2227019520402b7, 0x370032720402bba6, 0x30434001ad2610, 0x296b01014bb24034, 0x5a0600e820400a43, 0x30147b130043a52], fw [0x141206016461501, 0xb331401b23130236, 0x372013f20302e4a1, 0x300e130101302160, 0x114a2502a9205011, 0x1a6503272050219b, 0x2401c52140017250, 0x1d3a6002e2a2101, 0x9d206008ea600238, 0x34001c022100d321, 0x19621602aba640, 0x10d321009fb3000c, 0xf232027f343023d3, 0x5001842250295702, 0x1d2210333b2001, 0x5d2050091205029f, 0xa2501d3b41010b25, 0x10430402dd2170, 0xe7a630254227032, 0x2205010530102caa, 0x2400542040066204, 0x80227020522701, 0xaa2120295a1401c1, 0xa2100e6352005e21, 0x400f1a260191b240, 0x24133003e2206025, 0x9207020a36000d9a, 0x6204783060484b30], fw [0x41920601b334002, 0x44b0300303020264, 0x37201d222602b735, 0x1ea3310095a050, 0x1c521500d1231031, 0x20701722160219b, 0x2102712120068206, 0x146221001521201, 0xf832000046360166, 0x226016a221032420, 0x5007e30201f1f310, 0x2ff207037023000a, 0xb03033037004222, 0x30025b3040043a41, 0x220b03018562103, 0x2220401e9214035c, 0x61300f16260362b5, 0x1009fa2102f62200, 0x430a6001f1a5001f, 0x1f020084330000c3, 0x10114a63022cb24, 0x311350008124004, 0x5220401f1e4001c5, 0x210002ea02002334, 0x3006131201bc3340, 0xe521003f2204008, 0x22502cf30302953, 0x204083040322206], fw [0x2143140348a6103, 0x46a6200e630202cb, 0x22700a4321029d32, 0x400ca60500af3040, 0x3d52060014232034, 0x9721003d624001f2, 0x100173a250079321, 0x161a12003962501, 0xb56040147a600346, 0x7210209323022ca0, 0x4000471203152060, 0xb2410212230015, 0xb312041033001862, 0x600412140094321, 0x2fca23024135000, 0x2e6240039a06035c, 0xa61017521200da20, 0x5020133401682050, 0x14ba1402fd320005, 0x6207006d32104713, 0x21005f3200147a63, 0x259206038830501, 0xb020401fb33100a6, 0x3120363323001724, 0x33830501722140, 0x22623201d3b3101f, 0x1104011462502e4a, 0x1402763240275321], fw [0x301227013021702, 0x3d324022c2050069, 0x635025c205026db3, 0x99204018f2070, 0x59a60037b724002, 0xea030288212019ba, 0x630020230003c330, 0x9c204017065102, 0x1e216044e206001e, 0x20301ec240033632, 0x3611020114a600, 0x34932101f1404006, 0x52040191a14022db, 0x13022cb2303bf320, 0x19ba02005334002, 0x4d33001c1b510021, 0x221035ca62009c20, 0x501f150100436020, 0x373010371221000, 0x33300039a0301952, 0x5002d21001f3212, 0x2b1321035c72302, 0x5226022c6050254, 0x240045b20400bc30, 0x401442210219b230, 0x170a6202c0340001, 0x2210349a6200caa, 0x1001924101d0307], fw [0x4421501d3b6100, 0x4371303113400056, 0x214001f321019520, 0x7027933000992050, 0x1f1403004a232030, 0xea0301f521401302, 0x15002eb120091214, 0x3ad21701d5a5400, 0xf43600168206015d, 0x207018f20601d3a5, 0x4018730401d03040, 0x2fb2320059a62021, 0x9b05011173000003, 0x1200602410362a61, 0x361a6300ac20402, 0xfca03008f210009a, 0x3120111b3001c2a5, 0x401c1a2602413700, 0x161a1601f5217028, 0xf2200244b0200756, 0x3500102030034214, 0x1f1101035423000, 0x9920601e62270371, 0x2070168207009b20, 0x50349a6303932600, 0x6b205000f221034, 0x8a630056204002b3, 0x5203b62210164b02], fw [0x53400209a6302, 0xe9304011463003b6, 0x204029d334020834, 0x202a920401f11020, 0x2e1212020ea6101f, 0xa2060043101010b2, 0x400362a210028370, 0x2da3040209a5402, 0x92345017c20201e0, 0x330007d213028da6, 0x1d933001c16260, 0x2893240082203038, 0x2b03001e21000f93, 0x4102c72210288207, 0x127206000470501, 0x1b3600062232038d, 0x2040195206005620, 0x5025422002482040, 0x361a42022b360027, 0xb3140011721004d2, 0x2503242070208312, 0xcc207008232300, 0x95a04021522700ca, 0x70303d4330020133, 0xac20301f1a430, 0x3303300464204028, 0x63250394350037ba, 0x13012c214007a323], fw [0x239341019621400, 0x25204004972000f1, 0x635033034001c260, 0x3040b71400e76310, 0xc4270022da6300b, 0x6232018f204022ca, 0x63022ca03015c350, 0x12034302da30600, 0xcc20400f43210024, 0x32103d4340002335, 0x2233002542260, 0x90221013722100c, 0x1301000461500ed2, 0x32002120402c0350, 0xed21403a420402, 0xa1225004a21002f6, 0x24003f2205046634, 0x62312003e3310, 0x4783400219a63003, 0xa331018730503d32, 0x5022e34300f8b30, 0x239331024471401, 0x9f207027033202c0, 0x32100b8323006020, 0x401b5b3000102060, 0x20ea2300b9204022, 0xe312000a34000912, 0x4008222402a6332], fw [0x9100005933002, 0x703020315204000e, 0x2140043b51000222, 0x302d724001aa2050, 0x1bf2200057224005, 0x5340014a2300219a, 0x6100c020500f2324, 0xb5215041c20302, 0x4fa6201752320012, 0x2300135340003e32, 0x5004d350004f3210, 0x4c33001f1a0201f, 0x9213016e20602fd3, 0x260165330002c204, 0x597300173b3002, 0x4fa5400632060371, 0x20602bf22103ca20, 0x601b020500b82430, 0x174b2002ae33200a, 0x3220027c30300293, 0x400004b4301f1100, 0x144206021970502, 0xf7340010e2320320, 0x230020962103fb20, 0x5003e34001ea3300, 0x3f220602e9306012, 0x7204005420700c02, 0x4040ba2101d3a03], fw [0x269301012720502, 0xcb226026b3030017, 0x20200fd370031c21, 0x5010b230040d3020, 0x80224042eb03031, 0xa225012d32400047, 0x201ed303034a225, 0x213203004423200, 0xb920301ab242014b, 0x646029a343043220, 0x402ae34201476350, 0x25823202bf20400a, 0x7100039aa02017d3, 0x30156330003da03, 0x2c20501c720303, 0xe604005f321008f, 0x3120000330023f63, 0x4783700069a010, 0x6c350003db32027, 0x234102e4a1201ee2, 0x5022ca060039b32, 0x27034200ce23100, 0x1310041522002fc, 0x604030c313022b33, 0x124306005e2100, 0x1a0b3200cc205020, 0x33102f234000733, 0x2000f925001aa202], fw [0x10207023322400, 0x8eb3000aa34000d0, 0x343019164600a634, 0x75b4302b92300, 0x1563200170a61023, 0x42210004a140428b, 0x2048c2060005331, 0x2b33040004b2500, 0xf924000d66140228, 0x22501a3207040b60, 0x4039433002863210, 0x198301009d205019, 0xf20603d436002cb2, 0x24007a20301cb204, 0x55331024136001, 0x1022100af3210060, 0x202008f3040433b3, 0x63207024f7200, 0x311330008c35003e, 0x760402f733000562, 0x601a53430069b03, 0x361a60020f31200, 0x9d202005824300c4, 0x2040233227018d20, 0x6030b2070296a630, 0x4421400ab321013, 0x3240004d243027b3, 0x400d820403bc360], 0x315205]
def PTl7 : List ℕ := [fw [0x6b43001863100, 0x2132100046040034, 0xb600005b13000032, 0x10002a7500347030, 0xc1020001b30003, 0xae500008a5000114, 0x1fb300035603, 0x1e100002332100, 0x2a6070018b410001, 0xa740014100003b10, 0x1fa700000a250, 0x437070022a70002, 0x7f20001763500166, 0x210011f140001b40, 0xfe620004b0100, 0x45f50000ea500022, 0xa60001fb20001c60, 0x50022604003ba700, 0x21a70000aa70001, 0x6a60000200000051, 0x1321000ff65, 0x337040022a0300, 0x31604001fb60001d, 0x60600156340041b1, 0x16a7000261000, 0x44a700014631000, 0xfa6100010000002a, 0x7400000000029a71], fw [0x8b500008b3200, 0x3eb50001fa200013, 0x10200047240011e6, 0x30030b600014b300, 0x2c7140003205000, 0xff03001610000087, 0x40038605002c706, 0x12b60001110200, 0xfe14001d6360022, 0xb70002a604002c30, 0x40008b6000331000, 0x30000002705000, 0xe6210011f160004a, 0x700018a720000706, 0x186150003a0300, 0x17b40000f1030014, 0xb21000a603001823, 0x1001c6350003a240, 0x3af40001b631000, 0xff610001a4000114, 0x10007b210026a62, 0x11e650026b5200, 0x1a63500196140007, 0x1060004a03001622, 0x1000f40600366060, 0xf4000022a04001, 0xaa060027b200045e, 0x60001ca700006605], fw [0xdb32000060300, 0x26070023a700007, 0xa620011100001fb7, 0x4a7300115050, 0x2aa04001aa05000, 0xe704000530300151, 0x26210006000, 0x40e600011f1300, 0xab50002bb210005, 0x20624000660, 0x4001fb400013a600, 0x1f6250004a60001, 0x1e62002c101000cb, 0x210024a70001a204, 0x22030006a7400, 0x30b700017b70000f, 0xf640005a71000ff6, 0x2002ba71000ea210, 0xc1060033321000, 0xfe13002bb61001fa, 0x30001a6070004000, 0x1c606000620300, 0x4101001e6350029, 0xb70000fe120009b3, 0x2002bb700014b400, 0x2c7130016704000, 0x61600221000004a, 0x720011f520003a25], fw [0xaa720009a7300, 0x17a600008b020029, 0xb500013b21000ff5, 0x4002e203001d6050, 0x266240034100002, 0x7e600012b120008a, 0x7300432250007a63, 0x21b40001310600, 0x35a040036a03001f, 0x7600008701002562, 0x4002bb3000022060, 0x246250038604003, 0x16030044603001b7, 0x50026721000ea70, 0x236350004a5100, 0x3ba5000326040011, 0x1010008b70000222, 0x10028b600011e030, 0xfb320006704001, 0x1f12002a6050006a, 0x7500226310005a74, 0x21635003eb4000, 0x186050004b500007, 0x2c303001ea7, 0xeb23000f1060, 0x166030019102001, 0x4b60000462100071, 0x10024b20000ff63], fw [0xea72000fe2500, 0x36607000ba73003c, 0xa70000da73002910, 0x18b43002b7140, 0xaa730027e40000, 0x9a74000f40500147, 0x50037a700003a05, 0xc000001ca0600, 0x8a74002ea060021, 0xb30000ff24000c10, 0x10028b500016b700, 0x15b600001a70001, 0x4a70001bb3000296, 0x14000cb010017b43, 0x606000471400, 0x1bb400023b60001a, 0x1000015b61000ca6, 0x20026a6000046010, 0x40e040045f30001, 0x8305000a00000036, 0x300116040040f50, 0x26020035a0300, 0x27e130008702000f, 0x5000012a20001d70, 0x30011f43000ba720, 0x11f040015b23000, 0x36040002a0300080, 0x14b43001c706], fw [0x1db430005b2100, 0x27e5400237040012, 0x620000ab200010a6, 0x13a6200067030, 0xda740012a71001, 0x1000001a203002aa, 0x500416030006221, 0xfe61000270300, 0x3ae020018b60000b, 0xa500040f03002a60, 0x30021b70001c2210, 0x1cb130024a30001, 0x1a12001150300092, 0x6001a2210035606, 0x1bb43000f10200, 0x37060027e500032, 0xa60001c1000010a7, 0x3003eb70003a1000, 0x2b615000e000000, 0x2a06001fa4000147, 0x21000ca630028b70, 0x106040045f2000, 0x1ab430019b21000f, 0xa63000f5040000b1, 0x38606000fb040, 0x23b030036100002, 0x7f50001140400066, 0x210027f610019106], fw [0x1ab610016a2100, 0x1a650015a710000, 0xa710018a740014a2, 0x500352040008a700, 0x3f7020036203002, 0x7e53003ba40003eb, 0x30000d604002cb70, 0x18b30000b70400, 0x6a03002ca720012, 0xa730034b70001eb4, 0x3003af020011e600, 0x271020017a74001, 0x6a730024b700027e, 0x2000181000011a13, 0x2bb71001500000, 0x27f650028b300006, 0x2600014000003160, 0x50017b210010a740, 0x2ea070045f60002, 0x7e300005603002a6, 0x6000fa640013000, 0x2e703000260500, 0xff120015a720012, 0x27406001310, 0x10014a240005a600, 0x26b600014321001, 0x1e16000070400451, 0xea710018b40], fw [0x27100002750400, 0x1da7400046030015, 0xa3000027070022b2, 0x30018a7500097030, 0x35100002aa07002, 0x7f630021b4300356, 0x1500273200029b60, 0xd605001a70300, 0x27e520003606003f, 0x6030015a310032a7, 0x15b5000007210, 0x1ca710009704001, 0x900000275000026b, 0x40002b3210033615, 0x2a73003520300, 0x1ba74000ab700019, 0x1010017a710018a3, 0x100326150016a740, 0x38a030022203000, 0x5b030027720001aa, 0x740019a620000a70, 0x1a730002a2600, 0xa2300096050034, 0x7050008b300030b5, 0x20b320037b700, 0x1fb32002ea21000, 0x5b600024b6000153, 0x30001a2070027f42], fw [0x2e206000f10000, 0x45e30002b1000004, 0xa210020a73002472, 0x560400006050, 0x1fa730005703002, 0xc7050003a230044a, 0x6000ff05000d704, 0x47030028b4300, 0xfb03000f7140002, 0x100001da75000260, 0x30003a710026b500, 0xe604002e606004, 0x31000033721001ea, 0x740015a70002a204, 0xaa50001da7000, 0x271060019a500033, 0xb21003b630000f61, 0x500066030027f620, 0x4613001ca74003, 0x66040032b610012a, 0x7000442060040e03, 0x1ba75000320600, 0x103210025b020037, 0xb40001fa50002220, 0x40024b3200107040, 0x9706001aa71001, 0x9a63001bb600016a, 0x500015a410023b13], fw [0x26a730005a7300, 0x446050015a62002e, 0x6040027401000860, 0x400446040024b300, 0x40f040040e02002, 0xe603002300000247, 0x300021b500024a13, 0x2e6050006a6200, 0x3b230003c6240005, 0xa62001d100002872, 0x10022000002b7040, 0x20a700005b70001, 0xfa7400236100012b, 0x700004a710023100, 0x38203000e60300, 0x710400037070022, 0xa72000a7040011f6, 0x21a240024b400, 0x45e500015b52002, 0xab430004a6500405, 0x12a40002bb60, 0xe221001710000, 0x3f60200026040002, 0xa21001ea71003a50, 0x3fb70002c7030, 0x38a04003fa50001, 0xd221000e60100075, 0x2e1000027f13], fw [0x11f200030b4000, 0xba200030b430015, 0x3230003204000a70, 0x30021a310018a600, 0x71030005721002, 0x7e650031a60001cb, 0x6100236130012312, 0x25a730024a1400, 0x20a4000057040044, 0x2050028b40000270, 0x40035704003c1000, 0x297040027000003, 0xae400006660002f1, 0x6002eb430007a61, 0x2e207000260600, 0x23a240033b600045, 0xf400028a74002474, 0x32070011e500, 0x1a2060027a62002, 0x7503000b6030022a, 0x740014a300021610, 0x2db32000f10100, 0xfb020030b30001e, 0xa600027400002370, 0x50014b7000236030, 0x2cb430001b20002, 0x400000301000034b, 0x300177210006a73], fw [0x40f600037b3200, 0x2ca740040b02003b, 0x640002cb05000163, 0x1000063600381000, 0x36b430004b71001, 0xa6050034b130018a, 0x30000ca54001b100, 0xba70001a60300, 0x1b21000ea60000a, 0x604001fa60000060, 0x4001f360000aa710, 0x4a610009a72002, 0xe2210029a7300382, 0x40004b51003eb60, 0x2a0000012b4000, 0x1aa04002ba23000b, 0xa650040e500008a7, 0x20017a500017b500, 0x26321001ca21000, 0xaa650009a06001aa, 0x2100217210024a40, 0x4100001060500, 0x437030021a51002a, 0xa24002a205003210, 0x31b13003af600, 0x44a050027a63000, 0x8a65003eb620003a, 0x60036605000fe04], fw [0x23b61000fe0300, 0x2da040018b05001d, 0x6030010a710015b3, 0xfe020030a740, 0x2ca75002f000001, 0xc604000fa620001a, 0x30002f1010003100, 0x366030004a5000, 0x2f6100010a620037, 0xb20002aa030041a6, 0x9b700018b700, 0xea730039b21001, 0xcb700031100001bb, 0x70000da720038b13, 0x6a210026a4000, 0x1a205002ea040003, 0x605002ea24003560, 0x70000b20000ea650, 0xc103000eb60002, 0xaa06002ba2400347, 0x40024a500023b70, 0x9606002330300, 0xeb50003f7030003, 0x70400026310037b5, 0x26b3000071050, 0x23721002da03001, 0x46300006a600036a, 0x4002aa25000ca61], fw [0x11e53000bb7000, 0x3a040016a72003a, 0xa6000096030037a7, 0x30031a74003c6030, 0x8a300036a24003, 0xe1000035a230017a, 0x62000ff600012703, 0x9602004370400, 0xff25003ca60001a, 0xb510023a710021a7, 0x10043705000c1040, 0xbb500003636002, 0x81000011e23003b2, 0x40003e3300011e14, 0x12b200033b7000, 0x33a73003aa020039, 0x710002fa620003a0, 0x70032a73003fa700, 0x11103002ea05003, 0xaf32002b72100115, 0x2000fe34000d703, 0x4b700037a4000, 0x32605000fe65002c, 0x704002ea25003a60, 0x3003430300226030, 0x1330002a207003, 0xe730000f10400096, 0x40010100000f503], fw [0x5635003860700, 0x43010044100001e, 0x6050011e540010b2, 0x10010b70000e1000, 0x3af030015730000, 0x1a6000390000037a, 0x740012603001c603, 0xff130011f6300, 0x1aa0300111050039, 0x10100233130021a3, 0x3a50200001000, 0x25b700012a50002, 0x1b21001ba620035a, 0x24001e6030000b21, 0x1730003972000, 0x34a74003f7040021, 0x6270022323002421, 0x3000461400016240, 0x3f604000ff14002, 0x4a60003fb500023b, 0x210011e64000aa60, 0x3c6040033a7400, 0x1a706003a403001a, 0x6040037a200032a7, 0x4000fe60000d1000, 0x27f400001100000, 0xfe150004713001c2, 0x600107210020b70], fw [0x1a621000f50100, 0x3da730017b300001, 0xb700008a600001a5, 0x21b510010b300, 0x1d621003ca73001, 0x1f530014a6100037, 0x30026b70001aa07, 0xff040033b3000, 0x29a60001d6040008, 0x602003ba30002c10, 0x422100243200, 0x1ea62000aa20003, 0x7b300004203002a7, 0x50038603003aa62, 0x3fa600014a7100, 0x20b4000057050027, 0xf300004b61002b70, 0x50007614002cb040, 0x1a626000ab60002, 0xa100000370500242, 0x140011f650045e20, 0x6a700038a2400, 0x3ba740037a60003a, 0xe65003af50003620, 0x4002fa60001da210, 0x186260018705003, 0x9730001310400446, 0x60011f620006631], fw [0x2cb030011f2400, 0x11f030011e130028, 0xb210000310000462, 0x30029703000fe630, 0x3da740040e16004, 0x1000000320300047, 0x400082210008302, 0x3ba60002e20400, 0x1e70300122200000, 0x705000ff35003ca5, 0x243300021b310, 0x15a60000fe64002, 0x321000135000024b, 0x50002c3050040102, 0x11f50002110000, 0xb6040012b500016, 0x6040015b400001b6, 0xa614003fa730, 0x61000002b43000, 0x7750000962500401, 0x114030024a20, 0x115060001b1000, 0x3ea730022a500011, 0xb200008621000ff0, 0x2001e60400036070, 0x115000001b23000, 0xb43000b70300337, 0x5000f4040015b70], fw [0x1a720000a2400, 0xfe320037b600011, 0xe430040f02001732, 0x1000fe0500017210, 0x3b43002a206003, 0xae600037a500045e, 0x4000106150043a25, 0xfe54002ba7000, 0x2e2050017b600005, 0x321000f625000710, 0x20026a7200283210, 0x11e040021210000, 0x270600097020027f, 0x600041a62000e634, 0x11e20003560400, 0x11402002e6210043, 0x70600115010026b2, 0x1000d625000fe240, 0x1b500035605001, 0xb600040a13000eb, 0x700021101002e607, 0x24340001a70700, 0x40f62003fb60001c, 0x6210011e12001460, 0x5000f4030009a700, 0x45500000f506000, 0x4b60003ea74001a6, 0x60008601003ae03], fw [0x12a60001070500, 0x31a7000067050023, 0x703001fb50001361, 0x300007030021b600, 0x37a300012624002, 0xa203002ea030000b, 0x700044a740032603]]
def PTl8 : List ℕ := [fw [0x5020000e0300, 0x4030000f020000, 0xf320000b10000010, 0x60000f6100005040, 0xf620000f60000, 0xe510000e500000f, 0x400000f410000e52, 0x1010000f6500, 0x4060000e540000, 0xe600000f630000e1, 0xe3200006030, 0xe020000401000, 0x5060000e610000f, 0x130000e620000402, 0x5050000f4200, 0xf540000f510000, 0xe430000f52000010, 0x40000e530000e420, 0xf030000e12000, 0xe63000010200005, 0x10000a600000e40, 0xa540000f1200, 0x40400001030000, 0x4000000500000040, 0x5000050300001050, 0xf430000e41000, 0xf100000f640000f, 0x530000e130000e64], fw [0xa62000, 0xf500000e6500000, 0x1000000a61]]
def PT (s b : ℕ) : ℕ :=
  match s with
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
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_6 : span (Z 3) 6 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 6 0 = true := h_3_0_6
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_36_12 : span (Z 4) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_48_4 : span (Z 4) 4 48 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_0_52 : span (Z 4) 52 0 = true := @span_join (Z 4) 48 0 4 j_4_0_48 h_4_48_4
theorem z_4 : span (Z 4) 52 0 = true := j_4_0_52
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
theorem h_5_336_8 : span (Z 5) 8 336 = true := by decide +kernel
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
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_288_48 : span (Z 5) 48 288 = true := @span_join (Z 5) 24 288 24 j_5_288_24 j_5_312_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_56 : span (Z 5) 56 288 = true := @span_join (Z 5) 48 288 8 j_5_288_48 h_5_336_8
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_152 : span (Z 5) 152 192 = true := @span_join (Z 5) 96 192 56 j_5_192_96 j_5_288_56
theorem j_5_0_344 : span (Z 5) 344 0 = true := @span_join (Z 5) 192 0 152 j_5_0_192 j_5_192_152
theorem z_5 : span (Z 5) 344 0 = true := j_5_0_344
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
theorem h_6_1536_1 : span (Z 6) 1 1536 = true := by decide +kernel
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
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_192 : span (Z 6) 192 1152 = true := @span_join (Z 6) 96 1152 96 j_6_1152_96 j_6_1248_96
theorem j_6_1344_192 : span (Z 6) 192 1344 = true := @span_join (Z 6) 96 1344 96 j_6_1344_96 j_6_1440_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_0_1537 : span (Z 6) 1537 0 = true := @span_join (Z 6) 1536 0 1 j_6_0_1536 h_6_1536_1
theorem z_6 : span (Z 6) 1537 0 = true := j_6_0_1537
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
theorem h_7_1164_4 : span (Z 7) 4 1164 = true := by decide +kernel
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
theorem j_7_1152_16 : span (Z 7) 16 1152 = true := @span_join (Z 7) 12 1152 4 h_7_1152_12 h_7_1164_4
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
theorem j_7_768_400 : span (Z 7) 400 768 = true := @span_join (Z 7) 384 768 16 j_7_768_384 j_7_1152_16
theorem j_7_0_1168 : span (Z 7) 1168 0 = true := @span_join (Z 7) 768 0 400 j_7_0_768 j_7_768_400
theorem z_7 : span (Z 7) 1168 0 = true := j_7_0_1168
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
    ⟨fun i => (76 : ℕ).testBit i.val, fun i => (77 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_107744__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_107744__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282017118930617799648809970011471872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282017118930617799648809970011471872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107744__k10.upper, PEqualNP.Outside.V_meta_107744__k10.lower⟩
