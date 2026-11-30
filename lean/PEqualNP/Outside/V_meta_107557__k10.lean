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
namespace PEqualNP.Outside.V_meta_107557__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffef0f0ff000000) 64) 0xcc00c00000000000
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
def rowsT : List ℕ := [112, 44, 42, 38, 42, 14, 24, 45, 43, 39, 43, 15, 25, 56, 96, 50, 72, 26, 26, 57, 97, 51, 73, 27, 27, 60, 98, 54, 74, 30, 28, 61, 99, 55, 75, 31, 29, 112, 104, 80, 76, 68, 30, 105, 81, 77, 69, 31, 106, 82, 78, 70, 36, 107, 83, 79, 71, 37, 112, 84, 97, 76, 38, 85, 98, 77, 39, 86, 99, 78, 44, 87, 104, 79, 45, 112, 105, 81, 49, 106, 82, 50, 107, 83, 51, 84, 52, 85, 53, 86, 54, 87, 55, 56, 57, 60, 61, 113, 46, 46, 46, 58, 46, 88, 47, 47, 47, 59, 47, 89, 58, 100, 58, 88, 58, 90, 59, 101, 59, 89, 59, 91, 62, 102, 62, 90, 62, 92, 63, 103, 63, 91, 63, 93, 114, 108, 88, 92, 100, 94, 109, 89, 93, 101, 95, 110, 90, 94, 102, 100, 111, 91, 95, 103, 101, 116, 92, 113, 108, 102, 93, 114, 109, 103, 94, 115, 110, 108, 95, 120, 111, 109, 120, 121, 113, 113, 122, 114, 114, 123, 115, 115, 116, 116, 117, 117, 118, 118, 119, 119, 120, 121, 124, 125]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x2, 0xb338ed2d27c1f03f, 0x3f03f03599c7696, 0x93e0f81f81f81f80], fw [0x3c3f057a83df085f, 0x7f5d5f7c1e1f82bd, 0x41ef840f3da68f3c], fw [0x3, 0x3fc00ddddf7bdeb7, 0xdc20975d9fe006ee, 0xeb9ce71aea000aaa], fw [0x3, 0xc0093fd551cf7bbd, 0xf7df7ffde0049762, 0x20a5ad5cf3cf3df6], fw [0x3, 0xfffff333398d6b7d, 0xf7df68a3fffb6888, 0x8c4294baebaeb041], fw [0x3, 0xfffffeeeee7294d7, 0x5d75df7ff556dd55, 0x563108638e38e79f], fw [0x3, 0xffffffffffffffea, 0xaaaaa0820aadbbbb, 0xbdef7be514514001]]
def NN : ℕ → ℕ
  | 3 => 7
  | 4 => 111
  | 5 => 675
  | 6 => 2250
  | 7 => 1367
  | 8 => 72
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffefafe1a7, 0xe21c6d37bb3015ed, 0x994ac0d88691627d, 0x73a98edd489839fc]]
def HTl4 : List ℕ := [fw [0xac40f6b3a97b491f, 0xa805aa35a04fe6bf, 0xa0134a209e158266, 0x9c6d632f93dbca38, 0x8da035868d5d0830, 0x8b9b389284fb25c8, 0x82d8062e7edee29c, 0x7e811c2877e19455, 0x73be03267303348d, 0x6b781a6e6b2ab27f, 0x6908d14668800778, 0x67470779673954c3, 0x670b5633630b753e, 0x5f4886d65b367697, 0x5ab850385980d897, 0x582863de57eed50b, 0x57591c9f45158291, 0x449d24fb435e2a67, 0x421bbe3d40b18b6a, 0x3c8ef9d63ac0219d, 0x36aadd7935ac7669, 0x34e5387e3444275f, 0x33c0fe34321b22b8, 0x3145c314302ef465, 0x2bb0d6b82adebf78, 0x2736454b23a941e8, 0x1fcba6461fbb760b, 0x1d6fa48c1d151456, 0x1cd052081935e757, 0x166957ec165ae01f, 0x1451102f09644dc3, 0x1b59ea50023b136], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffdc814f, 0xff85b90afd4d89db, 0xfa2e1449f79e2320, 0xf5b57ce8f51b6d29, 0xf47f9807f43fc27d, 0xf3ef4c20ec602312, 0xebaf6869eaebe619, 0xea84a161e66eb7b3, 0xe63d6e0ae53f0f8e, 0xe2d2c9cedf27c8f9, 0xdea2b1f6d8676836, 0xd808b298d6afed26, 0xd6099729d4e3c002, 0xd4cf7ac2d4903000, 0xd404ee6ad3bfada7, 0xd1a1a26ed0bffc90, 0xcedd824acdb8b289, 0xc91fec8ec85955f1, 0xc67121f0c4e2fa39, 0xc2184ee7bec7173a, 0xbe20bc84b9ede34b, 0xb6db3d7ab6c0ab06, 0xb64e7199b521aa74, 0xb46bfd95b3b1d2d9]]
def HTl5 : List ℕ := [fw [0x145ae8d513ee79e6, 0x1344fd97130a2b8d, 0x12980c091228d088, 0x11c549d211206249, 0x10d0a78a0fd7f725, 0xf8331dd0f7d519f, 0xe986f860e387219, 0xe2499260db35253, 0xd8eb0fa0d67aaa0, 0xc7efcdd0c4ff527, 0xc3194ee0c2aca6e, 0xb68f8570b499f8e, 0xb06a3990a537109, 0xa490d2009f7b784, 0x9aa4f9509632f2f, 0x94a127e0916d62e, 0x8e8fdab08c6a73d, 0x838715c08253ed9, 0x730e3c906e06d0c, 0x65a5ff8060b209f, 0x5a7d67c05959824, 0x57271d604db2a48, 0x4c413730496687a, 0x471ca29046387e9, 0x3e9374f03db5f4e, 0x3be5935037f0ea2, 0x365e6ae030ecd80, 0x2fd329a0268f869, 0x1d05cdc01c1b7b0, 0x1031c5d00e3ef4a, 0x9e64cf007ec12f, 0x4dad9f0021551e], fw [0x2bfac1652bcfc919, 0x2bb9c17b2b5eb373, 0x2af73b1c2a4e50e1, 0x2a1a9a0329f6dd6e, 0x29e600c9299d45a3, 0x296adc0d291cb1e8, 0x28c28c6c287dfb39, 0x28653bca27d0457c, 0x27aa1a8027729ae8, 0x2707746126fcf27d, 0x2693cfe5257dfd47, 0x25557a73248ee581, 0x24829c1b240152ca, 0x236a589a22e01535, 0x226e99ac224e38cc, 0x224a643520404006, 0x1ff3fff81f2864a0, 0x1ed3bedf1e945558, 0x1e7802541e3363f2, 0x1de5fc031dbdbbea, 0x1d23d59d1c0fbec5, 0x1ba2636f1af1aecb, 0x1a94eea51a8e64a8, 0x19edc24019e1ff8f, 0x19c745b719912433, 0x197d82761963f831, 0x19359a2219251de4, 0x18e27b4118be4e11, 0x173fb1931723cb72, 0x16d3334f16cc14c9, 0x15d2c1fd159abc55, 0x154ec53714c02dd6], fw [0x4234e5e841cd30a1, 0x418785be416afe68, 0x40cf892a40736369, 0x4046cceb3fa7e218, 0x3f8cfd223f8bd013, 0x3f6c56f63f0da9b4, 0x3eff9e913e4dd659, 0x3e3f5f0a3ca4d2dc, 0x3bf18e403bbcbdee, 0x3af9d4343a4cfcf4, 0x398e474039698fa5, 0x3952703c38db41e0, 0x3866d1ff3861ee9b, 0x385d0860384f3331, 0x37f3207d37ed7011, 0x37e653a037c6d7f2, 0x37aabccc370feb29, 0x36f008d635f48c93, 0x35e8731d354f3bfb, 0x35164eb235088abb, 0x34f9f42134c9d1e2, 0x347b28fa339fb3f4, 0x32f217e1329d72b4, 0x3249505331ae4eab, 0x3194cc6a3165b55e, 0x3144d87e30e0ff17, 0x302d44822fa233f8, 0x2fa0b1192f3c6146, 0x2f37e3422e7a5e66, 0x2e01aaf52dee9053, 0x2d49ef2e2cf36f72, 0x2c90547a2c19d20c], fw [0x5a97594c5a287ef1, 0x598557215983368a, 0x5902ff2658d14714, 0x58805dc9584715bd, 0x5804628c57dd81a1, 0x57af76d1571b7414, 0x56e2cc7155e39503, 0x558b690a5488e710, 0x5480efff5277e61e, 0x5265900651dfc779, 0x51925f8a517e1411, 0x51606824513a544f, 0x50e55c0250b048cf, 0x50505e374f629f1d, 0x4f5d68bd4f179e98, 0x4e05ef1f4db6265c, 0x4d5629114c7c102c, 0x4b1e4ca24a8b838c, 0x4a2cc9ca49ce593a, 0x48a6a35e483215c5, 0x468ee3cd468b51bd, 0x46549fe7464c438a, 0x4623ae3d45f08289, 0x4539c9544529c385, 0x4523dea44494c3e5, 0x447bbfd344578b28, 0x4429266143f8b1e0, 0x43e60f7143cc2371, 0x43c768ca43ab67b2, 0x4378e99a430cee71, 0x4298564c4253f3f8, 0x424efe9142447365], fw [0x729485d6714b722b, 0x712cf91470fe0a3c, 0x70df9125706f0a67, 0x6fe866046f500991, 0x6f03f86c6ec68c90, 0x6e9abcc56e689806, 0x6e4d54d66d8378fc, 0x6d5ad5e36d2ea3b5, 0x6ce13bc66c2b739d, 0x6b4ad23f6b3add17, 0x6b2ab27f6b1ea712, 0x6b0ea3ee6a610e7d, 0x6a026e7469e97e0f, 0x6975d8ca68d1d8c6, 0x687e078b68674d83, 0x67e9ad78675d53e9, 0x670981816695e816, 0x6636873b65feb462, 0x658ba42e6520511e, 0x63ee6d1f633a0fa3, 0x62e4817c62bcb941, 0x621cac2961c8dcd3, 0x6194fd49616b2010, 0x615d312361216c59, 0x60f97ab660ae46e1, 0x609bcc1b5f40588a, 0x5e4f2a355dbf316a, 0x5da93ab05d5e7d2a, 0x5d403bbf5c29ae83, 0x5bc9f5555b6972ac, 0x5b58189f5b4bfd13, 0x5b08093b5ae20ccd], fw [0x8397329b8379f905, 0x836494af8361bf75, 0x833b9eba82d8062e, 0x825da99c8255ed23, 0x82394a598132c476, 0x80817d75802a10dd, 0x7fd0caf97f90547d, 0x7f3e2e127f34603e, 0x7f292eb57edf1262, 0x7edf02117ebd74c4, 0x7e99f2917e0ce832, 0x7ddf83fc7d48dae0, 0x7cc75ee57cb8f58e, 0x7c6d7e507c5bc40c, 0x7bae0a8d7b990a45, 0x7ae7c80d7ac1e7c9, 0x7a62affe7a54e01f, 0x7a2a7ab77a107935, 0x79a95788798c25bf, 0x798a2a73797ace65, 0x796e3fef793e2e92, 0x792d667679035c9d, 0x785052d077f8d3ff, 0x779281a1778c7576, 0x7775998576c116a9, 0x76b446ce7665a24e, 0x75ce990075bbd049, 0x757e5d82756e685a, 0x751761ef74e66359, 0x74cb5c9e74c660ee, 0x748d254d73da0e2c, 0x73be032672cb8e96], fw [0x9d3407db9cba1786, 0x9cb76a909c78e630, 0x9c4cb2809b89f2ff, 0x9b3d4bad9b160482, 0x9abbc1729a89cd1a, 0x984b22db97d73bed, 0x97ccc0b096f32c32, 0x96b8a279962b49a5, 0x961383ed95a95113, 0x9505907993c5903d, 0x92f01b46922f690c, 0x91578e1990c899aa, 0x908d62d59089452f, 0x90447cd8904443d4, 0x8ff7f4848fbb62d9, 0x8eafc6d28e70b89f, 0x8dc2dece8d41fabd, 0x8cb6a9408ba64e95, 0x8b114bd78ac3e3e8, 0x8aa1d3d68a0c9b25, 0x89bf3336899f23fd, 0x899d0111895af8ed, 0x8931f67988b633e3, 0x88515d8088207639, 0x87f23e098729e4d9, 0x86cc848686c1c9d6, 0x8690e73f8611f38d, 0x85b8d699858f660d, 0x8574ebd58541156c, 0x852393e484f8a8d1, 0x848cbdc084885093, 0x83c36f9783b1fc9e], fw [0xb8316ff9b7589739, 0xb6fc53c3b6eda5e1, 0xb68d0d1bb6885a5f, 0xb65490edb63af270, 0xb5669d25b4191137, 0xb398582eb3627c50, 0xb2ca2c5db15f745c, 0xb0c0c845b070812b, 0xb06c5187b0509234, 0xb019e1d7af9e0d33, 0xaf814a27aec4d558, 0xaeb56194ae8bcd5e, 0xae60c264ae09be76, 0xadac8455ad75460a, 0xad388946a9b0c1c5, 0xa96359d6a888bb77, 0xa7f1c77ea7d3983b, 0xa7acb039a79ac466, 0xa6dd852da68acf95, 0xa527e456a5171ca0, 0xa360ade0a3459212, 0xa30681e2a1ae1174, 0xa1a1cc33a1991eb8, 0xa194dedba1546444, 0xa12fdc83a0f0cb93, 0xa0afc484a0812a3e, 0xa05ff1f2a04fe6bf, 0x9fa16be79f32f316, 0x9f234e419f074186, 0x9f0221c49e95dbf5, 0x9e8c5d399e57fe6b, 0x9e131cec9d6ed8ff], fw [0xd3651f2ad34181ad, 0xd277517ad22833df, 0xd2204a9ad216c720, 0xd17ee236d13f54d1, 0xd0de9816d0a8dec6, 0xd06b19bbcfdaa994, 0xcf457ed1cf3b5575, 0xcee86ab6ce877ae4, 0xce3a12f5ce18ab19, 0xcdf4194ecde3d47c, 0xcd658a81cd525d05, 0xcd321734ccb7b922, 0xcc650a21cbaff124, 0xcb6013cfca9c76b7, 0xca5dbf6eca09e0cf, 0xc8e9e53ec8e565cd, 0xc7fff8acc5cc719e, 0xc5777b42c55a1e96, 0xc5499b3ac5482dad, 0xc2ce601ac25ace39, 0xc234ee4ac0776852, 0xc0138e01bf9a0e9a, 0xbf4377ebbf2a25f6, 0xbed61e61be98ab9a, 0xbe58ee29be3ec739, 0xbd863341bc675c7e, 0xbc3c2925bc13af62, 0xbbf5da2cbbe15554, 0xbb76cfeabb2967fb, 0xba4a67bcb960d47f, 0xb9428c02b904063a, 0xb8b672fcb8a2f62e], fw [0xed839a3ded57ac43, 0xed34a45ded2b33c8, 0xec4a74c0eb89116b, 0xeb2da570eadfe98e, 0xeabd9a9eea406671, 0xe99fde1de9777211, 0xe8a59f53e8816abf, 0xe847df77e78f2ff2, 0xe76e2751e602b6c0, 0xe5dd35dbe5b54ed1, 0xe5abef19e57a4336, 0xe53ec259e4a589dc, 0xe3c11405e35c4c85, 0xe3301473e322622b, 0xe2c9a0cae24558c3, 0xe19e474ee181f299, 0xdf4e25cedf1701f5, 0xded3e5dbde9075df, 0xde7a368fddee9d0f, 0xdde6f5edddba4696, 0xdd5d5a37dce0eccb, 0xdb0a74e5db039dd5, 0xdad86213da13d2b0, 0xd9a58ae2d95822f3, 0xd940d8ffd90f1cf2, 0xd8951bf9d8066259, 0xd7eeffb3d7b2d257, 0xd7980e98d68d0ff2, 0xd645bd19d5409e3e, 0xd5033c32d4f5ec1a, 0xd4d652efd4b6dbce, 0xd4ac8adbd3971821], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff68975c, 0xfe26404bfdeb14d7, 0xfd64f9d0fd50b6a0, 0xfd298b4bfcdebba1, 0xfbadb07afa7b7cd4, 0xfa422cc7fa2a8977, 0xfa16d318f7fb00b5, 0xf7edb7d6f7336748, 0xf63c6e10f4d1a929, 0xf468ce0af4296169, 0xf416d4caf393f2c5, 0xf317cc00f200dcd7, 0xf1d8e084f1d79e96, 0xf187257ef1234e5a, 0xf0d5e66bf07a55be, 0xefa8fbfeef798674, 0xef66be10ee7d1638, 0xedd1cd3aedb9a73a]]
def HTl6 : List ℕ := [fw [0x6a3924806780566, 0x66dc622063c9ef5, 0x62f9a1c0621165a, 0x61c377906014f1a, 0x5dade6b05b5e5ba, 0x59a0e4e05926123, 0x59183cf058be822, 0x5457d4a053bb761, 0x5397b3f050bced2, 0x501f4ff04ca2c04, 0x4c56fdf04bf32b4, 0x4baf380047807f0, 0x4592cf004495974, 0x446549504459a43, 0x3e93e3b03cccf18, 0x3ca2a4c03b06da0, 0x39d1a81037dbe1c, 0x36d0ee1035fb8a6, 0x357857e03393f67, 0x31e451f0313c74d, 0x2d3e70102b5961f, 0x2682e30024413cd, 0x234517b01f6abde, 0x1efcb4a01c0c71e, 0x1b7a1ef01ad607b, 0x1a602a9019389ac, 0x1735f2f015be50b, 0x14922be00eb7687, 0xaced8900a47507, 0x962954007dc36e, 0x7d107a00748d84, 0x320e5700305b7f], fw [0xcf61df30ce681f7, 0xccfe0a40ccb9f28, 0xcbd6cac0ca0bcef, 0xc98e4cb0c90d271, 0xc8278b50c7d3a47, 0xc7004bd0c4ff527, 0xc436a820c3b529b, 0xc3194ee0c233d69, 0xc2312280bebad30, 0xbd9b4cd0bc68d92, 0xbb8c2c50b9db3ee, 0xb9916400b9111d8, 0xb8626ff0b2ae8c6, 0xae906a60adc036a, 0xac166c60a5bdf25, 0xa4e581b0a3208b9, 0xa21f65a0a218949, 0xa1ebb7809e24a72, 0x9adea8a09aa4f95, 0x998cc950938704f, 0x91fc2be0911175c, 0x8fe369008ddbda8, 0x8b6ebb10889defc, 0x86ff1ae085d767c, 0x8504f73084b1af0, 0x83eeabd0838a122, 0x8253ed907989c8f, 0x79580cd078e6a7e, 0x77a8694076494f8, 0x75ad1920754d116, 0x71340f706e0bd5a, 0x6c6f55906b7e524], fw [0x1416ff5c14063417, 0x13fd810d13f349e1, 0x13e646a713c1e764, 0x13b0191e139e2d90, 0x1395b94b138050d5, 0x137a905c13740f09, 0x1332e8e6130daf18, 0x12d66c2a12b55f09, 0x12b055df128581aa, 0x127a4a1e125dce80, 0x12597330122d7542, 0x122b085811fe9996, 0x11d6fbfc11746ad7, 0x112049151104c113, 0x10bbefc710ac7c9d, 0x10837399107e8445, 0x106f2b88106b6e99, 0x1046d0c4102ce011, 0x101dad40101b5896, 0x1015b40810117750, 0x100f1af70ffa6dc4, 0xfd7f7250fbf2d6d, 0xf5e92d80f53c8c0, 0xf0fb6c40f0bed5c, 0xe9d87530e7d22a4, 0xe7127480e53728a, 0xe3ba7aa0e39740e, 0xe2ff54c0e0bb682, 0xde481360dca58da, 0xdbbb8920db4790c, 0xdb2b6410da6dce3, 0xd7cf0eb0d001409], fw [0x1ad240921abf2414, 0x1ab11cd91a42c00c, 0x1a37e58a1a2b0c6b, 0x1a14ae4219e65db1, 0x19c8f14619ab0a38, 0x19a4d424197d3541, 0x1974084e194ca256, 0x19401fe9192b8392, 0x1914f1991914c36f, 0x190ffd9018facf9e, 0x18fa8a9f18e7413f, 0x18d21e24184a66e1, 0x17f50d7017e0e25f, 0x17d98e6e17c57877, 0x17b131e51787b910, 0x177060911763c9f6, 0x17578f1c17317b47, 0x1727409516d2ee1f, 0x16c9b27716a9b078, 0x16a93242168f39de, 0x168679c016858630, 0x167f8621167e207b, 0x164aa4ca164a833d, 0x16103800160c7dd7, 0x15dc18ea15b360c5, 0x15a7c471155d8a63, 0x154ec53715379864, 0x1507ed8614ecd0d7, 0x14d8bc4b14c43bc5, 0x14c053fb14a819cf, 0x14a1fda6149ef10f, 0x148b545c144ddf69], fw [0x22241cbc21d931bd, 0x21a607bf217b3847, 0x21269bb4211f51d3, 0x20f864bd20d933c5, 0x20a4eec9208c1486, 0x2044aa1a201fa5e9, 0x1fe814fa1fbfa209, 0x1faca6551faa8574, 0x1f7d7bc91f649c7a, 0x1f5b1fa71f473b51, 0x1f3be8981eebd05e, 0x1ede06db1edb2bdd, 0x1ea932c11e7da19c, 0x1e26579c1dedfde6, 0x1de5fc031de1a5c1, 0x1de113951ddceac6, 0x1dbcc88a1d993f2a, 0x1d9528101d7491e2, 0x1d639f811d4517d8, 0x1d275b581d0ce61e, 0x1cfb40171cf4fb8e, 0x1cd9f3691cca8d9e, 0x1cc11f301ca7939f, 0x1c7255811c63d0f6, 0x1c199c111bf53dc7, 0x1bef15671be21ab2, 0x1bc7da301b98acb6, 0x1b85e6951b853971, 0x1b4b44c71b418ae2, 0x1b2ea0351b22a8b7, 0x1b1cb0d71b145d65, 0x1af8b0291ae1debb], fw [0x28d9a188288c81d6, 0x285131a9284b4e11, 0x280ca42b2805092d, 0x27f650bf27ef6ab5, 0x27e48ff327a7f1e7, 0x27a21ea927946d2d, 0x2784847d275a89f8, 0x2754b6ba2733ac5b, 0x272ff8eb27251c30, 0x27070f7526d38b4a, 0x2691afc02688f478, 0x2666987d2661f44b, 0x2633b92e261542d9, 0x260adb7925e40ce5, 0x25dbe7ff25c5b4e4, 0x25af335825ad0fec, 0x25a035cb2596f360, 0x258ef67b258b3d22, 0x255ebb8a255e8144, 0x2503376224bd1aae, 0x24b1015d24a64106, 0x249ba639248ca21a, 0x2476f3e524619c39, 0x24262454241dfc5e, 0x24088f3323ebdd11, 0x23e35bda23df4e0a, 0x23dd1bce23b55de4, 0x237636722319053d, 0x22f63ccb22c9dcf1, 0x22c746672279bfb1, 0x226685d3225ba55a, 0x223eac9c2236bdbb], fw [0x30a52e9e3083724d, 0x3072982430706c71, 0x305f2e18302b6a02, 0x30077b1a30036d11, 0x2fd712d72fc86ce7, 0x2fc50fe42f3b355c, 0x2ed21a4e2e9663e1, 0x2e6551092e5533ef, 0x2e48500c2e3dd3c2, 0x2e0b764e2dfae81d, 0x2df06bd32dc5facd, 0x2db4a3c82db192ba, 0x2d6ec5df2d67a6f0, 0x2d5b8fe22d2731ee, 0x2d142daf2c991642, 0x2c8926d52c868a21, 0x2c2dae332c29d848, 0x2c1881b62c129e40, 0x2c0756e62bf7eeed, 0x2bf0c1bd2bdc7059, 0x2bd01d552b2f6046, 0x2b0d7ac22aeddbb4, 0x2aa9b31b2aa19d06, 0x2a9175d92a864e5f, 0x2a2a9ede2a0c8bcc, 0x2a04b9af29f4790e, 0x29edad9f29dad320, 0x299650e62972a24a, 0x29410a772936a787, 0x2935953529152197, 0x291511bf290a89ba, 0x290708ac28fafaa7], fw [0x38b424303849c4d7, 0x381056c137df0826, 0x37d13d5937c3a6dc, 0x37380d0937352a22, 0x372655e23724200c, 0x371ad7e7370bb4c1, 0x3705d2b136e7c233, 0x36d6b81d3697b480, 0x36763fe1367048f5, 0x360778d735dfbba8, 0x35d516bf359fd88d, 0x3542f6f2350e66c2, 0x35018a4d34e24e4b, 0x34de779d34dc51d4, 0x34b1a25a34ad26ed, 0x34a36a1b3474aabf, 0x345fbefe342742d0, 0x33feb02833fb4887, 0x3369617b334d252f, 0x33434bf33302102c, 0x32fbde2332d3c35b, 0x3295a9de3292fdec, 0x32907ffa3252f824, 0x3247a2983247269b, 0x3209c74932059035, 0x31c9a0c131c59b0b, 0x31c51ac431a4ecb6, 0x31a462b63186a624, 0x3185965d317c38d2, 0x3170a21c31641bc3, 0x313b764a30ee0e5b, 0x30c19c7230c14d9b], fw [0x3f8441fa3f69f74e, 0x3f52cb043f3c0178, 0x3efd31ff3edfc8c4, 0x3ed725573ec68d47, 0x3ea527f33e992cbd, 0x3e8db1c43e1d5542, 0x3de6fd1c3dba286c, 0x3dad0f793d963707, 0x3d8f42be3d7afcc0, 0x3d78b08c3d6f4223, 0x3d6cc07d3d5144d7, 0x3d48cf183d267eff, 0x3d21da343d07440d, 0x3ccaaef33cb14945, 0x3cab8b5a3ca69d76, 0x3c94fff53c7bf3f6, 0x3c66c9723c5cde85, 0x3c1b2bcb3c0dfe81, 0x3c02e55b3b70cd90, 0x3b6c45ac3b039f91, 0x3adcb7803adc9181, 0x3acbfba73ab67dac, 0x3a88957d3a7a722d, 0x3a30bf643a23ac94, 0x3a19659a3a15c72a, 0x3a0e92ae3a089d64, 0x3a016f2639de7db4, 0x39dcbbb439bb3575, 0x39b40737396bf657, 0x3963fe4b394b9bef, 0x38fefc8b38f79bf3, 0x38dd51ea38dad8e7], fw [0x468415da46413d2b, 0x463901c0462d8c9d, 0x461034ef45e024ae, 0x45c0798c45a5ca53, 0x45a1400b458bbcca, 0x4529c3854507a94e, 0x44fe184844d05eaa, 0x44816fb8445e362a, 0x444e5b064448bb80, 0x440764ee43f1d6da, 0x43edd2e543e7b4e9, 0x43e073a843dc25cb, 0x43d9ea1c43b32db4, 0x43a4a84e4332e5d5, 0x43191cc242d481ff, 0x42d142d342bc81b6, 0x42aafce9428b39e3, 0x4281f356426f19c7, 0x425c070942358f06, 0x4224f86b421fcd74, 0x41fc84ee41b3874c, 0x417a854e4114e5cc, 0x41076eb841020cb8, 0x40f4eb9d40ef98c0, 0x40c2fe8540b458fc, 0x40978f3e408e680a, 0x4086ac5b40778b7f, 0x406bcde5405ef5ce, 0x4055081c4046cceb, 0x4007a02d3fe284f4, 0x3fe1e91f3fc16a74, 0x3fab2c123f85e69e], fw [0x4d1c3e9f4cf49ea1, 0x4cb8f0ce4ca736b2, 0x4ca48f1a4c96c748, 0x4c84d9b04c09cd99, 0x4be35df94bd7231f, 0x4bcb52574bbff340, 0x4bb10f4a4b85a453, 0x4b7d170e4b72950a, 0x4b383c644b2963e4, 0x4b21b85b4b068dad, 0x4b051a334adbfbf5, 0x4aa9386a4a9a5fe4, 0x4a7e20984a7a3255, 0x4a6555954a60a120, 0x4a554c0f4a23399a, 0x4a17eda64a17ea33, 0x4a03d08349a6737c, 0x49805a2049802da1, 0x49701f7f49680ba4, 0x4932c5b2491a0488, 0x49165b2b48ec4c32, 0x48ce6026487dd940, 0x487d6aa34854d094, 0x48359a7b483216a5, 0x48307151482fad21, 0x47ffe4d847e901df, 0x47dc8a1347b27ce9, 0x47aab938479f16ff, 0x4775bc4e4744d314, 0x46fa594f46e7d88d, 0x46c90d7a46bb42ad, 0x4699ed0b46947889], fw [0x57740aaf571c1bf9, 0x57122b4156e6e2d6, 0x56833a8a561cc861, 0x55e45ea3559ee5d6, 0x55979f6d556b7bdf, 0x5561020a5558c7c8, 0x549f39ec54906ef2, 0x546893c15448bf58, 0x543ac36853636f8f, 0x530412e553030612, 0x52feabd952cd6e34, 0x529f212b525613f4, 0x5234ffe751f425e5, 0x51eccde351b731f3, 0x51925f8a518b19eb, 0x5169ca045159876c, 0x514a21a15135f7a6, 0x512727a2510efdbf, 0x50d8c8b350950bba, 0x4fe5c49b4fcdd878, 0x4fc0af744fb2b098, 0x4f9758a84f6172be, 0x4f51d4954f179e98, 0x4f094ee14efeb1e8, 0x4eb621304eb149f9, 0x4e9ff2ab4e8e4f8f, 0x4e54faca4e45b776, 0x4e40e7a04e2e83e6, 0x4e2da52e4df1ac51, 0x4dda5acf4dc7afda, 0x4da9b8834d918e31, 0x4d46aeac4d228126], fw [0x5d6309425d5dcbab, 0x5d39099c5d1eefed, 0x5cdbb1a55c835dbd, 0x5c4e2d7b5c267eca, 0x5c25a17d5c1ff5ae, 0x5c08d62a5befd8e3, 0x5bed43695be0e77b, 0x5bda1dfb5bd6853b, 0x5bd44abd5bd0cfc4, 0x5bada50b5b9797af, 0x5b8e946e5b892661, 0x5b81c29f5b721229, 0x5aff6c7c5af52932, 0x5aa922715aa83b98, 0x5a9f1b225a99d47d, 0x5a671c625a5d7041, 0x5a5bba825a5660d3, 0x5a55c3605a3c79e9, 0x5a0d30b759fa5914, 0x59f9b66e59bbc680, 0x59b3f2e059992cd0, 0x595594a459463350, 0x58fdcbc058f012d7, 0x58e1303c58ae9455, 0x58ad3bdd58a89da1, 0x586833ab5860e6d6, 0x583fcdab583c3243, 0x58363027581a7b02, 0x580773a057e897e9, 0x57e4c16357d74f77, 0x57d0143b57b919da, 0x57ac45355785c3d1], fw [0x6462f497645576ca, 0x644c3ad264323d28, 0x6428d15564098631, 0x63fee33463fed2e3, 0x63fc8de463f144ac, 0x63ea04cf63d42c6b, 0x63bc1e4263a0afe9, 0x63921802638ca292, 0x636172cc6346b501, 0x633776de6312ce40, 0x63077f416300fb4e, 0x62b613a1626fffd6, 0x6268abb26256d8bf, 0x624da72f6206abeb, 0x61c10b3b615fc670, 0x61427bfd60f69339, 0x60f5140e60f1c2e2, 0x60bdcb5460b037f6, 0x60ad423660a489c5, 0x60992d9a607c6ece, 0x60303cba5ff92a5d, 0x5f5ac4475f2192f7, 0x5f134e155edf4971, 0x5ed332d55ed225f9, 0x5eca10405eb7ddcc, 0x5eb7994a5ea9fb45, 0x5e926a905e6ef62e, 0x5e666e475e423601, 0x5ded3bdc5de1466d, 0x5ddd81055dc4c36a, 0x5d8ebd315d8add4f, 0x5d8a1dbd5d7a99a2], fw [0x6b564c206b3d7a52, 0x6b283f3c6b21de02, 0x6b11675f6b09fb02, 0x6acaeccf6ac9760a, 0x6ac589ec6aaf36df, 0x6aa744db6aa11cb3, 0x6a97df636a4a873f, 0x6a4325c96a25da67, 0x69c62f7569a45787, 0x69a31b0e69a2a70f, 0x698fbb2369452536, 0x69238777691cd9d2, 0x68e5819468df5301, 0x68d61f8868d1cd70, 0x68acf5e768a9d305, 0x68a8ed4d68846581, 0x685fe74c685c6b16, 0x6828a27167e9943e, 0x675aab9d673a7fa4, 0x67203ea46713d556, 0x66f50c1566eb9997, 0x66d4fed366d2d6b5, 0x66d29d3d66cef840, 0x66c7369b66c5b925, 0x669c69bd6697e982, 0x668945d166785136, 0x65fbccd565d4f034, 0x659f8d13656f0ddc, 0x6524029564fd9588, 0x64ed095d64de9a0b, 0x6497a24764955c38, 0x648c8ffd648c711d], fw [0x71e986ad71a989b2, 0x71a16e37718c837f, 0x7159fb037138930b, 0x7137e5d2712cf914, 0x7111814d70faf770, 0x70fae71a70ea7de3, 0x70df912570d6c2d9, 0x70ad7f2b70a14104, 0x7082e8e27076b0be, 0x70627226705bc4c2, 0x703df33370317e18, 0x6ffcfe516ff63a4d, 0x6fde782a6fbd22e2, 0x6f94e72a6f7682b9, 0x6f51dbe66f48ba9d, 0x6ec484f26ebd3ec9, 0x6eadc10b6e9a6f90, 0x6e4d54d66e4d07a1, 0x6e3ac9786e36860c, 0x6e35f5e26deb1fa4, 0x6dd39efe6da341da, 0x6da1e27f6d324c99, 0x6d1aa2c56ce294d1, 0x6cc1f32c6cb7c817, 0x6cb2ca7f6caf50df, 0x6cae58d76c777062, 0x6c748b3d6c52a659, 0x6c38d3be6c382095, 0x6c04d8956beed955, 0x6bdfed816bd9d2f9, 0x6bb573b66ba3b40f, 0x6b769b816b678aa0], fw [0x77f087e377ee7358, 0x77c339047797c135, 0x7780864377765a37, 0x7775d1157765d2e6, 0x7751753a7717aa69, 0x76eeadca76e23a42, 0x76e1a5b276b19f31, 0x7684c28876617f87, 0x763ccca476325bda, 0x761c4f33761677a0, 0x75fc780575eee213, 0x75df116975d5823e, 0x75bad7fe75b8fd94, 0x75a8e96f75a38147, 0x75933af4756e685a, 0x7566a6d775574ab3, 0x75377c867510e03f, 0x7506192b74eecc69, 0x74eb61e874dc36ec, 0x74d82d5974a8ebbb, 0x7487343074844d58, 0x746b6af57439784e, 0x73e0080073df96cb, 0x73922edc737230c0, 0x734adac37344ecf6, 0x7312d6a972fdb8d8, 0x72d7a50372d0c332, 0x72c6121b72b5eaee, 0x72a3ef13727e1d72, 0x72761e0f7255a12d, 0x7236ee9c72364c5e, 0x7204b6d771ec5480], fw [0x7efe17fe7ee810ad, 0x7ec4a84a7ea72836, 0x7ea1823d7e88b04b, 0x7e86a82e7e77c419, 0x7e77405b7e018cae, 0x7dfce3e17db259b5, 0x7da7f62a7d798044, 0x7d530af27d40c8e5, 0x7d15969f7cf7a823, 0x7cf70cbf7ced02ca, 0x7cd464977cc4fd27, 0x7cb005547ca76e3b, 0x7ca07c577c7f5d81, 0x7c6886997c5c1e16, 0x7bd964bf7bcb2b2c, 0x7bc5cfa57bbb328c, 0x7b79ed527b6175b6, 0x7b312d567ae2d2b5, 0x7ad30dde7ad29260, 0x7ac0d12e7abfca68, 0x7aa201f37a956ac6, 0x7a9029a17a87a0f5, 0x7a80a3217a7cdd1a, 0x7a5fb8b17a58d670, 0x7a55fe657a5437ff, 0x7a2e533b7a1a5e19, 0x7a0a07ca79818e69, 0x794a175778e61187, 0x78bb3e7878b8edb9, 0x78a3094c789c308f, 0x78801d257849249b, 0x781ae9b977fbbcac], fw [0x8587f70e85821e8f, 0x85810c6c856da121, 0x85664c538559f4f4, 0x8550fd968546250f, 0x852a9267850395a7, 0x84d5be5a84c9969f, 0x847a16738470cff7, 0x845f45e98428e086, 0x84054b4683fd3bf7, 0x83e8290a83cb227d, 0x83c4bfc983b231e2, 0x83a1faff838979e2, 0x8388e2e48384696b, 0x837eb64a836783f9, 0x836494af8312e274, 0x82c5d48482c07ba3, 0x8294339b8283a1b6, 0x823639c78215f007, 0x820e78bf81fe8e6b, 0x81e61ef181de7302, 0x81a17d8f8198b702, 0x81910b13816064df, 0x81548f75813884d1, 0x8126cab58122f191, 0x80f72bc080ada1ec, 0x80a9c3d1805d29ad, 0x80568f1380437b27, 0x802312108020ad87, 0x801f54857fb7d067, 0x7f7579b07f6e64be, 0x7f60b6127f5c3440, 0x7f5b8ff87f4acaf7], fw [0x8dbfcaf38d9961a7, 0x8d8863d58d33414f, 0x8d0a3d768cb084df, 0x8c7f56e78c430aa0, 0x8bc7280f8bb32682, 0x8b8db31c8b8c0123, 0x8b6509248b5b43dc, 0x8b19e9d78b098eb5, 0x8afe7ad48add2d70, 0x8ad5a59a8ad4c280, 0x8ac3e3e88ab53080, 0x8a9f455b8a63f2a6, 0x8a6196578a5ec98f, 0x8a430c4a8a1f030f, 0x8a1161a08a084f7b, 0x89fd539b89f13489, 0x89bf3336899fe194, 0x895575e08952e811, 0x895184308919a0c1, 0x88f00e2d88d77493, 0x88cc38d288455d2e, 0x883fd83888317689, 0x88308d9c8804b099, 0x87f4b48687ef8067, 0x87e40c1c87d3d7ef, 0x87b748aa87a6e066, 0x87829a158760768d, 0x87117bac86c19d05, 0x86bef12e86b89f04, 0x867435168671893f, 0x8640906f862fc719, 0x8600586c85dfac50], fw [0x9507aba894ee83b4, 0x94ec2e9694cfc20d, 0x94c5daa7949ec6a7, 0x947fba4f946f8048, 0x945434989424505f, 0x94181b2193ed18a8, 0x93e08290935b5d1a, 0x93477b3d93298f48, 0x92e7414b92ca49c8, 0x92aec51d92a2c172, 0x92860352927ce1d9, 0x92718d6092518556, 0x92389b63920b06a8, 0x9201b7e491e2be41, 0x91d81e3191d20a06, 0x91b9bd3791855028, 0x91499ceb914056bf, 0x912b318191259c96, 0x910ac59090fb996a, 0x90edc45c90d5b7d3, 0x90ae317b90a4ebb1, 0x90a1dfb8909a77a4, 0x908bef35908012e2, 0x905ccfb6905b121d, 0x90525002903e8746, 0x90131c089005e8ba, 0x8ffb124e8fe31a7a, 0x8fd2c7238fcd6c8c, 0x8fa51d268f5cdc64, 0x8f28b6748edb4e85, 0x8e7751638e4f1796, 0x8e3c089f8df8b9e9], fw [0x9ba0bf7c9b825f43, 0x9b7366879b23e8ac, 0x9af7e5399ae977eb, 0x9addb3db9ad5b95d, 0x9ac8162a9abbc172, 0x9aaee7159a904bec, 0x9a8987e89a842b08, 0x9a719ab19a50f9ed, 0x9a4ec4ef9a17af4e, 0x9a015d009a01156f, 0x99e7c00c99cbddda, 0x99b3f89b99719964, 0x996508519912ea39, 0x98fb19ea98debb6f, 0x98d042ab98cf2aba, 0x98c58af39898e280, 0x988b1b90987e66e6, 0x986e6ab3983bb245, 0x983b8984982ff972, 0x982b35fc981aef3d, 0x980f39d697f24d8d, 0x97efa1b697ddd5b4, 0x97d08f6397cdee4a, 0x97a600cb979e4d1f, 0x9776092e970be3f3, 0x96e83fb5969a12c2, 0x9674a55a961f0580, 0x9611d1a395b4cdd8, 0x95aba25995a7dbb4, 0x956e8912955e3a6a, 0x955a30f39518c19d, 0x951621c195128085], fw [0xa4b3f6b8a49f8f8c, 0xa477c402a418bb7e, 0xa4121d59a3fafa50, 0xa3d69b0da3c4c747, 0xa3bb900ba389cdd3, 0xa30f5a83a2d23901, 0xa2b37ae8a2755532, 0xa1a913f0a1546444, 0xa1468bcfa129245d, 0xa11487eca10746fd, 0xa0f41f40a08d8b73, 0xa059767aa05966fc, 0xa04ade499fb39ddd, 0x9fa202c79f94e7f4, 0x9f8ef1059f6be57f, 0x9f37fff79f2ecae2, 0x9f28c17a9f08ce39, 0x9ea128259e8f76a0, 0x9e8f227a9e4ec6f2, 0x9e353fe89e1745a7, 0x9dcfaeb79dce0605, 0x9daf4fc89d7221be, 0x9d55b38b9d516173, 0x9d30b73e9d07668f, 0x9d03f9849cc5cf16, 0x9cad98749c7de138, 0x9c7a5c529c566dc7, 0x9c2a25009bf5eb29, 0x9bf442ca9bf3b93b, 0x9be4cc1e9bdc0e0f, 0x9bd342b69bbd784d, 0x9badc9e99ba6514c], fw [0xad0ff3c0acff05b6, 0xacef6f2eaca6c8c5, 0xac7bc76eac7b50af, 0xac21c4c2ac0aa7b3, 0xabd55580abd49748, 0xabd45cd3ab7f7577, 0xab5bbff2ab40731b, 0xab3c5567aaec4270, 0xaaeb9f55aae1138a, 0xaa5773b5aa484891, 0xaa42f9b6aa20b652, 0xa9f1a1eaa9bfbeb1, 0xa989f6cfa96359d6, 0xa95bcaefa901b4a2, 0xa8f7e9d1a8a0e3e3, 0xa888980ca85f1a8a, 0xa7c9ae80a7ba47ff, 0xa795b8f8a78cf2ad, 0xa723595ba6fc1e72, 0xa6e9c036a6e18102, 0xa6e05be3a6de6620, 0xa6dc52e1a6b7f39e, 0xa6b6882fa6a5b79c, 0xa696685da683d35b, 0xa6623c2ca5f1dd9a, 0xa5cc5561a5bb3c2c, 0xa5b93e6aa5b3dd4d, 0xa592b4b5a561188b, 0xa5454cc6a52d132e, 0xa5163e66a5160d78, 0xa51112cfa4d8ef6e, 0xa4cd9a9da4c711cd], fw [0xb4a2a613b4900b15, 0xb483f846b481734e, 0xb45612b3b3d3013b, 0xb3c5366eb3b45fa0, 0xb34c893db2f6d45e, 0xb2d51211b26a6533, 0xb2296446b2212a49, 0xb218c414b20bba4a, 0xb1d7d2e0b1d789f4, 0xb18706f1b176a0c2, 0xb1550c7eb1338714, 0xb113006bb0def6c8, 0xb0d71086b0d16afc, 0xb0ce481ab0b7f1b8, 0xb0932fceb0929107, 0xb080e02bb053d1c2, 0xb04db4efb019513a, 0xaff14c51afda21a1, 0xaf78bb15af7873e0, 0xaf6048edaf50449b, 0xaf33dc74af2ccfc0, 0xaf14fec9aef1d033, 0xaee8111faec255b5, 0xaebcaa02ae94cff6, 0xae84790fae837d39, 0xae7891b7ae6880e7, 0xadfdb31bade1ef49, 0xadb34734ada8ab3b, 0xad985bcbad5fbef3, 0xad4a6d20ad3cd71d, 0xad3b0b06ad38cc46, 0xad2469c3ad229d4f], fw [0xbc5ded63bc36dcad, 0xbbbd4abdbb8d1e34, 0xbb6fe2cebb64dba3, 0xbb413108bb2967fb, 0xbb200f11bb019f96, 0xbafb0b93baf3c919, 0xbaf11d42baf0799c, 0xbaef5233bab437a7, 0xbaa311adbaa168c7, 0xba97f782ba3b02eb, 0xba1c775dba142e43, 0xba0fdc61b95d2417, 0xb931070bb904063a, 0xb8cf02a8b895f001, 0xb861724ab8466a46, 0xb829da49b823fad7, 0xb823c90cb8140a5b, 0xb7fd6445b7f803cf, 0xb7ee1411b7a16679, 0xb78e0ce9b773981d, 0xb76d59f3b753fe8a, 0xb74c32a0b7265e4e, 0xb72596e3b6ee8c0d, 0xb676ba3fb66a7019, 0xb63af270b6184b05, 0xb615ce2fb60867b9, 0xb602b199b5d5c81a, 0xb5b549aab5985553, 0xb5876539b58195b8, 0xb5574550b52957d4, 0xb5211b73b50e9a17, 0xb4f2f5a0b4d73f94], fw [0xc4c0afcdc49dbbf1, 0xc48ff124c48a21e5, 0xc48908e0c4656cac, 0xc4279528c426912a, 0xc4260fbac3de5eb9, 0xc3990087c38c4d8f, 0xc338ef2cc2ee5264, 0xc2db5868c2a8ff18, 0xc21e7af2c21c5341, 0xc20bbad1c1fef8a2, 0xc1a6037ec18703a6, 0xc1555ae4c144f26b, 0xc107f2f5c0e968e8, 0xc0be6629c0991416, 0xc087fadcc07a331e, 0xc06f185ec0623fbe, 0xc05ef08cc0568489, 0xc04bac27c0225816, 0xc021b06fc00078ec, 0xbfe60045bf9cedd7, 0xbf90eabebf7c965b, 0xbf7aed9cbf4f33c5, 0xbf442f87bf4382cf, 0xbeb1a9d0be90f5a3, 0xbe88de5abe69ed3a, 0xbe631681be58ee29, 0xbe18f180be1194b1, 0xbe038c78bdea849a, 0xbdbb8140bd922688, 0xbd77dca0bd4bccd5, 0xbce3baecbc9f5be1, 0xbc9b3dcabc797b86], fw [0xcc6a6815cc692b7f, 0xcc3bf0c8cc0f397c, 0xcbee4e38cbc2e694, 0xcbc1d18dcbabc3c9, 0xcba91fcdcb561b42, 0xcae332f0caae2191, 0xcaa861efca95cb01, 0xca8d8f6dca68ae82, 0xca3de324ca2b365c, 0xca1f9328ca0dc600, 0xca076079c9f3315d, 0xc9edc395c9e5a566, 0xc9ddd791c9ddce6d, 0xc9dd92d9c9cc036c, 0xc9b04776c9a2f619, 0xc989dbd4c9742314, 0xc95d0da1c90170d3, 0xc8ed2950c8e565cd, 0xc8ca4f2bc8c0d234, 0xc898882fc893df27, 0xc7f13eeec7bf30a4, 0xc7711023c76249e8, 0xc75ff899c749ddcb, 0xc714e1f9c6fc75dc, 0xc6ddd3b0c675f83d, 0xc66cd286c64ce692, 0xc621e2c7c61d7fef, 0xc617fc56c5c75517, 0xc5bdb056c5945ef0, 0xc51bbe0cc4ffd383, 0xc4f48e94c4f3767e, 0xc4d789d4c4ce561d], fw [0xd28df5b1d280a981, 0xd27dbe04d25a663a, 0xd229ef25d1fd941c, 0xd1e05835d1d6e2c0, 0xd1d3b6c0d1c1e897, 0xd1ba51b5d1a18252, 0xd19b1263d1775d26, 0xd17711bdd1727b91, 0xd1405b08d12e880c, 0xd104b390d0d65a84, 0xd0a7087ed097ffeb, 0xd08bf6e3d0854a5e, 0xd07108fad04a97fc, 0xd027be6ad025e54f, 0xd0157bc5d0088131, 0xcfe46c59cfa1035d, 0xcf979740cf720030, 0xcf595f38cf4beb77, 0xcf2b1d00cf07134e, 0xcf02cb7bcee3ac36, 0xcee0249eceb9ab5f, 0xceb70590ce80f103, 0xce4fd496ce3a12f5, 0xce014c0ccde450b9, 0xcdd64985cdd1ab4d, 0xcdcd4af6cd8fb069, 0xcd88d63ecd7b3462, 0xcd49ba17cd425ea5, 0xcd392ecccd2dcc73, 0xcce05278ccdd4493, 0xccd489eeccc98eb6, 0xcc90a79fcc749b15], fw [0xdb16ce09dad9c143, 0xdab0601cda8c5954, 0xda66c3cbda33cae1, 0xd9d98a69d9ca2222, 0xd9c4e0c9d98c227a, 0xd9898c79d96342e5, 0xd95822f3d957ab42, 0xd93f7d80d93c248a, 0xd90f1cf2d8e284d1, 0xd8bc556ad892301c, 0xd885edaad86b9961, 0xd851b528d83bcad9, 0xd813eec3d8061524, 0xd7d4e090d7b28522, 0xd7815179d770e8af, 0xd72d5b0ad71e7326, 0xd6e69485d6d70820, 0xd6b6b6c3d6ac7baa, 0xd663b83cd64d58c0, 0xd648c4c1d63de44c, 0xd60b76c2d5e9244b, 0xd5c9a81ad59e0624, 0xd585b7a8d569773c, 0xd5139afbd5117890, 0xd4f0ca70d4e6e5df, 0xd4a112a0d48d4f14, 0xd47a8ddad45c12eb, 0xd41e235ad3f6f6f4, 0xd3dc90fed3d0bb6b, 0xd3b90d1ad3897e39, 0xd34635dcd2f83bbd, 0xd2cedffed2c3ba70], fw [0xe2e9052ae2c2f155, 0xe2b3e9c1e24bf462, 0xe2333b2ce206e5b8, 0xe1fe8c73e1f2a8af, 0xe1e6ba2be183a120, 0xe1762638e16f0331, 0xe14ce645e13d435c, 0xe0ca4347e0bdbc14, 0xe0a9bf63e07cdb58, 0xe053f0d6e02a9bc3, 0xe01cca6ae0188d60, 0xdfdf298ddfd20436, 0xdfcaf8e1dfa727b4, 0xdf6cff8edf6bd673, 0xdf14b155df094571, 0xded9cfa6debe87d7, 0xde92d345de73352b, 0xde6868edde60e34f, 0xddfab616dde6f691, 0xdde275cbdddc6383, 0xddcc7d0fddc8074b, 0xddb7f2bfdd78c027, 0xdd65b017dd3734cf, 0xdceee154dcd4fc93, 0xdcc73a6fdca17965, 0xdc8c8c43dc408714, 0xdc3c9036dc2c97e2, 0xdc0d1703dc0a857d, 0xdbe3a5aadbdf4b37, 0xdbd5951cdb91e348, 0xdb7d0634db6bf052, 0xdb3d4d68db395634], fw [0xe91c3f15e8dea979, 0xe8dc9a2ce8d5a6b6, 0xe8b7780ce89f9b46, 0xe88c577de881284a, 0xe880a56ee86b6977, 0xe856aafbe8418b28, 0xe833c05be833a423, 0xe7999ce8e7903218, 0xe78cd3a0e6ffd159, 0xe6ca5be8e6ae693b, 0xe6a5fc5de658946e, 0xe647e0efe62e4a50, 0xe62568fae60136fc, 0xe5e82299e5bcc73c, 0xe5b54ed1e58c5e53, 0xe57d3f47e560deaa, 0xe5592a21e556a489, 0xe5552c53e52bdba4, 0xe52b4b13e520a154, 0xe500742ee4f2ad5a, 0xe4ef35b1e4e0270c, 0xe4a74bb4e466c44a, 0xe43c43a0e42c3bd1, 0xe40b8f7ae4050251, 0xe3fae847e3cc04c6, 0xe3b65619e3b0b31b, 0xe3a6b2d4e38b17f4, 0xe37ee4e8e36f9378, 0xe36af882e354fb37, 0xe34567b5e3406aeb, 0xe3220e59e30026ab, 0xe2f825bae2f302fc], fw [0xf1fd0cbbf1ed89bd, 0xf1e316c0f1e04d65, 0xf1c06cf1f1b5aab8, 0xf195aed1f170b646, 0xf14fc524f10ba91a, 0xf0e78520f0d5e66b, 0xf0d2ba59f0c6b8c2, 0xf0ae5a17f0a4ce70, 0xf044f063f0254fbd, 0xeff6f373efef76d1, 0xefb4c720ef972720, 0xef7c978cef700d9f, 0xef618e71ef54a76d, 0xef53a31bef436cf1, 0xef22a5b0ee8807f4, 0xee54c84aee4239cc, 0xee1291d2edbaee6b, 0xedac1c7aed839a3d, 0xed797f7becfba43f, 0xeceb86e2ece21006, 0xecdc8e80ec9c3917, 0xec939e5eec92da5f, 0xec7797d2ec6aa9d3, 0xec50eb6dec00768e, 0xebe00520ebd3928d, 0xebb11bf7ebae42e8, 0xeb78595beb360c65, 0xeb318d25eb2af16c, 0xeb150f38eac7a749, 0xeab3fe52ea6147dd, 0xea4ea6d3ea4045a0, 0xea34ddade9617f8d], fw [0xf89499a7f893e17f, 0xf88716e3f87798c4, 0xf80d341ef7d2d593, 0xf7bf2441f7b7fd73, 0xf7aa4440f77a2496, 0xf76de667f75fcce0, 0xf75cdc51f74af7b9, 0xf719c958f6fe6bfe, 0xf691ebf1f68cf5fc, 0xf66869fff63d0457, 0xf624f52ff61aa349, 0xf5eed097f5c57990, 0xf5936640f58786f8, 0xf57a03f5f56c2e54, 0xf56b8728f55ba807, 0xf531f3acf51f2a97, 0xf51e1f39f4f30e42, 0xf4f0f827f4e624d0, 0xf4e2c9bff4cb402a, 0xf4cb16b8f4a14472, 0xf478a052f46ae7bf, 0xf466fbe0f43d0c85, 0xf41c81daf3e387a9, 0xf3cf9a61f3ccc8df, 0xf3ca6f23f3bd3e9c, 0xf3b3bfe0f38dac0b, 0xf376df21f36fd6ad, 0xf32a8a6bf32648f4, 0xf2fad227f2ec950f, 0xf2b1ff13f2877b6d, 0xf285b3fcf269366f, 0xf2652703f2204430], fw [0xfef4ae31fee3be1f, 0xfed57cc1fece6ba4, 0xfec3b7ebfea57a0c, 0xfea19742fe793a1b, 0xfe542f53fe160eb0, 0xfdf1b7dafddcc9b5, 0xfddca1a4fdd65bea, 0xfd9e1f2bfd95dad6, 0xfd94f3fbfd8906ae, 0xfd6ff230fd5c729e, 0xfd56e9f2fd547a0b, 0xfd50696bfd356489, 0xfd344536fd07121c, 0xfccfa811fcc126ef, 0xfc99716cfc7e9f9f, 0xfc7bd6adfc45bfc0, 0xfc406c0bfc3ad0ea, 0xfc2d01fffc1108ee, 0xfbf3041cfbee3eb3, 0xfbdf9a10fbcd8d42, 0xfbadb07afb9475fc, 0xfb71d9ccfb2dbb8c, 0xfb1188d7fa9d98bd, 0xfa8687cffa781f1e, 0xfa724b4afa66c4c9, 0xfa50453dfa45ab4e, 0xfa0c614af9f80f0d, 0xf9e17794f9aaa71e, 0xf99cfca7f987aaa4, 0xf975212ef955eb94, 0xf94dea20f936242d, 0xf9101494f8e20196], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff1350cffb8b8de, 0xffa218c5ff470842, 0xff3c4a28ff16e5ad, 0xff155f04ff0d2370, 0xff07410cff073adf]]
def HTl7 : List ℕ := [fw [0xd7cf0eb0d3d3ed6, 0xd3187410cf6157a, 0xcf470d60c952e9a, 0xc8278b50c7004bd, 0xc436a820c10dfcb, 0xb1a47b10b0a2b74, 0xb004da80afd2ac6, 0xaafc2d70a921391, 0xa748e1a0a1faacd, 0xa0850ef09e63520, 0x9adfa82084b1af0, 0x74c8706074026c0, 0x69b0919067af81e, 0x642fe0d0627a43d, 0x5c2155905b9f3b3, 0x594b73d0580905f, 0x533287004fa4845, 0x4b9bfad047807f0, 0x40ba1300406bf03, 0x40278fc03e9b861, 0x3a33e1c032a7f7e, 0x2f5d82c02dadea3, 0x2cfc68f02b5961f, 0x2a8703d02682e30, 0x24e478101fc2c79, 0x1f6abde01704e40, 0x139acdb010b358d, 0x8e759500868f04, 0x8158da007f5e09, 0x7d3f370030f584, 0x305b7f002fd748, 0x2ca0b50001af8d], fw [0x18fec23d18fd1d99, 0x1844dee6181d032c, 0x17cf229e179c7fda, 0x178f7bb81763c9f6, 0x17578f1c17317b47, 0x1708130416f088fc, 0x16eaef3c169072ee, 0x168cd00f16858630, 0x1651ab001612675f, 0x15d2bcd815c4ff70, 0x15c2539915b2b857, 0x14a7582b14a3f907, 0x148b545c1474b609, 0x141dc66314178164, 0x140d9f3613f2fcac, 0x13f1921213d3631f, 0x13b0191e138050d5, 0x1348d91f1332e8e6, 0x12b24d9c126daa9a, 0x12146a0111d54f81, 0x11c2a076115b8380, 0x1149a91a11385288, 0x111efed911092242, 0x10fc412b10e9815c, 0x1085607b1059cfc1, 0x101b2bc50ffb68bf, 0xffa8e2b0f6b0baa, 0xf35a3a70f062240, 0xeed221f0ed4690d, 0xec1f98a0eae5538, 0xe8a765d0e74919b, 0xde275020dc80ab5], fw [0x262396cf260d6a23, 0x25da8e5025affc87, 0x25a0b82c255ce8f9, 0x25185801250830d4, 0x24fc6cb324d01848, 0x24b2298b24af04c4, 0x24776f8424619c39, 0x23fd544223aa88ad, 0x23aa8824233ac897, 0x22f935bf22ed60a8, 0x221b142221cdac33, 0x21326fdd20e5796f, 0x20d933c520ce0648, 0x20a27f3f201fa5e9, 0x1fd5843d1fc63419, 0x1f78cc2a1f34a1be, 0x1f0531191ee739cf, 0x1ee56e131e777633, 0x1e2c18df1d8fc038, 0x1d49003a1d095239, 0x1ceda62f1cdfad10, 0x1cd9f3691ca7939f, 0x1c3d4ea91c27e266, 0x1c23d8881c0f4ad8, 0x1c0415821be01ace, 0x1bde762a1bd9be0a, 0x1bd4e62a1bab1416, 0x1b6f1fb81b4a89ab, 0x1adb851c1a84c041, 0x1a3dc5cf19d9a1a2, 0x19c47abe196ca927, 0x19622bfa191da31e], fw [0x328d12c332634299, 0x31f9940031b8a94a, 0x31b03425319d10dd, 0x317c38d2315a895b, 0x310d216c30fcf7c8, 0x30b6dc233047666e, 0x301d015f2fe5d94b, 0x2f89f8a52f77ccf2, 0x2ef184ce2eee61ec, 0x2eb954492ea41cdf, 0x2ea0f9fd2e9241bf, 0x2e90039a2e66c215, 0x2e53920e2e449ca3, 0x2df06bd32db860e5, 0x2db2c20b2d660ddd, 0x2d4c7ef52cf29d1c, 0x2c54c3de2c2dae33, 0x2c1a2a212bdc7059, 0x2bce0e352ba63fd2, 0x2b8ee0322b38576d, 0x2af71ba62ac87874, 0x2aa98ab22a3763dd, 0x2a348eff29e11646, 0x2952275a293cec0f, 0x28ff042728b82ad5, 0x2822afcd27fbf239, 0x27e580da27dc2ed2, 0x27877b61275a89f8, 0x2754b6ba2753366e, 0x2737001e27321b1d, 0x27038ecd26c0fdb5, 0x267395c6262d72a2], fw [0x3fc61d503f840eff, 0x3f78b5613f5abe50, 0x3eb939683e9cf128, 0x3e6bd1793d6cc07d, 0x3d50c7693d21da34, 0x3d0dee603c403988, 0x3b042f753aaf472d, 0x3a7e07353a6f6ed8, 0x3a44bbb23a309f46, 0x3a1e7c0139df53e3, 0x39cb3de339bb3575, 0x39b4073739b2bc73, 0x39989142394a01d5, 0x394755fe38f5b141, 0x38ed6a8338bcc9c3, 0x38ada92e388b3533, 0x388448a93822d6e4, 0x37d504ef379f2357, 0x379bec11377a7aa5, 0x373c7a5837280440, 0x3724200c36e7c233, 0x36d6b81d368d08ae, 0x366b72e2364faed8, 0x3623b4e036223a79, 0x3600610d35de2c86, 0x359ad2fe35442d16, 0x35126ade34da2318, 0x349a01db34814390, 0x345fbefe342742d0, 0x33b234d333714f92, 0x33191bb432f75966, 0x32b7e1bf32a9f177], fw [0x4aff26ee4adbfbf5, 0x4adac5fe4ac0ad28, 0x4a4493734a4143f6, 0x4a17f4e949f8982b, 0x49f3dc0749c8a71e, 0x499813ee498fe0fd, 0x494e2bc74932c5b2, 0x48a36a124854d094, 0x4853b36648340729, 0x48307151482a89bf, 0x4807350e47e8c577, 0x47b27ce94797ae82, 0x476798954764d4b5, 0x471a698e4714ec69, 0x46cb1bc346a4c8e4, 0x46564063460ee7cc, 0x46075ec845f9de21, 0x45e024ae45dd2594, 0x45b7e68b458b46e6, 0x457bd52e45770e02, 0x4552ae9845061404, 0x44e5a0f444b655f1, 0x4435cabf430369d0, 0x42f4259e42a9ee8f, 0x4295b571426f19c7, 0x426c3c3442297458, 0x41efdfa74156f305, 0x41076eb8409e092b, 0x4058efd1403640f7, 0x402619ca4007a02d, 0x3ff176163ff11df2, 0x3fe2bff23fd1aa85], fw [0x5694a0225685e868, 0x5665ac53564d4036, 0x562ef3dc55a16b4b, 0x559dbcbe5554035c, 0x55483bde554045b7, 0x553f30e5551c539c, 0x54e07ede54d0a569, 0x544376da541f2077, 0x53f8dbb953bb85f7, 0x5366cdd2525eed26, 0x5245ed36522eed11, 0x52291f445225fc62, 0x51ed6f2451d89473, 0x51a9980b5169ca04, 0x515c301c50e3d442, 0x50bbd8a850bb30f1, 0x50966c535058bd4f, 0x5055093650308d46, 0x4fa574b94f9c7681, 0x4f9776f84f4a0f09, 0x4f20464b4f101f1e, 0x4f0c16934efe5540, 0x4eb149f94e9298a1, 0x4e69b6784e40e7a0, 0x4e289b034e02be86, 0x4dfe0d674ddb3314, 0x4d273f8e4ce5dc4f, 0x4cbaf9d34cb8f0ce, 0x4c77ef3e4c3eedba, 0x4c2ec68d4bff3734, 0x4bb33a834b98796c, 0x4b65d2944b383c64], fw [0x62e31b3962d32611, 0x629013eb6268abb2, 0x625ef78f62214bf8, 0x6204210861b4bd7b, 0x612ff28a612e4d25, 0x6129a06860f8c981, 0x60f5140e60d9522c, 0x60d488826099be24, 0x60983517608b6886, 0x6086fe555f5a4858, 0x5f1fbcb95f1cd1d0, 0x5f09ad195eb2e600, 0x5e4e99f95e120e94, 0x5e0a75b95def89a9, 0x5dc690e15db5a1ab, 0x5d4a6e985d15a190, 0x5d14feea5cdeb84d, 0x5cdea1a95c9139ba, 0x5c7e96cd5c633422, 0x5be0acf55bdf47cb, 0x5ba4ff275b934506, 0x5b129be75af329c9, 0x5aa922715aa10c4d, 0x5a5caa085a5bba82, 0x5a51d1815a0f4219, 0x59e6955b59bd27c6, 0x59a59d4f59902f4a, 0x598c0a245979dbf9, 0x597586ee593ea235, 0x592e98c758c3a696, 0x581088c657c3bfe5, 0x577ca1e157560be4], fw [0x6c748b3d6c4ac7aa, 0x6bf243bf6be90492, 0x6bd9d2f96bc4c123, 0x6bc318506bb66820, 0x6bab04456ba3b40f, 0x6b564c206b43eaed, 0x6b0ba0b46add6234, 0x6abe38c56abc52e9, 0x6ab8cb3e6a986218, 0x6a985b696a6eeafa, 0x6a63c5886a4496af, 0x6a1abb576a001ef2, 0x69dd23ae69ce5cba, 0x69b2b7036980f4cb, 0x6961f7b769567ad9, 0x68fec48568dcecd4, 0x68d61f8868846581, 0x68844a3a6868fdbc, 0x683f53ce67dd6e13, 0x675245256729857a, 0x66ad607e66785136, 0x6633641865e16d94, 0x65c1da2d658cb56f, 0x65627c696538d9f7, 0x64b283296480d8c8, 0x64705cc9645615e5, 0x63fed2e363baaabd, 0x637546256356acea, 0x634bf576634a85a2, 0x6327de366323b0e2, 0x632185c563208e00, 0x62fe8d8762fdb7c6], fw [0x7978578b795dc3ec, 0x790a0e8478d905c1, 0x784a6dd977fbbcac, 0x77e9ae4777da0f1c, 0x77c95791779bc88c, 0x7789d407775a9355, 0x77289d77770a7d30, 0x76ef04e5765e4e22, 0x761112bf75f2ed7f, 0x754b937e74e13281, 0x74ad0fce7492af80, 0x7490209f745fa7df, 0x745e880d744c81bd, 0x741b6eb874154058, 0x74103a3673f84964, 0x73e7417b73ab1752, 0x7329b24572cf116e, 0x727ae059721b5717, 0x71f45b1e71e986ad, 0x71c481f271b03292, 0x719f4338716b292c, 0x7167c69871603579, 0x7156233c714f56cd, 0x70ea7de370df9125, 0x70ad7f2b703235ce, 0x7025030e7016fd2b, 0x6f83c3786f4897f6, 0x6eb033496e84b6c8, 0x6e4d07a16e15294e, 0x6e08f29f6da97303, 0x6d33b0346cfc13e8, 0x6cc169836ca26ae7], fw [0x85dbc41f85c131d9, 0x855ef161854e0f38, 0x85160056850395a7, 0x84fe762984fb1813, 0x8443d89c83fcf108, 0x83c9a30c83bdc688, 0x8337680a83368711, 0x832764d08303cf53, 0x82f1de5d82e0f2cf, 0x82c0a107825ac717, 0x82476e70823639c7, 0x8219bf8281d12784, 0x81d085c081adecc8, 0x8198b70281910b13, 0x80e6792b80a9c3d1, 0x80552e8080546b48, 0x80163c1f80070359, 0x8003bbbc7f5d143c, 0x7ef29e017edfe404, 0x7e77405b7e5d19d9, 0x7e4199d87e3e76f6, 0x7df10f077d94447e, 0x7d73d5ef7d6ebc1c, 0x7d087e9e7ccaf88f, 0x7cc703857cc3a49a, 0x7c743c8c7c52bd79, 0x7b49feb77ae80053, 0x7ac9fed67a956ac6, 0x7a8d638b7a7bbbc6, 0x7a1dec937a1d9fef, 0x7a1871a37a14fba7, 0x7a05a08e79b8389f], fw [0x91477633913173c4, 0x912c26ac9110cdbd, 0x90e432a2902ca349, 0x8fde19128fd2f4d0, 0x8fad15398f388760, 0x8f3006aa8f1e77e1, 0x8f16325a8edb4e85, 0x8e8ed61c8e537ac5, 0x8e501b338e433b2a, 0x8e35cdd58e148245, 0x8e14823b8df51af1, 0x8df3ed5f8de865e6, 0x8dd9b5668dcb5760, 0x8dbe36388d91bb34, 0x8d37b9688d2b9f2c, 0x8d287c4a8d05f730, 0x8cdb145b8c6c2b69, 0x8c4353e88c1f31d2, 0x8c0f24da8bef61d4, 0x8b83ab898b43ce76, 0x8b1434258a4a469b, 0x8a4723b98a1161a0, 0x89f9bbca89d3975f, 0x89ce1c3f897e9df3, 0x88ea0e8f88e869eb, 0x88cc38d288bbb06c, 0x8898f807886b9013, 0x8866f5f08816ffcc, 0x87b748aa86c19d05, 0x86ae08cb86ace09b, 0x86838fec86743516, 0x8671893f8633e322], fw [0x9cba1c8a9cadddbb, 0x9c2e32b59bc8f199, 0x9bc0cf129bc0afc4, 0x9ba9b8189ba6514c, 0x9b1edf1d9aad9fdc, 0x9a904bec9a63a6c4, 0x9a015d0099b4c945, 0x99b324a1993ccaa4, 0x98ef62b598d33d0f, 0x98b8219398a9718c, 0x989bddfd9809dd04, 0x9806777e97e4aa44, 0x97b90f8f97a77239, 0x977e218a976e91bf, 0x973e82c09738e5c7, 0x971d5dd9971ae96b, 0x96cd817c96786996, 0x96296f5f95ea612c, 0x95e5924495d6c902, 0x95aba25995982a55, 0x95907a5e955e3a6a, 0x95475a629543126f, 0x95299a41951d0060, 0x94f9f27394e39657, 0x949ec6a794812593, 0x93c8d24593213136, 0x92e5971e92e48211, 0x92ca49c892b2c992, 0x927d0248927ce1d9, 0x9278a77e92066074, 0x91b8f885919aaa29, 0x9169da50914d423a], fw [0xaa38c25da9acbf12, 0xa9815cd0a94d200d, 0xa931c2e4a91c9d42, 0xa9160949a8df3be2, 0xa8de32e2a8dc1f2e, 0xa8ced552a853ea77, 0xa80e2336a80d9245, 0xa8093d76a7da8c70, 0xa73e6fb3a6f1e389, 0xa6d1701fa6b4944b, 0xa666d6e4a62e37ca, 0xa62a6c7ea5f56ba8, 0xa5d65085a5691a2e, 0xa5454cc6a4f18055, 0xa47fe556a46b7b90, 0xa44882f1a3af3cc7, 0xa394ba91a38c05be, 0xa300e373a2d11b2a, 0xa2bb1836a283b33b, 0xa1a3f59ca16ef75e, 0xa122439da0f9ad15, 0xa0ac4dd5a059ec97, 0xa033e94ca02a9848, 0x9f7caeb69f3dccc8, 0x9eee7efd9ee78c02, 0x9ea599429e324b06, 0x9e0088ce9e0037ae, 0x9d9d74089d78b00d, 0x9d77f3659d6f4d6b, 0x9d58a6bb9d03f984, 0x9cfb45aa9cde1e7c, 0x9cd9df909ccdbb40], fw [0xb6298ae9b61c76b5, 0xb5b56bd5b5b549aa, 0xb53dfaeab5293df0, 0xb51d5eebb4f5fa79, 0xb4e4cbf1b4d2449f, 0xb4a1a243b486975c, 0xb46b33c6b3fa957c, 0xb3db85a9b3c70e60, 0xb3bd8e5fb3b2668e, 0xb3b14d1eb39658d5, 0xb38f79e6b368c846, 0xb33d61a5b2d472b1, 0xb2c55b2fb29c0a80, 0xb28101c3b26eb052, 0xb26d538db256a588, 0xb246abb3b22a32d2, 0xb1aac064b16d684b, 0xb13038d1b0fa2d18, 0xb0eeab17b0d71086, 0xb0c9f491b080e02b, 0xafe3b269afe16f1d, 0xaf74ddc0af737d6c, 0xaf1deea0ae7891b7, 0xae157247add19156, 0xad975545ad0259d8, 0xacef6f2eaca4607e, 0xac62b561ac3c960f, 0xac2eb6b3abf85df4, 0xabd45cd3ab558c1f, 0xab4b704aab42a03d, 0xaaf9e3ccaaf3b070, 0xaaf038c5aa5abb2a], fw [0xc04bac27c032e020, 0xc021b06fbffc3fa1, 0xbfcea782bfbef461, 0xbf45b229bf159435, 0xbef762e5bece07f2, 0xbea4b743be8c4aff, 0xbe363aa0bdb2724d, 0xbda6006bbda45bc7, 0xbda084fabd6766f1, 0xbd58987cbd56f3d8, 0xbd413628bd3a684d, 0xbc74651abc5ee67c, 0xbc2a3a0cbc1a12df, 0xbb6fe2cebb48813e, 0xbb3e11f4bb2d758b, 0xbb2575e0bb18bc07, 0xbaf3c919baf0799c, 0xbaa311adba5bb5be, 0xba5283e1ba474994, 0xba314962ba0c67f3, 0xb98a573eb95033fc, 0xb91e71c4b91d2cba, 0xb904063ab8d8ddec, 0xb8c814d4b897fb1d, 0xb896c466b87ef4d8, 0xb86e17a8b8376376, 0xb8140a5bb7fc748d, 0xb7f803cfb7c62482, 0xb78f01cbb753fe8a, 0xb7512879b6ab544d, 0xb6a5810fb698cbeb, 0xb67d978eb669dea4], fw [0xca17be58c9ddce6d, 0xc9d5f881c9c2a672, 0xc9798676c95d0da1, 0xc945bb12c90bffca, 0xc8f8c4b0c8f66d47, 0xc8c15ccec8aef2e8, 0xc890fbcec87d36e3, 0xc83a3950c8087718, 0xc7a073edc75aa8a8, 0xc7530bfec7512e01, 0xc73abd82c714e1f9, 0xc6fc75dcc6ecb666, 0xc684c287c674ea61, 0xc6646281c65cfe8f, 0xc6388c88c6278272, 0xc6233c54c6218e62, 0xc61514b6c608b5a0, 0xc605765ec5e375fc, 0xc5ccd63dc56c5cf9, 0xc558e0bfc52b3819, 0xc5271e87c4e39979, 0xc4ce561dc43c87bd, 0xc3fd24d8c38d01ce, 0xc34bbc79c2b7c8ec, 0xc2b2bd12c267f9e9, 0xc24a3978c20a695e, 0xc1af6083c1860fd4, 0xc17f3c1ec12a7263, 0xc12a560fc107f2f5, 0xc0d9e792c0cd0327, 0xc0cb16b6c0ab53b0, 0xc07daec7c05debc1], fw [0xd895e5c7d8958a92, 0xd84822a3d703473e, 0xd65fe778d6127f89, 0xd5f05603d5ae73e2, 0xd5a9f2d9d588bce7, 0xd54ebe66d530ef03, 0xd5054b8bd3d0bb6b, 0xd342b8d1d31f7b42, 0xd314f42ed312a7d8, 0xd2e72a2cd2d21353, 0xd2d0819ed2438b45, 0xd1bfe41cd182655f, 0xd12d71bed0c49e7e, 0xd0aaf8e5d04a97fc, 0xd005d19bcfc21d9b, 0xcfa48052cf621ba6, 0xcf56fbb7cf4d16f2, 0xcf19d97dcee0249e, 0xceb9ab5fce9035cc, 0xce7ee631ce7c172b, 0xce39e64bcdc43490, 0xcd9c03f8cd6ef6b8, 0xcd2dcc73cd0a67ea, 0xccf4f4c2cce4cd95, 0xcc72a489cc38a392, 0xcc11b985cbfa749c, 0xcbc1d18dcbba9844, 0xcbb1617ccbad0cad, 0xcb827581cb4d157f, 0xcae46786ca9d0c6c, 0xca95cb01ca8d8f6d, 0xca328692ca1938bf], fw [0xe44af998e402b12c, 0xe3fbe54ce3e2ee26, 0xe3d3a213e3c54ade, 0xe366bf72e3189139, 0xe2f302fce273b798, 0xe24c214de2266f77, 0xe206e5b8e2022c5c, 0xe1fe8c73e18f5934, 0xe176d3b2e156757e, 0xe122ce65e0eabf33, 0xe0de597ee0dd9ae1, 0xe0dbf63ddfbe6519, 0xdf69fb9fdf59fc3d, 0xdf16ad06df0bf12c, 0xdf04a101dee5da00, 0xdec94517de8e85a6, 0xde7e9981de737c12, 0xddd77123dd91b1f5, 0xdd85e2dfdd709f29, 0xdcca1512dcb1e744, 0xdca17965dc8db739, 0xdc8c080cdc7d0d95, 0xdc7cad23dc5da1a0, 0xdbad2d15db91e348, 0xdb6f22d4dae14b6f, 0xdab1be53da8c5954, 0xda2cc64ada0607a9, 0xd9cd37d6d9a1791a, 0xd98c227ad983bfa9, 0xd979ad9ed9729195, 0xd93c248ad9174498, 0xd9033e13d8991e7e], fw [0xf0d604bbf0a01c2f, 0xf098c3f9f0889ccc, 0xf0407ad2f02f93e3, 0xf011bfe4eff7a6ee, 0xefe23426efd4c487, 0xef5b4936ef320f12, 0xee76e2c0edf87c5c, 0xed7c8e51ed5f2241, 0xed5871efed0043c4, 0xecf36bf6ecdafd12, 0xecb2dbd5ec6fe833, 0xec56beefec4b5ab4, 0xebab17b2eba78acb, 0xeb2ff027eb2af16c, 0xead80e63ead0c25f, 0xeac7a749eabfbfe7, 0xeabf061bea9c0ab8, 0xea7fa088ea78afdd, 0xea71b8cbea458357, 0xea04555ee9f9ecc6, 0xe9ac84d7e98e8fa2, 0xe9617f8de95d941f, 0xe9102c30e89ac847, 0xe88cdfaee8418b28, 0xe833c05be7568c88, 0xe73cf39fe72d024b, 0xe70a20e8e6ef8bb0, 0xe6e9f832e6ad63be, 0xe66c00c5e66afe75, 0xe665a536e627c9be, 0xe5cca9d1e535a74e, 0xe4e08f68e4976f6c], fw [0xfbae776dfb436a93, 0xfb356008fb2a9d4e, 0xfae3b472fadcab4f, 0xfaa71675fa3aae46, 0xfa3592edfa32700b, 0xf9e5081cf9dc779d, 0xf9aacc1cf99781ee, 0xf89499a7f8540777, 0xf826e9ddf7f4ee6c, 0xf7d52fd6f7c31996, 0xf776e502f75cdc51, 0xf74fe1d4f70fbf0a, 0xf7062b54f6b8c365, 0xf694d14af64091dc, 0xf62138f8f5db3342, 0xf5af88b1f5920064, 0xf55503c9f4fd42ca, 0xf4f30e42f4dd7fc4, 0xf4958c71f48a6385, 0xf46b0da0f4573eff, 0xf41faca2f3ca94bc, 0xf3b354c1f38174c0, 0xf36fd6adf365ecd2, 0xf35f394bf34f9d38, 0xf287ed5af2877b6d, 0xf277af23f273ab38, 0xf22ce4a4f2258d6f, 0xf2213034f2050bd4, 0xf1d687dbf1b97607, 0xf195aed1f16daecc, 0xf13e658ef13e5411, 0xf0e93c2bf0e62be8], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffe4980, 0xffe9ab75ffc7f4dc, 0xff46a417fefc7eff, 0xfef5d01afee594e6, 0xfec3b7ebfeb15976, 0xfe5f6ff4fe542f53, 0xfe52d3fcfe3b6785, 0xfe29dcf7fd6ae4c4, 0xfd1d7cd5fd157008, 0xfd07121cfbf7e0da, 0xfbf3041cfbdf9a10, 0xfbd2a001fbc55592]]
def HTl8 : List ℕ := [fw [0xdec94517dc7cad23, 0xd6127f89cbad0cad, 0xc7530bfec6278272, 0xc07daec7c05debc1, 0xbd58987cbd56f3d8, 0xb61c76b5a283b33b, 0x9cadddbb98ef62b5, 0x97b90f8f96cd817c, 0x95982a55955e3a6a, 0x9543126f94f9f273, 0x927ce1d991b8f885, 0x914d423a8de865e6, 0x8674351680070359, 0x745fa7df6bab0445, 0x6b564c206abe38c5, 0x6a6eeafa69b2b703, 0x6980f4cb6327de36, 0x62fe8d875c9139ba, 0x5a5bba825a0f4219, 0x593ea2355554035c, 0x515c301c50966c53, 0x4f4a0f094ddb3314, 0x3f78b5613a309f46, 0x3724200c36d6b81d, 0x32a9f177310d216c, 0x2ea41cdf2ea0f9fd, 0x2e53920e267395c6, 0x24af04c421cdac33, 0x1ee739cf15c4ff70, 0x1332e8e610fc412b, 0xe74919b05332870, 0x2a8703d02682e30], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfd1d7cd5f6b8c365, 0xf365ecd2f098c3f9, 0xf0889ccce9ac84d7, 0xe9102c30e6ef8bb0]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 2
  | 5 => 11
  | 6 => 36
  | 7 => 22
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0x489839fc
  | 4 => 0xb3b1d2d90023b136
  | 5 => fw [0xedb9a73a, 0xd3971821b8a2f62e, 0x9d6ed8ff83b1fc9e, 0x72cb8e965ae20ccd, 0x424473652c19d20c, 0x14c02dd60021551e]
  | 6 => fw [0xff073adff8e20196, 0xf2204430e9617f8d, 0xe2f302fcdb395634, 0xd2c3ba70cc749b15, 0xc4ce561dbc797b86, 0xb4d73f94ad229d4f, 0xa4c711cd9ba6514c, 0x951280858df8b9e9, 0x85dfac507f4acaf7, 0x77fbbcac71ec5480, 0x6b678aa0648c711d, 0x5d7a99a25785c3d1, 0x4d22812646947889, 0x3f85e69e38dad8e7, 0x30c14d9b28fafaa7, 0x2236bdbb1ae1debb, 0x144ddf690d001409, 0x6b7e52400305b7f]
  | 7 => fw [0xfbc55592f0e62be8, 0xe4976f6cd8991e7e, 0xca1938bfc05debc1, 0xb669dea4aa5abb2a, 0x9ccdbb40914d423a, 0x8633e32279b8389f, 0x6ca26ae762fdb7c6, 0x57560be44b383c64, 0x3fd1aa8532a9f177, 0x262d72a2191da31e, 0xdc80ab50001af8d]
  | 8 => 0xe6ef8bb002682e30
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
def PTl3 : List ℕ := [fw [0xf2030054204001, 0x212002b213000f2, 0x400313400006220]]
def PTl4 : List ℕ := [fw [0x20d241003422100, 0x1f232000123000bc, 0x31300f5231012e21, 0x3001a22100a22210, 0x1152300057350005, 0xd2240024210001d2, 0x1401caa02011d212, 0x4c232003f32301, 0x352120054220012b, 0x613006c205014321, 0x4013730300042140, 0xe92120049231005, 0xf23100b422102133, 0x3026022100d6205, 0x122204007520500, 0x93221017a72100c3, 0x22301d1221016720, 0x3014e21400862200, 0x27e2500198234014, 0x1740000c22100682, 0x1400c220300da350, 0x12b710004222100, 0x4320201722030083, 0x2020284212005b21, 0x2001e25000fa2240, 0x9734000f6303004, 0xd241019230101ea2, 0x25020424000ae212], fw [0x7520200, 0x4a352013e332012b, 0xa32011f22101b822, 0x501e9230010f2120, 0x7d221002f34000b, 0xb212001621300482, 0x130077215023b250, 0x51220000534000, 0x5d2250182225007a, 0x24000c6205013c33, 0x2026b20400182310, 0x12ba41004a230012, 0xbb42010821400c12, 0x4005d223003c201, 0x12ba02006421400, 0x5e313005325000c7, 0x2210004215004721, 0x4003e22100a12210, 0x2212040020250015, 0x2223013923000252, 0x1300752520004213]]
def PTl5 : List ℕ := [fw [0x13e216080f21005, 0xc13530180332002e, 0x2040004212086a21, 0x602c030300bc2500, 0x4430105e521502e, 0x2250018130403a32, 0x3071a320012f226, 0x369213016d36000, 0x71a130022301005a, 0xa1004a3a1300ea22, 0x60314313001f2250, 0x2243210095a40002, 0xb340002834000e72, 0x14020425105a4340, 0x57134306a630407, 0xe3a50004b000029d, 0x3210756205002c20, 0x2013035201003310, 0xcb65001c822500a, 0xb226006630501482, 0x5031121400f8203, 0xce216036f34005, 0xc4304013924003a3, 0x205030921403fc22, 0x5044422100716120, 0x14d2120074a4004a, 0x3a15010b20208183, 0x1004733040070305], fw [0x271250037933000, 0x972150273361003f, 0x2100316330048932, 0x400cba5000c32120, 0x47d21300cbb42005, 0x4232013130500dc2, 0x3002842140422a40, 0x41a213005130202, 0x4122104723120460, 0x21407cf206009822, 0x102f226006952600, 0x75834005c0315004, 0xba50021c361003f2, 0x1605bd21501c7303, 0x26206001e20304, 0x1a324019c2060246, 0xa13007d226007721, 0x6062330402e3a520, 0x192203011b21203b, 0x9330062934001b63, 0x3003e832405d0340, 0x4eba2102e3b0203, 0xdda0205302400764, 0x20605a030401b122, 0x4004322002d2a500, 0x3130301bd352062, 0x6225003d31201482, 0x6007c3010424221], fw [0x1d22008b435000, 0x74a5001b92310074, 0xa53019622101fa30, 0x105f922102d63020, 0x26231008e35003b, 0xc205053630306903, 0x20478203004ba53, 0x1b122504ac25001, 0x8922602613040571, 0x221028421302a420, 0x4041a21604852040, 0xf5213014822105c, 0x5303018d305020c3, 0x2008ae20405d0302, 0x2df36105b623205, 0xaa216042274205bd, 0x2160280250019533, 0x48a3400246a500, 0x40d22002c430300e, 0x7215029620401922, 0x407382600626220, 0x14f215013a32008, 0x3d302012f22103fd, 0x304043524005be26, 0x39f23202522050, 0x2b9320071d304058, 0xc215056932108653, 0x4000a304009f215], fw [0x296221050634101, 0xc531303e03200337, 0x250000932303b221, 0x508ac30403762200, 0x2e3a1202a2224021, 0xa20503a3204008f3, 0x402e82500799214, 0x36c22404b531302, 0x5220606a122500a6, 0x221026c214060c20, 0x4013922102783510, 0xea22503fc22607d, 0xb303020f22100423, 0x1000721302db250, 0x64330301f922101, 0xaf206018b304044d, 0x25000cba5203a623, 0x10074b10002e2060, 0x1f732101b5314019, 0x220504d4250001f2, 0x2600ef313002e301, 0x75c34001cf33103, 0x57320001a3400284, 0x2200117320082530, 0x4026e22307c62600, 0x4de30401f0205073, 0x6210067f230044a3, 0x32030b32105f8203], fw [0xe7216010a22300, 0x163420107213000a, 0x31001f0206005434, 0x204903400123a020, 0x123b1203dda42071, 0xc23200bc3010123b, 0x4200ad216088a250, 0x88825003dd61302, 0x46a1006a021403dd, 0x2400146240007f23, 0x2006b33500ad3240, 0x2f83200092350002, 0x1260000b34205a43, 0x12016922600c4232, 0x374250067d21405, 0xb720407c6221014f, 0x213003e314008b23, 0x2066322406293210, 0x464352006e30402b, 0x923204a435002792, 0x1500c3203019d313, 0x85a32000cba0200, 0x65232046721001ff, 0x32103be216003a32, 0x10712a4005b0a010, 0x921600e535000f, 0x82060841330041b3, 0x1200c32130148204], fw [0x2d2a5303d921300, 0xb030103f233100c6, 0x353007121300bb34, 0x10734200ba3430, 0x7b7221013e32304d, 0x130402f222004603, 0x1208542600136324, 0x4f0341004c21405, 0x5e33001372320535, 0x212012e334042a21, 0x3004c33003093120, 0x7392240123723013, 0xc20600ce21504253, 0x5001d4241010f335, 0x827260007161304, 0x28212006936001d9, 0x212039d206010031, 0x502a534001f52260, 0x16a21402a1340013, 0xc31303bc20303392, 0x15056735005bd210, 0x5535305b0a0202, 0xb4231043330403e7, 0x3510422a0101dc20, 0x3010223200a62230, 0x10233001b1230008, 0x534207b822101c82, 0x2606dc213051e330], fw [0x5b232001d21008, 0x531205b0a510064, 0x2250644350022131, 0x4033922302c23010, 0x14d215024f303012, 0xa304007c260001d2, 0x3201fd3040453215, 0x17f303039534201, 0xac3320441205051c, 0x320024322000fd21, 0x40702205052f2300, 0x275a02022f214066, 0xd3300712a0200ef2, 0x2401b930401b6305, 0x10341036523100, 0xd122101553420260, 0x252009b220046f20, 0x5022c350003d3020, 0x6c3300660330051, 0xc304072f25004102, 0x3206812230166320, 0x5b0a0400a121302, 0x43323009a215051b, 0x30501bb232023d21, 0x204a3a50026c2160, 0xdb330008e214057, 0xa33203e223202792, 0x230739321019e334], fw [0xee213042820601, 0x49232007f32400e1, 0x2320078324030130, 0x4001d21305b72120, 0x5e3340275a03005, 0x2213001032105482, 0x60541203053b203, 0xce21403eb30301, 0x27205002b2140200, 0x21403e9223028934, 0x2014f210088b2500, 0x2d43050017232001, 0xe314010b20301f83, 0x300243010458340, 0x3ce231005323208, 0x8c340010a3410032, 0x3300387340073a33, 0xbe34006282060, 0x4993200270334026, 0x530205b0a2304f03, 0x1300e1210001d312, 0x94205042b21307, 0xac31301cf3430279, 0x21600cb250018022, 0x4017e21400ce2130, 0x24830501a0323017, 0x823402b621306373, 0x40023a3020238314], fw [0x17e215081e30405, 0x18330017d23204e5, 0x304001b215036b34, 0x1012b31201283210, 0x67a232038321204d, 0x93320678b4205053, 0x24044f30406a4305, 0x97210006a20308, 0xc210030430403e0, 0x3040144214045222, 0x3007172008ac3050, 0x43c30503d0304013, 0x732403c330300022, 0x104ebb0301dc202, 0x119215040736000, 0xb431200f2232032e, 0x213000921500ba22, 0x1085635003703140, 0x153250057e312035, 0xe3050435250009b2, 0x2100bd223046f203, 0xb621303fd35002, 0xd2a0205db22104e5, 0x321030731306e020, 0x6033d30302722120, 0xf221201af331000, 0x830200d321300133, 0x1008e3040086213], fw [0x1d920201e630302, 0x5b21404312340409, 0x21002e2221024722, 0x503a232100fe2500, 0x4343400064226006, 0x924300f8205044b3, 0x43022c2340275a05, 0x3b430307e3a5304, 0x38353011e3100817, 0x304013c205065035, 0x3b630403d32210, 0x1f0204046e34001f, 0xe225052323103c93, 0x4064fa100414210, 0x3f2353001932001, 0xd9242032830402ed, 0x3030420321012d31, 0x4039821401482030, 0x2d26400026221041, 0xa21505b522601b42, 0x16017533400fc312, 0x43214036721300, 0x9722003dda51043e, 0x22103ddb5203dd64, 0x4a250066d3400, 0xc3206002a232018, 0xb350056033000413, 0x5003d534103be214], fw [0x18a3, 0x4010530205f7304, 0x6dca1300ee34003, 0x4521300d43600092, 0x30308b1250011022, 0x1009a32103c93200, 0x4932320333250001, 0x8340019023003dda, 0x40037422104ebb51, 0x545304018b36005, 0x3830502933210685, 0x34003f8620065034, 0x45222401793210, 0x5223130130230071, 0x250056922304b23, 0x30026f3120614230]]
def PTl6 : List ℕ := [fw [0x48f325027c35202, 0xc1a6004bf20704b3, 0x7300004360024f70, 0x301c0304014b3500, 0x25010402c420201b, 0xe212007870400652, 0x500232050013203, 0x33a2120338b1203, 0x6030301183430012, 0xa1201c5212015330, 0x30010a5004bf2040, 0x1ab33102a7330011, 0x670201a033003657, 0x3100bd303025f303, 0x24c232038771501, 0xc7324043c20603c9, 0xa0302b52420037a0, 0x3023ba5101472140, 0x10a520010000000, 0xda63035e331000d0, 0x12b3030470370, 0x3ab20502d233202, 0x7620503bf304046c, 0x3700070a6100dca0, 0x2001a31401b42210, 0xcf3300321212000, 0x3a53047621202963, 0x4304183600003000], fw [0x1e21602ee30400, 0xef21302a57030038, 0xa5104f72050149a4, 0x2031c21500390000, 0x2d53430010702036, 0x53310027302045bb, 0x300250a400057203, 0x3222040365b4102, 0xaab0302e920403db, 0x30601fc7120144a6, 0x3036135003ad3050, 0x2c1a5000f021403b, 0xa232044530403877, 0x34013c220018e230, 0x3e313003762503, 0x92b530067a030446, 0x303001c3400288a4, 0x1051a2050094a500, 0x111206010b206012, 0xd21700e121400dea, 0x2300242140084205, 0x34b224002a00004, 0x9823000dca230505, 0x3030338b4001e634, 0x301c23050387b630, 0x9d302051a204045, 0xbb20032b35105112, 0x30172a0301d8212], fw [0xa53030453a5000, 0x3233102d4b300170, 0xa5100b6205003132, 0x229343016f2300, 0x3221003b631304b, 0x1a50000a22000f62, 0x402be20700dc713, 0x27b30400f133000, 0xdca0501d82040546, 0x23203ab206041570, 0x302a5b4000767210, 0x29d226030732101e, 0xc3210107a52051a2, 0x60106a210108320, 0x193a0400ff21203, 0x8f204023f70303ff, 0x7030250e54014022, 0x1009a20401863310, 0xe6330045b32000b, 0xc32102e133101092, 0x304ce2030151352, 0x94a6000bc20300, 0xcf350025010000f0, 0x2170219221042f30, 0x302fc30400262150, 0x3fa2301ff215011, 0xc304024fa5004473, 0x40003f0000368341], fw [0x476204022e32104, 0xb1a60021b3210177, 0x2120121205046925, 0x398b210138a230, 0x2cb303002aa04024, 0x7a01029f30301732, 0x6001b222103cb703, 0xfc22300b2a4204, 0x4f36003d3e430297, 0x2250017232025050, 0x50012a6101862230, 0x308304029b20403d, 0x34030078a5304c12, 0x303d13350078000, 0x46210004430103, 0x98b310012b420180, 0xa23009a203008331, 0x2047833000b92050, 0x10b30024233104b, 0x1a610413212038f2, 0x6007120404e3304, 0x2de2140039a1600, 0x3f703049820402a5, 0x303026320401ff20, 0x50107b0200553130, 0x10f20403c535001b, 0x321400b2b60025ab, 0x20051321014b340], fw [0x351204003a22100, 0x38b4001f371200a7, 0xa64052aa030250f3, 0x20008320001e2170, 0x2e0221021a204007, 0xa30101ab34302463, 0x120513a50024b330, 0x1a933002e920601, 0x36750010833002a2, 0xa5000dcb51019120, 0x603d3e4201093210, 0x45cb430148206023, 0xbb510039216026f2, 0x2003503260094a21, 0x1af34000bb20300, 0x3433101c72060149, 0xa5201112050095a2, 0x400c770301a4a530, 0x12b52006921001c, 0x2304034f2250010b, 0x400299b400033207, 0x65206028533000, 0x3fb40000e20500fc, 0x321047e20600e030, 0x303bca50047d2060, 0x273205033132303c, 0x9a0203d3404024b2, 0x4000be2040108372], fw [0x483b43017262100, 0xc222104cc3300419, 0x2200076a60005b23, 0x10169b4202e22210, 0xc8a6200c7a53018, 0xa630186203000f3, 0x20002521002c8212, 0x3bb31202de21505, 0xea61014b3300543, 0xa400247a50002423, 0x20193a6101542040, 0x116a620069217004, 0x9204039420602802, 0x120361360014e640, 0x2b633000b2a4101, 0x6320702d7260001b, 0x212048a33002d622, 0x401372300170a610, 0x1c8312012d215010, 0xd2060062304008d2, 0x10030b3600193a05, 0x32934200f134000, 0x84207004f204000b, 0x2300003a61049f21, 0x50250f5300b02040, 0x76b020417220003, 0x8a50026a20404442, 0x601af3300333b30], fw [0x17b362020030202, 0x4030303d8220034f, 0x226025d3320039a6, 0x203932210138b030, 0x37a63050574000f, 0xf20701f734301f3a, 0x3042e34201e3312, 0x18871200e5a5203, 0x61330015331200d6, 0x31001a4a63032220, 0x5031c20402505010, 0x42434103d7204023, 0xba4100b9206030a3, 0x3045c7300116613, 0x1820200dca2401, 0x5b321012a71201d7, 0x303043a73001e734, 0x300dc000002aa620, 0x1212070193a52007, 0x332000b2a620070b, 0x210250103045cb13, 0x1cd23204d830301, 0xe7230028a221001c, 0xa6000fc20302d623, 0x1c5243033d3040, 0xe63500061212005, 0xea61016820401503, 0x6100c7a600492360], fw [0x42333003d3e5400, 0x67a6203d822502e7, 0x3140483731015420, 0x70012a140250e430, 0x5310035f232045, 0xb720006a2320010a, 0x5300023100066304, 0xda64035720602, 0xa737003613400105, 0x34003aa304014120, 0x5043022005512060, 0x483b53046e21403b, 0xd22005333600107a, 0x53039a7210106a23, 0x10700000f620304, 0x323040443b6204d0, 0x730015a205043eb6, 0x102d0323008c2150, 0x9a22102bc20400e, 0x222102cb31300ae3, 0x4001bf23002a4b03, 0x20620400ac34000, 0xf9a5100ad33002c8, 0x204012c204014620, 0x402c521500e5a600, 0x3e3300251710036, 0xa33000a220300a12, 0x302504050006212], fw [0x398a41047836003, 0x19b610003b610081, 0x3130483a03005b32, 0x1033620500723040, 0x39c35204af304001, 0x422102aab010138a, 0x2401862050012720, 0x50ea60009222102, 0xcdb20005ea620084, 0x2020169615053633, 0x394204005ca600, 0x4f1304002aa53025, 0xe51005333003387, 0x1204f8360010b205, 0x12d214045f20302, 0xeb20502dd30502ce, 0x33000c7b12001721, 0x6052c304050f2500, 0x77a61021a205002, 0xf221018b20402b82, 0x20032220701b7330, 0x168207012f30400, 0xb5304012aa630129, 0xa21003434000b2a5, 0xda2000182030, 0x288a600357205044, 0x22103dc325001ca, 0x14021c3300543a50], fw [0x127204005430400, 0x67b12015da130129, 0xb0300602020335a0, 0x301d932102562030, 0x377130338312042, 0x532402f2b0204e4a, 0x500006304003a206, 0x5fa60032d23001, 0xc120402783320525, 0x204041f225047520, 0x5042120304cfb130, 0x3c234000a4a6204a, 0x630403bca400216a, 0x630487a60014ea51, 0x3d3405017010102, 0x7620400e23020288, 0xa50006b212007430, 0x40380320003fa210, 0x31720303b1342032, 0x1332011f30100fa3, 0x2101bb3300038a53, 0x37a0102b033201, 0x873500197204017e, 0x703042b304021ea5, 0x95a6300ef2270, 0x48333100ec207048, 0x3b41031c324002a7, 0x31004920703d3102], fw [0x42820304ee34001, 0x17a6104eb3400022, 0x32100a22200490a0, 0x3002a7210078a540, 0x77a23030e20601c, 0xf2050076a530180a, 0x6403d82260026214, 0x1e210017ea6305, 0x51203020a2210070, 0xa51006b202008b35, 0x39621404442050, 0x28626003dea5002d, 0x4712035121204b83, 0x4203dda50035b340, 0x40670303dda4103, 0xd3e120172a14002a, 0xa02023ba3100a332, 0x23b10101806250, 0x250f400026217016, 0xda510250e5200d13, 0x201f22300146205, 0xc4202005fa2300, 0x5ea130439321021e, 0x703005ca13002421, 0x70447350001d3400, 0x2f020501f0362041, 0xa313043622104cf7, 0x3400f0216012a703], fw [0xc4221019720504, 0x4ba4104552300192, 0x20402e4204024b36, 0x200dca03047f2030, 0x3d3100015a207009, 0xa20700a4a1304ce3, 0x31021d204014c204, 0x18620402d122001, 0x88a030240362001d, 0x33004a720401a4a5, 0x1002f3030505b030, 0x2ea206000830601a, 0x4a6403fd2150250f, 0x200172100095a25, 0x2dd304015223000, 0x94a5400bd30402d4, 0x73000bb22101da33, 0x3b0101be2040, 0xdea6301e020700d, 0xca63002d204012a3, 0x304963030193a53, 0x370204019300002, 0x3ba6100ab24300f9, 0xa6000e022100aa22, 0x1001633000ad3050, 0x12122103d3105020, 0x6205023661301d3b, 0x2015c205010f206], fw [0x39b02004920501, 0x29a63026a2030168, 0x22101d42210335a0, 0x4000da6002793400, 0x39b42039d21200e, 0xa2040247b030037b, 0x13005d3400003b41, 0xc7a520076a4003, 0xa033202c1a210068, 0x3210096304039f23, 0x2003fa6004863400, 0x4853130117a62048, 0x7a40017eb400138a, 0x210436226012d232, 0x21003f620203, 0x9273003753210020, 0x2210154221008f32, 0x38330400582040, 0xb2a52016da2104e, 0x4a4002bc20602501, 0x500b2a5302be206, 0x57321001524100, 0x21304040a20203d3, 0xe15027f2170170a6, 0x3d720300222230, 0x2ab320107a62003, 0x52040365b0100043, 0x210106a6101d2314], fw [0xcb330009731202, 0xba5302cdb3001f0, 0x33104ee360005521, 0x4019b30204e03040, 0x2ab42012421303d, 0x3f3004eb360053f3, 0x40021731201a9221, 0xf9a4003cd22403, 0x2b205001e2320187, 0x304019c20401fca1, 0x300cb340004d2020, 0xc8b3001cf206044, 0x27300472b5001132, 0x210236615000f323, 0x272320138a6302, 0x65320011120400de, 0xa21048ca6001c720, 0x40250f51030fa530, 0x3cf22001c320503d, 0xea4101c3206005fb, 0x3001f3615020bb40, 0x34d350000371300, 0xff20500003240264, 0x20502ac22103d350, 0x3b323201632050, 0x1a31200fc304038, 0xdb300191204019a3, 0x500dcb130342250], fw [0x1101003a33401, 0x912050335b51001a, 0x3420039723003773, 0x4032b204021d2050, 0x21ea600027303034, 0xe20205032040039a, 0x1401df203044b613, 0x22304005b33003, 0x572040472b400347, 0x34200e9220002024, 0x3002f331008a2040, 0x107a54001f221005, 0x53240250f430250e, 0x4200d22120051303, 0x6e212025040201, 0xc43210037b530375, 0x304000231201d936, 0x44ba500077b310, 0xc8702033724001d, 0x6360034a331003b3, 0x2102d72300216a61, 0x1c74004c334001, 0xeb225021600000f9, 0xa530106b01020ba5, 0x17214005fa500, 0x27b330000e207019, 0xc20503deb6101c32, 0x701ec3500149a62], fw [0x79210019420400, 0x30204008c2320250, 0xe02001a304022620, 0x5001234202a73500, 0x33205024fa53007, 0x2210001033002062, 0x6009730204db203, 0x1d120400a7b5303, 0x76220037b3300188, 0xa130067b420335a0, 0x50037a0403723210, 0xa4b32009621401b, 0xe205017c312028f2, 0x1700902120035214, 0x139212013f35002, 0xd43300062301012a, 0xa640107a12038f20, 0x701c120500492060, 0x415b40028a206002, 0x434201fc70302be2, 0x501d12050172a23, 0x36721201ab32101, 0xc03120095b5301bb, 0x302019c2060180a0, 0x3028921401c83030, 0x8420401b9304003, 0xd303016da6300552, 0x3202bb362021d206], fw [0x38f2050250f3004, 0x7e20502c7a50024c, 0x2160060212047d20, 0x5010b20700a63300, 0x3db3030089305020, 0x6203020ba60015a2, 0x401fcb520418304, 0x179303036a34000, 0x4335004c43040037, 0xa62037f221004632, 0x10038b6100e22500, 0x44331017b22102d, 0x4b400073324043e2, 0x3000c3204024d350, 0x19a31200c320302, 0xa3350003a2050344, 0xa50052aa06011230, 0x304ad2320144a250, 0x38d7020008321002, 0x335303ff70402813, 0x402803040490a04, 0x30e207022a30300, 0x677230077b41007e, 0x3210041203006533, 0x5006331300dca610, 0x37a3040444207024, 0x523001a222100652, 0x21049f2320138a25], fw [0xc77120333b4001, 0x31203007a3310299, 0xb3004e634003b230, 0x301cd31300402100, 0x32e20302e2220017, 0x2a1502a2a60014ea, 0x6002505000459304, 0x5fb61006820300, 0x1b3040141207009b, 0x30500e3240016da5, 0x4014462100b93240, 0xa7b130023221007, 0xd3040193b1200deb, 0x1300a4b42023ba60, 0x3df751009573402, 0x50e40013f34002a7, 0x3600472703015b30, 0x404f920300692160, 0x2c3010018212040, 0xf203020f21202102, 0x32015da14030b330, 0x238204021fb0200, 0x3b33104c7304010b, 0x2040034343000c33, 0x1008532303d72050, 0x251b0301c237000f, 0x42500095b1301c92, 0x4020bb210029210], fw [0x8a205009c32104, 0x4a20401233030278, 0x205021535001d122, 0x101cf23100f02320, 0xd521000c0304014, 0xea5001f3a6300592, 0x30095a21013b221, 0x4783500107b4203, 0xa722004d5b030413, 0x2030048312001820, 0x402062210116b020, 0x27ab30026134000a, 0x7a0300dc313027d3, 0x302892150190a53, 0x3c534002aaa6100, 0xca210014120400a4, 0x72004a834002a5a6, 0x3023020502642060, 0x16120200c521004a, 0x7205013521400302, 0x1500a934000c8a50, 0x5eb3201d533200, 0x3fb100037b5100b3, 0x30400a8320052aa0, 0x4021533002233210, 0xb9207027932103a, 0xd30600a773400862, 0x5009a20500a5335], fw [0x39a1203f520201, 0xab24000323210138, 0xb53039d204000532, 0x104a933002623020, 0x10f221047520400c, 0x8b400003a410505b, 0x40027b35003ee332, 0x44f304002820404, 0xd2350015c204014e, 0x24000af3410070b4, 0x100dc7340003a010, 0x2d4a520250e5000f, 0xf206003433001482, 0x70216a230431220, 0x1363500543a6002, 0x2d214008735202d1, 0x221020920302b435, 0x11021200521000, 0xa635000ff231003, 0x8b30015c20702c7a, 0x2301a922002d4614, 0x3b2100deb4300, 0x7530102c1a5100dc, 0xb5300ce303034630, 0x4004d20401d3b500, 0x15db400009303012, 0x5301051a20700c93, 0x21014b36001b9212], fw [0xd9214043aa5300, 0xef225019122102a2, 0xb51001b202042434, 0x251a6302642210, 0x6d2300070b61029, 0x216005820702aaa, 0x5100b63430108305, 0x107723009120401, 0x671301f3b2301d3, 0x702000d701028122, 0x1008a21401a83020, 0x28f23201f2221006, 0x7605019d22702003, 0x5201942300167330, 0x136b03026923000, 0x862120144a03000d, 0xa5000ae350002d22, 0x1029823000ac3500, 0x46131300fd303027, 0xf215047e20400842, 0x1500d131203f4330, 0x267305047d20400, 0x50312030c31303cb, 0xb4002a922003b432, 0x10106b410144b530, 0xa835201d3a34009, 0xb210003fa5002c82, 0x5005a2040120221], fw [0x2ec2050003a5000, 0x38a4100777100216, 0xa64049230402c6b5, 0x1014620704373400, 0x1d33020338b3000d, 0x2323031c20503792, 0x301f120400b0232, 0x329204044026000, 0xd121000262320105, 0x33001f8304023330, 0x30405340017ea500, 0x33d314030d35004f, 0x53120172b5300e63, 0x70007a330006f230, 0x362350020ba5103, 0x3561400a93600129, 0x7310061206037921, 0x204f230400f33400, 0x1263040125314030, 0xfb03008a203016db, 0x430452205015f205, 0x2a330404f720701, 0x69b020070a410289, 0x21603b5205023230, 0x302a5b52009f2030, 0x165303025aa62000, 0xa3100129b4302ea2, 0x401387150182330], fw [0xd704005030401, 0xf3630275221003b, 0x3300157304036e31, 0x4033c2150070b510, 0x10b35302e6232012, 0x1203005fa4101b42, 0x4031a22003df351, 0x19d230012d34201, 0x4d3120121204023f, 0xa61017d231002e20, 0x4023ba6304583300, 0x3f320403ad370039, 0x8a50011f33104343, 0x304522040344a60, 0x1e53300039a1302, 0x50e3000e63400144, 0x7340146221040f20, 0x50069214011d2160, 0x107615025d31404f, 0x5304009b3210236b, 0x300ed3420070101, 0xdf301014120601, 0x49b32016322101ff, 0x20400bc21500e334, 0x1015d70301387340, 0x319a60017120300f, 0xe213012522101f42, 0x70144b1300fd302], fw [0x15420502cc20301, 0x410100132210215, 0x340027aa53022620, 0x7014a32102c7a600, 0x14eb61012c203017, 0xa01053833001092, 0x14025720501c2360, 0x41f220053330401, 0x862210273204021d, 0x20700d731304cfa0, 0x10180734043c2040, 0x11630200dca06048, 0x126003b722001783, 0x4015521300fc215, 0x17ea60017273401, 0xb32320144a2103b5, 0x2070143321041a20, 0x5013220303313300, 0x180b530140321016, 0xd73102cc204000e2, 0x402213040216a03, 0x4bf205011a32104, 0xec20502aaa230033, 0x2040119331032920, 0x6000e206001a2100, 0x24fa5403b020302a, 0x4a23023e2030172b, 0x6302062070112363], fw [0xdca04028f21601, 0x7d206009931401c7, 0x207010f20501fb30, 0x5013523200232030, 0x24922400d0203024, 0xc217037f204034d3, 0x3000282150271341, 0x42e2150070a5003, 0xee350012030403d3, 0xe3001fa24003d3e4, 0x9933200eb3120, 0x1a930501a830303f, 0x32070513a6000222, 0x2401a630201d2232, 0x2be204039d20501, 0x68205043b3620435, 0x3300090204006921, 0x5001cb4000e43300, 0x1e33030262352001, 0xe32403fb20500182, 0x1302223400070b40, 0xa835004f830400, 0x862020003b510372, 0x36004e23020149a5, 0x103bf30503e72040, 0x84213008c216020, 0x7240017521201937, 0x230338b0202dd370], fw [0x1e230300fa30403, 0x9a3004272040091, 0x2020490a05005533, 0x404e425004c92210, 0x1d93400362304004, 0xd20302c1a6400ee3, 0x30018735101d6340, 0x4632002baa1200, 0x8722003fb2040544, 0x20400f4221007061, 0x3027820703843050, 0x1d0302018a205049, 0x7a5100ef22400253, 0x230487a50025e202, 0x1a9226009020201, 0x4a22400423210210, 0x214018f22101c721, 0x2033c2160483a040, 0x8221000cd303008, 0x4206020d21304cfb, 0x3013a3310365a51, 0x3731302a5a6202, 0x16b43003631302a0, 0x3400032224003633, 0x1ff214027ab400, 0x4333002eb20402a, 0x2a210453a60024c2, 0x1501123050170a31], fw [0x37714016320402, 0x5f30601812040025, 0x3210258232034223, 0x30e20403e72050, 0x542b0301e6302004, 0x5312011120701c72, 0x1403073300410204, 0x216b53047720300, 0xe5b4002083210200, 0x30300793130406a5, 0x3011d214019e2100, 0x70a600179215030, 0x9a50007231400ca3, 0x401762140398a60, 0x36f33004f720600, 0x78a20001c7030176, 0x2100062212014972, 0x101c720501832060, 0x68225050eb0300f, 0xb340009835001812, 0x6021832102d4a53, 0x462320018732104, 0x51205005e213030a, 0x30501fcb40027c30, 0x2006231403f23300, 0xff20401f722002c, 0xda52017d20503ff7, 0x1200572260297220], fw [0x1ca34000e123200, 0xc34100127420435, 0x3400442a510003a2, 0x10086204004e3030, 0x1de331005e72000a, 0x321602b433200323, 0x3000062020148205, 0x3ab204020234301, 0xf42050443b3000c7, 0xb400247b4301ff34, 0x2011232102732120, 0x9f204016820300d, 0x930402bc205042e2, 0x1402ca320010e332, 0xec20402c522700, 0x9623203d3a500365, 0xa23016c314010b22, 0x1007232100036130, 0x531b03010f20701a, 0x121304f13050236b, 0x4301a12100091205, 0x189303014820403, 0xfda0203d522002cc, 0x2060022203015f20, 0x404b7b0201653050, 0x2e621700c2225021, 0x6731039020200d93, 0x5018320400c1203], fw [0x11d21502a734002, 0x9023200e636002ae, 0x20402e020503d3e5, 0x398b3000ca3140, 0x2063530250f50044, 0x9360015a206025e3, 0x40105360007e331, 0xd70300c531400, 0xfc21301fb3530038, 0xa60001534301fc61, 0x30188732025a7230, 0x1132104bf206033, 0x8a63031e2240170b, 0x5100be23101f5352, 0x2ec207025173402, 0x3821401f1353027f, 0x2320199240007071, 0x3036030500e12100, 0x1982200210205033, 0x3a63040c34003ff3, 0x403a2216005fb40, 0x34733001ec35103, 0x36204038a2130394, 0x20701ba33000e5a5, 0x32c30400433400, 0xfb32004b5340048, 0xf20502477310037b, 0x20251b530037a21], fw [0x20d212004534201, 0x6532100423300026, 0x216011320301dd30, 0x500ef2150365a640, 0x833020188702015, 0xc22100c7312035e3, 0x300313330012d210, 0x1fc2130193a0201, 0x7422100f23300447, 0x330009733001ca33, 0x1632060039a520, 0x247a620037a23024, 0x7b61027c304028a2, 0x4052830404d5a60, 0xe5b30004833000, 0x70a21024321202ae, 0x20604e4a6004c730, 0x5013e20200902050, 0x3d3f40021934204e, 0x1a210349221001e2, 0x1402453310067751, 0x451206002421600, 0x74321039120400d7, 0x31201a8343022620, 0x403ee30400343210, 0x2621004ef362017, 0xa4101f4204020e3, 0x4201673120265305], fw [0x77a510076a4203, 0x68340042f305052a, 0xa610062202005030, 0x201f7321019c2070, 0xf9a500523304032, 0x5230012ab03017d2, 0x7047034002aa731, 0xad321046c34003, 0x4b22701092130067, 0xa5202a47340070b0, 0x1021a203049d2300, 0x365b03036e30402d, 0xd360005820603ad3, 0x40504330029f335, 0x28f21400de73004, 0x3830400a3312052a, 0xa0500ae32104e1a6, 0x2aab4305203040, 0x3961601bb312005, 0x721300ff21602a4b, 0x53006e243031c313, 0x490a61006c22100, 0x3a5103482120294, 0x30403c133000e570, 0x2052233001d82050, 0x21021500f6213005, 0xb32000fd313028e3, 0x300e32200176226], fw [0xaf340003322100, 0xca31202ea20702bc, 0x207031c214035f21, 0x503203060136b500, 0x29b214046e232004, 0x5320016c30103e13, 0x2003c9a050351205, 0xc530403ffb0402, 0x6c312006120703de, 0xa6003dda60024fb4, 0x7870303fe3030, 0x275351035f217010, 0x7b040505340029c2, 0x2102ea31404b8214, 0x78a50013121402, 0xc432102c332401b5, 0x203001721502f272, 0x4039125002a57120, 0x61204002aa52047, 0xf204012f31401842, 0x401ea22103ab207, 0x288b61041620301, 0x2c23102ae205029d, 0x21300bd321026622, 0x10008330048f2060, 0x3d3f2001c320401b, 0xa340019720302f62, 0x5034b225000c301], fw [0x61205016421200, 0x12a62004c32001a4, 0xb0302673040010a6, 0x51622004632030, 0x1bf2600160221049, 0x22100c8a60016db, 0x300c7b020024215, 0x2d62250250e4101, 0xcc20403e5a140436, 0x22002e6214019c22, 0x1023673202a5b030, 0x3e57040387a0304b, 0x4304020234204783, 0x7002ae2070276212, 0x3a204024fa6004, 0x1023102f2324035b, 0x350002731202ee33, 0x401a9225014ea400, 0x2e93340204224030, 0xe205015134302af2, 0x1403e570300a3330, 0x2e333502ac24300, 0xa4a5202e03350296, 0x30301c12060067a0, 0x2013330201d3b400, 0x30204e1a50037, 0x720703d3e2002b63, 0x4003b4340001a302], fw [0x1c021004cfa5000, 0x4533002a8232015f, 0x207002130600dea5, 0x3008421200553620, 0x20d2040116730025, 0xe320051360008c2, 0x140037a6101f4206, 0x492210170b6100, 0x1e21501242040017, 0x217048f3240505b5, 0x23fb4001912070, 0xb92040078a60037, 0x5360047e2070149b, 0x2018a2040109304, 0x47d20700b422103, 0x57207044a2070365, 0xb4303ffa54001cb5, 0x303210406b400, 0x10f203036232101e, 0xd30402ea20503942, 0x500c03130336221, 0x1f7230005eb4200, 0x77a210076a5202d4, 0xb62005cb40013670, 0x302e222500582050, 0x1c1207032a33000c, 0xa3020039a15004f2, 0x303d120503bca60], fw [0x15f206006531301, 0xd230404e465001b6, 0x303007d362023332, 0x1032433201e03010, 0x392b43044a205009, 0x5a030204225029d2, 0x24008134002f4351, 0xa634003d3f5002, 0xf6204012aa500391, 0x20302262210247a4, 0x100a7a63008b3300, 0x1eb210047834003e, 0x32070136b40007d2, 0x2100a4a12023bb31, 0x1a2305017d20402, 0x30206012a704006a, 0x3010310321006120, 0x2044a20601363030, 0x1a12140387b53044, 0x42040324213008c2, 0x1702504040415b50, 0x13f312000310100, 0xd2203048ca500443, 0xb40013b3040193a0, 0x30139304019b3120, 0xb2a610239204023, 0xbb6101d422500332, 0x601e43030500206], fw [0x1f122, 0x10106a5105057030, 0x1973130322206003, 0xa207043ea30009a2, 0x600a637004f7204]]
def PTl7 : List ℕ := [fw [0x202030009a4000, 0x1b400001d3120027, 0xe32001bf14000d22, 0x1000070200442060, 0x9a300044607000, 0xe120005f140005e, 0x1200054020023e61, 0x1bf420006b6000, 0x23f600013b30003f, 0xa200013321001960, 0x30019a6000046260, 0x1fa030027e40003, 0x1a050000f520027e, 0x540030a600002a73, 0x20000044a0700, 0x201000000a500004, 0xb5000316050003a3, 0x26b600041a050, 0x1d6030001a74002, 0x7f600005f650000a, 0x5200010000000000, 0x1b501000d70600, 0x223030018740001d, 0x7030009a620028b3, 0x161600241050, 0x3b500011e20002, 0x3e02002a340000ca, 0x300018214001b403], fw [0x2b103002be1200, 0x23f03001e6020029, 0x1030018b30001662, 0x1003030300252030, 0x363210047703002, 0x7e61001b505001f6, 0x50005f120000b30, 0x15a600006a6300, 0x1da7000060000042, 0xb500016b03000da0, 0x6002ee5400043210, 0x16704001bf53001, 0x7b40001b1040013b, 0x400047b700034b70, 0x57020005a1200, 0x235060005000003d, 0x6160012704001ea5, 0xa706002be540, 0x51000004a24000, 0x4a60003fa50000e7, 0x100040000006a70, 0x13100001e60400, 0x2740500061010034, 0xb400007710002bf6, 0xfa610038b700, 0x256030003a71003, 0x67210018a6000030, 0x361000012603], fw [0x29105003bb6000, 0x2ee620027e650000, 0xf6300241030004b6, 0x100231040009a610, 0xf12002be60000, 0x90000033704002ea, 0x31002ca410012a70, 0x206040011e5000, 0x2be63000ca600008, 0xa6300080000023e0, 0x3000050500412060, 0x21100001be64001, 0x83300001a7100115, 0xc1000007a62, 0x2e405000700000, 0x910200086030023, 0xe620023f640022b0, 0x40017a500017a510, 0x2ca60000d206000, 0xb400001a700000f, 0x43002b4050017b60, 0x8101002e10200, 0x2ee310021a040005, 0xe52003fb700023f4, 0x3002710500005040, 0x13b60001b401003, 0xb600006a400014a, 0x210009a500007101], fw [0x22b70000172100, 0x3a23002be650005, 0x5010023e14003633, 0xea51000e0000, 0xfb600045b40002, 0xef300013a30001a1, 0x18a200021a06, 0xda24000c61000, 0x502000d000000b, 0xa600035704000050, 0x300275060003b100, 0x1f1000045320001, 0x7a610000500002bf, 0x2002da040005f43, 0x23f02002020400, 0x2740100237500036, 0xb4000055040040a5, 0x234060009a700, 0x14100001a621001, 0x4a61002e1050006b, 0x5200316030003100, 0x3fa600002a2100, 0xe4300111000023, 0x5050031604001be0, 0x2003f3200027a400, 0x2b1050021605003, 0x704001db60000aa, 0x74000a0000001a23], fw [0xca61000550200, 0xba5000055030011, 0xf400018730000cb5, 0x1f206002e5060, 0x5a600012a04001, 0xda20002e4020015b, 0x50000cb21002b506, 0xd605000bb6000, 0x31a07003d707001e, 0x603002ba60001220, 0x40002a740030b700, 0x6a71001bf40002, 0x6b700005e430015a, 0x100027f630023f40, 0x26721002b40300, 0xda070026b40001b, 0x1000000e30000010, 0x20001a75000c2100, 0xa530001310002, 0x7f320005f630000e, 0x640006b500038a60, 0xf650022b0300, 0x5f520000f530000, 0xf51003d703002ee6, 0x50004a73002d2210, 0x252040045a70003, 0x76100028100000fa, 0x630038602000f000], fw [0x29104004120300, 0x1b700008a600004, 0x7130011f20002262, 0x7000aa23000cb300, 0x216210038a70000, 0x5f50002cb0300212, 0x7001eb700042303, 0x1c1000009a7200, 0x192050030b050005, 0x1020038b300005a1, 0x3002ef63001ca710, 0xd6030005e64001, 0xda600005f6100146, 0x2100274060005f13, 0x1a7070045a2000, 0x212030005f150023, 0xe500016b50000461, 0x2ef310008a710, 0x26b30001aa21002, 0xbf61000ca7200275, 0x40003a740004b03, 0x2bf12002b70200, 0x1b1010035b700041, 0x1000027e50002632, 0x100027070020a030, 0x27f410027103000, 0xd20700176030025a, 0x610016b700042703], fw [0x41000026b5000, 0x256210008a64000f, 0xa7100115010013b5, 0x105050045a300, 0x2e4060018b70002, 0xef500025a030002b, 0x410017703000a603, 0x12100000710200, 0x7a63002b4060001, 0xb530037105000da7, 0x3000ca73002e5040, 0xba720011e42004, 0x12050010e300011f, 0x430025a21003d100, 0x10f32004460300, 0x31b51002bf500014, 0x6040008a50001150, 0x40010503002ef420, 0x2e103002b504002, 0x210000333210008b, 0x50002ef600008221, 0x11f52003310000, 0x47b030010f400019, 0x7050003b700027e5, 0x30011a610000e600, 0x2bf430015312000, 0x3b600011f500000e, 0x32000cb600044207], fw [0x31607000ba6300, 0x5e400027a500000, 0xe14002a100003c71, 0x1260500017340, 0x38b500000404003, 0xd70600236150002b, 0x510000f140004b13, 0x3fb500000f3200, 0x27e600000e50001f, 0x6210005f400020a0, 0x400091000001b630, 0x3b430015a20001, 0x8b50001ca520012a, 0x7300004000022721, 0x38b40000010100, 0x11e430010e320018, 0xb200005e320011e6, 0x1cb60002ee530, 0x3a70002a740000, 0xaa750011a6200216, 0x60011f630010a60, 0x17150010f6200, 0x9a600027f50001a, 0x6060018a40000cb6, 0x10028a520004b600, 0xbb500009a63002, 0xbe51001f7050004a, 0x700012b700044605], fw [0x1a203001e70400, 0x6621000fa50001b, 0xb02002ee300019a7, 0x1f60700101010, 0x11a130004210000, 0xd6210011e640026a, 0x720010e630011f61, 0x2606002ee2000, 0x19a050010f650013, 0xb210028a620003b5, 0x30011f130003b300, 0x11f150010f52001, 0xf540027e30001a6, 0x4001a605001c703, 0x2221000430300, 0xa70700011000000, 0xe130015b600000f0, 0x2000461300146050, 0x312060018a50000, 0xe101000f703000ea, 0x520006b010041607, 0x16b51000040100, 0x28b6000081000033, 0x3030002713000c10, 0x1001bf0200115030, 0xf62000b100000, 0xda25001f603000ca, 0x2400105020013a73], fw [0x21a03000710500, 0x5e530018a720015, 0xa400019203002ee4, 0x3b21003c7300, 0x36b600000f40003, 0xb030042b7000371, 0x300137400040603, 0xab530036b2100, 0x54050017a710011, 0xf120038b60004710, 0x10f5000016050, 0x67130016a73000, 0x5f620033b700013a, 0x640013a400038a40, 0x5e540015a7200, 0x3bb03001da500005, 0x40400162210038a5, 0x25a040005f540, 0x6b410000f30001, 0x4a710005f32003b7, 0x3001f2050000330, 0x2d203003bb5000, 0x5e50001fa060004, 0x73400026040012a2, 0x40007b3100133400, 0x2aa610015703000, 0x51050034b6000037, 0x3100061000004b53], fw [0x17a640027f4000, 0x3c104000d7040004, 0xb51001a221002da7, 0xa7340009a210, 0x18a300015a64003, 0x5a03001373000097, 0x210017b70003bb04, 0x41606000a70400, 0x34b500014a640006, 0xa210031204000ab6, 0x30012a0300311000, 0xe510027a60002, 0x120500016030005b, 0x300008713000ca41, 0x1be43000ba3000, 0x21a210005f02000d, 0x6060005400001220, 0x30016100000db530, 0xcb43000bb32001, 0xaa230008b0100077, 0x1200055000021a07, 0x41a040019a7300, 0x66030045b500045, 0xb3000017040044a0, 0x300133300007b410, 0x6703001da40002, 0xbe020042b40000fb, 0x700011f30000cb40], fw [0x227030009a3200, 0x13a410004a510003, 0xb400001b21001db2, 0x25606001aa030, 0x1cb50001b102000, 0xf600013b43001ba, 0x630004b710009b50, 0x8a41001be1400, 0xca310009b71003d, 0x7040023f50001bf1, 0x6000ba2000307050, 0x41a070019a64002, 0x2b60001bf63000d7, 0x34000c731001bf65, 0xb720000da0500, 0x23e60003fb400000, 0x405002a101000e10, 0x40006b4000235000, 0xdb13000cb53002, 0xea40000bb420018a, 0x140012b43002ee60, 0x1030000e4200, 0x1e202003fb600018, 0xb400043610002971, 0x47b6000473030, 0x11b32001fa21001, 0xb502001b50300063, 0x1001bb400017a60], fw [0x341010010e4200, 0x1f6060044a04002a, 0x7030042b60000860, 0x4002ea600013b530, 0x1bf600027b41001, 0x9a03003120300051, 0x30005e420011405, 0x1b10001db5000, 0x127310040a600000, 0xf50000a100000cb7, 0x10025a71000bb700, 0x1ea630004101002, 0x8b700000105001a7, 0x4000fb500011e54, 0x10e43002da2100, 0xda2100446060011, 0x4040012b53000c33, 0x100086020011f540, 0x9302000cb41001, 0xf430045a5000026, 0x5000bb300014603, 0xd205000a70500, 0x2aa60002d621003f, 0xa400000e630011b4, 0x2002ca4000226140, 0x83010005e15001, 0x1e520010e4000111, 0x50015a500010104], fw [0x2bf40001ab1300, 0x8b51000fa400001, 0x614001c704002cb5, 0x20023f120013b710, 0x19b430005e60000, 0xc72100004030005e, 0x300005101001cb70, 0x45a40001960500, 0xea500030703002b, 0xe50002d100000270, 0x6001f604002ab400, 0x71030031205001, 0x8b420035703001be, 0x50000d1000005e63, 0x1fa05001be3200, 0x347030011e120013, 0xa500010e500000e6, 0x50037a5000147060, 0x6a410034100003, 0x87020016b1300231, 0x3003bb700022a75, 0x21a150015b4200, 0x191000004b21001f, 0xa250013731001bf3, 0x6b510003a510, 0x2d6050015a70002, 0x3b020011e5300301, 0x54010020603], fw [0x1ca700010e5400, 0x1ab530026330002a, 0xa710021a05001ea0, 0x2003c7200019b530, 0x1b1050000f64000, 0x4614000aa030030a, 0x6200187230015b70, 0x71060009a4100, 0x160600146060002, 0x705000a605000270, 0x40016603001eb320, 0x1db120000f42000, 0x5e61000c7300044a, 0x50014a700003730, 0xa6070028a7200, 0x33b600018b520023, 0x100000c3210033b2, 0x1001b7020009a420, 0xda030003721001, 0x97040016734001f2, 0x4001db400015723, 0x36b700008a2100, 0x1d22000171000009, 0xb520016b23001cb1, 0x3002ab50001f2070, 0x477040021607002, 0xbe400017a70000f6, 0x30015b120000506], fw [0x2ba40001be5300, 0x21221002b5000035, 0x7050047705001bf5, 0x25a7000005010, 0x1eb42001db42003, 0x6140022b21003fa, 0x300011103000ca51, 0x24a010001a0300, 0x10102000ba400045, 0xb20002e500001b40, 0x500275000000f130, 0x104002ba50002, 0x4b21001bf120028b, 0x500005506001c734, 0x4313001172000, 0xc3300022b53001b, 0xe54000ea60000472, 0x10021b530045b600, 0x20b13001fb53001, 0xb404001b30200054, 0x3001bf54000eb20, 0x1a734001bf3200, 0x2ee50001cb23000d, 0x2030036730000332, 0x10019731000e1020, 0x142210001604003, 0xfb200006a50001c6, 0x400351000011e15], fw [0x23404002372300, 0x33b030023f540004, 0x714000d204002273, 0x40008a7000166040, 0x217340025100000, 0xe5400316060016a, 0x500020734001f734, 0x11e630031a0600, 0x10e620024b31000f, 0xa7000252210023b4, 0x200421000013b700, 0x114020022b13002, 0xd6040023e5200026, 0x100261000024104, 0x21b630034a7100, 0x44a06000e1050023, 0x1050005f640020b5, 0x30004a50001fb630, 0x15b40000a203000, 0x21000006b61002ab, 0x700005f420001705, 0x45b700023e2300, 0x4060041604001e, 0x721001d7230038a3, 0xda04001f7150, 0x44203000d604003, 0x6b30001140100115, 0x20004b20000e500], fw [0x1eb600011f6000, 0xcb700023e120011, 0xe610010e65001ea6, 0x44100001e7030, 0x4b700001706002, 0x1603002b100001f2, 0x300016250011e40, 0x54060041a0600, 0x9b62000ca500000, 0x1000022a71000870, 0x300047600004a610, 0x2a610016a21000, 0x13210008b6100055, 0x50026b23002e100, 0x1eb50003f72000, 0x2da03002d2040015, 0x220002c603001be4, 0x13a510000e610, 0xeb300040100002, 0x34050018320002ab, 0x600005f530005104, 0x34a700023f6300, 0x27e0200111010000, 0x7300031705000460, 0x300101050018a700, 0x23e540040604001, 0x2706002ea5000412, 0x4001e3210027f02], fw [0xd705001b40600, 0x26030038a71001e, 0xa700004704000260, 0x70031a0400183400, 0xea40000a604002, 0x605004420400016, 0x27003b3030002a71, 0x1ca500006a5100, 0x1fa0400271040022, 0x704001b103001be4, 0x2002160400357060, 0x126040011506000, 0xfb400001a730015b, 0x2000075000026731, 0x1fa070024a5000, 0x2c10000086210006, 0x6130027100001140, 0x3003b10000062210, 0xe530005e02001, 0xe7020004b10003da, 0x30026b430041207, 0x3bb610027f3000, 0xf10000033300041, 0x6030000e62002560, 0x4001be65001c3030, 0x446040005e14003, 0xfb300031207001d6, 0x20002ef200007104], fw [0x11104002bf3200, 0x10f4200101030009, 0xa520005f600018b6, 0x1be6000027030, 0x29712002ca70001, 0xb106003072500196, 0x40016a700008a51, 0x4a230011e3000, 0x29b41002ef400004, 0x60400096210005f3, 0x27e4100187200, 0x3a40000d707002, 0x7702001be130003a, 0x73001bb30001be30, 0xe1030023e1500, 0x457200000106001b, 0x5000030b71003b70, 0x40011e620010e600, 0x86130022304001, 0x1f640010f630000e, 0x4000274040021204, 0x303050027f6200, 0xcb5100156200020, 0x606000bb40002bf0, 0x30026b210022a700, 0x27e430033b50002, 0xca500003a5000274, 0x30027f430027f12], fw [0xe02000510600, 0x2ee420042b030031, 0xa030017b50002340, 0x20045a600000f540, 0xe520000402001, 0xa6070023e40001be, 0x160044205002be43, 0x2621001260600, 0x47030040a70002e, 0x4040004360002be0, 0x3004160500114060, 0x1b200009b60002, 0xef61000a606003fa, 0x7000227050016a60, 0x2ee43002340100, 0x92210023502002b, 0x4040008b60002560, 0x50033721002e4030, 0x2d7340011505002, 0xc7310005b4000105, 0x4002bf620033703, 0x40b03003b30400, 0x28b40002be410024, 0x10200017030006a6, 0x10000f610023e430, 0x6a600000a60001, 0x56030036b50002b4, 0x1002bf410011f53], fw [0x2d603000d607001, 0x3721001cb030020a, 0x70001db700026730, 0x2eb61002d60600, 0x2cb7100223210030, 0xa61000fa510008a6, 0x10011e140010e530, 0x41a03001f221003, 0xd705001630300212, 0x60004a71001a603]]
def PTl8 : List ℕ := [fw [0x506000040200, 0xe6500001050000, 0xe620000400000040, 0x5000050000001020, 0xe310000e54000, 0xe500000e4200004, 0x40000f610000e43, 0x403000070100, 0xf430000f210000, 0xb300000e40000010, 0x40000e010000b200, 0xe210000f50000, 0x1010000a520000e, 0x630000f650000f52, 0xf54000050100, 0x5020000e320000, 0xa600000f620000f4, 0x100005050000e300, 0xf320000503000, 0xf400000e410000f, 0x510000a510000000, 0xe20000010000, 0xf530000e510000, 0x4010000f640000f0, 0x10000f3000001060, 0xf200000a50000, 0xe520000e610000f, 0x600000e640000a40], fw [0xe530, 0x4060000504000, 0xf4200001030000e, 0x600000f630000f31]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 97 (Sgen 97 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_7 : span (Z 3) 7 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 7 0 = true := h_3_0_7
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
theorem h_4_108_3 : span (Z 4) 3 108 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_15 : span (Z 4) 15 96 = true := @span_join (Z 4) 12 96 3 h_4_96_12 h_4_108_3
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_0_111 : span (Z 4) 111 0 = true := @span_join (Z 4) 96 0 15 j_4_0_96 j_4_96_15
theorem z_4 : span (Z 4) 111 0 = true := j_4_0_111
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
theorem h_5_672_3 : span (Z 5) 3 672 = true := by decide +kernel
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
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_384_96 : span (Z 5) 96 384 = true := @span_join (Z 5) 48 384 48 j_5_384_48 j_5_432_48
theorem j_5_480_96 : span (Z 5) 96 480 = true := @span_join (Z 5) 48 480 48 j_5_480_48 j_5_528_48
theorem j_5_576_96 : span (Z 5) 96 576 = true := @span_join (Z 5) 48 576 48 j_5_576_48 j_5_624_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_99 : span (Z 5) 99 576 = true := @span_join (Z 5) 96 576 3 j_5_576_96 h_5_672_3
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_291 : span (Z 5) 291 384 = true := @span_join (Z 5) 192 384 99 j_5_384_192 j_5_576_99
theorem j_5_0_675 : span (Z 5) 675 0 = true := @span_join (Z 5) 384 0 291 j_5_0_384 j_5_384_291
theorem z_5 : span (Z 5) 675 0 = true := j_5_0_675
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
theorem h_6_2184_12 : span (Z 6) 12 2184 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2196_12 : span (Z 6) 12 2196 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2208_12 : span (Z 6) 12 2208 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2220_12 : span (Z 6) 12 2220 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2232_12 : span (Z 6) 12 2232 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2244_6 : span (Z 6) 6 2244 = true := by decide +kernel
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
theorem j_6_2184_24 : span (Z 6) 24 2184 = true := @span_join (Z 6) 12 2184 12 h_6_2184_12 h_6_2196_12
theorem j_6_2208_24 : span (Z 6) 24 2208 = true := @span_join (Z 6) 12 2208 12 h_6_2208_12 h_6_2220_12
theorem j_6_2232_18 : span (Z 6) 18 2232 = true := @span_join (Z 6) 12 2232 6 h_6_2232_12 h_6_2244_6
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
theorem j_6_2160_48 : span (Z 6) 48 2160 = true := @span_join (Z 6) 24 2160 24 j_6_2160_24 j_6_2184_24
theorem j_6_2208_42 : span (Z 6) 42 2208 = true := @span_join (Z 6) 24 2208 18 j_6_2208_24 j_6_2232_18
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
theorem j_6_2112_96 : span (Z 6) 96 2112 = true := @span_join (Z 6) 48 2112 48 j_6_2112_48 j_6_2160_48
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
theorem j_6_2112_138 : span (Z 6) 138 2112 = true := @span_join (Z 6) 96 2112 42 j_6_2112_96 j_6_2208_42
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_1536_384 : span (Z 6) 384 1536 = true := @span_join (Z 6) 192 1536 192 j_6_1536_192 j_6_1728_192
theorem j_6_1920_330 : span (Z 6) 330 1920 = true := @span_join (Z 6) 192 1920 138 j_6_1920_192 j_6_2112_138
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_1536_714 : span (Z 6) 714 1536 = true := @span_join (Z 6) 384 1536 330 j_6_1536_384 j_6_1920_330
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_0_2250 : span (Z 6) 2250 0 = true := @span_join (Z 6) 1536 0 714 j_6_0_1536 j_6_1536_714
theorem z_6 : span (Z 6) 2250 0 = true := j_6_0_2250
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
theorem h_7_1344_12 : span (Z 7) 12 1344 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1356_11 : span (Z 7) 11 1356 = true := by decide +kernel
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
theorem j_7_1344_23 : span (Z 7) 23 1344 = true := @span_join (Z 7) 12 1344 11 h_7_1344_12 h_7_1356_11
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
theorem j_7_1152_215 : span (Z 7) 215 1152 = true := @span_join (Z 7) 192 1152 23 j_7_1152_192 j_7_1344_23
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_599 : span (Z 7) 599 768 = true := @span_join (Z 7) 384 768 215 j_7_768_384 j_7_1152_215
theorem j_7_0_1367 : span (Z 7) 1367 0 = true := @span_join (Z 7) 768 0 599 j_7_0_768 j_7_768_599
theorem z_7 : span (Z 7) 1367 0 = true := j_7_0_1367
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
  refine prove_base 7 97 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (112 : ℕ).testBit i.val, fun i => (113 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_107557__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_107557__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340276869199203951151603269044755496960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340276869199203951151603269044755496960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107557__k10.upper, PEqualNP.Outside.V_meta_107557__k10.lower⟩
