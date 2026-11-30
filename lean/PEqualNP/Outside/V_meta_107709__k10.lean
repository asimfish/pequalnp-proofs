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
namespace PEqualNP.Outside.V_meta_107709__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xffffe8a8fc00c000) 64) 0x0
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
def rowsT : List ℕ := [98, 76, 74, 70, 74, 67, 14, 100, 77, 75, 71, 75, 69, 15, 102, 88, 88, 82, 76, 71, 26, 106, 89, 89, 83, 77, 75, 27, 108, 97, 97, 84, 96, 77, 28, 105, 105, 85, 97, 80, 29, 108, 106, 86, 98, 81, 30, 87, 100, 82, 31, 102, 102, 83, 35, 104, 84, 37, 105, 85, 39, 106, 86, 43, 108, 87, 45, 88, 46, 89, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 99, 78, 78, 78, 90, 99, 78, 101, 79, 79, 79, 91, 101, 79, 103, 90, 92, 90, 92, 103, 90, 107, 91, 93, 91, 93, 107, 91, 109, 99, 101, 92, 112, 109, 92, 107, 109, 93, 113, 112, 93, 110, 110, 94, 114, 113, 94, 95, 116, 114, 95, 110, 118, 115, 99, 120, 116, 101, 121, 117, 103, 122, 118, 107, 124, 119, 109, 120, 110, 121, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x2aaab34f3250, 0xbd3ff43fd0d55566, 0x9e64a17a6fc83f20], fw [0x333329783f6f, 0x416bd77bfe66652, 0xf07edc000d3a6e7d], fw [0x3c3c2bad8ee7, 0x9b6946bbe7787857, 0x5b1dcb26920c75ca], fw [0x3fc03ed24667, 0x9f4ffbd7af7f807d, 0xa484471e1ef5ab56], fw [0x3fffd5b6dbfc, 0xf2c5ebc4087fffaa, 0x4926e9a489d38000], fw [0x3ffffffffd9b, 0x6dba142850ffffd5, 0xb6d9165970204081], fw [0x3fffffffffff, 0xffffffffff80002b, 0x6dbbbefbf7efdfbf]]
def NN : ℕ → ℕ
  | 4 => 43
  | 5 => 559
  | 6 => 2001
  | 7 => 1343
  | 8 => 72
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff24b608, 0xf8a4afc0f745d5c1, 0xed4b1252e4a1771f, 0xe0320705e00abf28, 0xdf29e36fd3a99d57, 0xd268431cbd0ea87f, 0xb68ea237b3adb312, 0xaf8675a8af1e9b4f, 0xab129dfe9f2df03a, 0x961b77178eae2ecf, 0x8dd1862789426e64, 0x8808da19865a2e37, 0x8527eaf47c07ddd1, 0x636c9c9c5d17e2b1, 0x546e477e4d41d825, 0x47082d6d46c1d1dd, 0x39f57b672e921a93, 0x2b5a483d2812144b, 0x2531252622945a04, 0x215901591fb36adf, 0x1b24531c12f0e7fc, 0xebd31a80546c671]]
def HTl5 : List ℕ := [fw [0x1fb1444a1f9e6ab7, 0x1f8a96de1f22e0c0, 0x1ecebac71e1cbfaf, 0x1e12cbe71df7d557, 0x1cae89651ca17dd9, 0x1c7cdd051c477a19, 0x1bac3d641b705d9b, 0x1ae1b6831acdb883, 0x1ac13d8a1ab7bba1, 0x1aa1b05d19eb0846, 0x18533d0e184eb47f, 0x17cd0ee416c9bfd2, 0x162e831d15dc50b3, 0x158e6727156e3b97, 0x143c4a551435eec3, 0x140a32f413c64ecc, 0x13a89d2c139d9a00, 0x12e7049012c1c9d5, 0x119ba56210b1502d, 0x103b18da10208cdb, 0xf98fab50e724804, 0xe16e8250db032e9, 0xda91b910cc7b1a9, 0xc716f8d0adc5033, 0xa9d8adf09ec3166, 0x8e8f9b40873d291, 0x7bed946079ca50a, 0x6f2d5c30648b29b, 0x5f1694505bdeac3, 0x3e458e4036a901e, 0x2d9b4e902cb4f0f, 0x2c9539501a1877c], fw [0x3864801336fc9e7f, 0x36f8f7b336340ea7, 0x35e902cd357264c2, 0x34f9cc2934ce7ab9, 0x3435aac6338608d5, 0x329aacc632546e1e, 0x321b05073176f98e, 0x3171d06d315bdd94, 0x306b3a4e305f7049, 0x305f303b303a745d, 0x2fa198c52f913405, 0x2f5cb8562f15eb8c, 0x2e90e1482dd3da92, 0x2db03acf2d54aa67, 0x2d2c34a42bf4d49c, 0x2bdd511b2b11961e, 0x2a95716329a2f264, 0x297b47e12947ab63, 0x29138b2328f008c9, 0x28dcb20e286b7986, 0x286498c026efec83, 0x26e52264263a0bdc, 0x2574ce5424ea72a7, 0x24cb879a2427a792, 0x23fd8d9a23ee0095, 0x231ecb3622fc26c7, 0x22e252f922bcaa0c, 0x22945a04222c43ac, 0x21d43598219b2451, 0x20e528da20af2af7, 0x20651c1c203575e8, 0x1fc27d0a1fb36adf], fw [0x529fa42051611efd, 0x515c69ba51265ac7, 0x5109a72350f500ad, 0x50bf07b84f729840, 0x4ef4e4674ef0d6ac, 0x4e9de88f4e5a955a, 0x4e5391ff4e523bee, 0x4e349a0d4d011d8f, 0x4bb2d1224b549fe0, 0x4aaee2e74a0f7b6e, 0x4a0ed0cc49837f8e, 0x49025f7b4885db2d, 0x4870d06448501fa8, 0x47aea61d47836348, 0x472073eb46c2acc3, 0x46811747459e8dab, 0x4594254f4562935f, 0x452601f94484ddfb, 0x440d502143fa0832, 0x42f44b8542c299c1, 0x41035d0040bbe207, 0x40b26ae040234e1e, 0x3fe4d9183fd50b9f, 0x3f6d55813ee4865b, 0x3ee28d173eb74634, 0x3e04d7b33d4cdc42, 0x3c74453d3bf704e2, 0x3bb419663b85514a, 0x3af737ab3a457e2e, 0x3a361ace39f91746, 0x3964d2d038d5d5e9, 0x38d39cc638871d6c], fw [0x6d3d0e526d1f5cb2, 0x6bf93e096b54b593, 0x69e2f734690481a2, 0x68ca7502688bf3d3, 0x679d7be9677ea53b, 0x674dacab670f29a0, 0x66599c1e65c9bebc, 0x65acd0a565a3a2ff, 0x65783f4e63fbd47f, 0x6362f0ec62d07ab7, 0x62987db461df5ac2, 0x6191a73e6165f772, 0x614a415f6141a7e0, 0x61006af460ed913f, 0x60d9af0c60c3924f, 0x604c04755fe7e3c5, 0x5f1fce8c5ee957b5, 0x5ecaef115e1f7bcf, 0x5e133ceb5d3a3739, 0x5d24b10e5cac8d7c, 0x5c8c74565c50746f, 0x5a7a9cba5a74086f, 0x5a438c0757b19a2e, 0x57450a0a568419ce, 0x5637783f5530ef4f, 0x550687c554dffe75, 0x54d3984754c5d1c0, 0x548df8da5401da29, 0x53d04d8253bec6fe, 0x539ff6dd5390aaf1, 0x538c282153520038, 0x53189a4d52b8776f], fw [0x8c44af998b89e834, 0x8a8c373189d2268e, 0x89b27f9189720daf, 0x88252a2487bc6dd7, 0x86a85e7a85e8b299, 0x857a52528560d17d, 0x8515aa7584546c47, 0x840c30e983ae4406, 0x8371c4e08340cee5, 0x82d918c782d35c8d, 0x81c3061581709af9, 0x802c3bb67f3fa861, 0x7e49691d7db93431, 0x7d8578de7d0f4151, 0x7d0f0b1c7c59127f, 0x7c3e3fe77bc157b4, 0x7ba303327b86e5ad, 0x7b4d9ec97b36ced8, 0x7af368d57a95bcbc, 0x7a06ae0d780947ac, 0x773d0d3476fc1a44, 0x76f7cdea76092b66, 0x75f3a57375be399f, 0x75494fec74dada05, 0x7498a4bb74587609, 0x73e85b7d73bd149a, 0x739f62fa730aa619, 0x72dd4a7a72aac346, 0x7241913f717a13a3, 0x7068ff326f27f915, 0x6e96f8ae6e833701, 0x6d853b316d6e1652], fw [0xb067dca4b005bb7a, 0xafc859a2afb1221d, 0xaef476ffaeb203d4, 0xae2e3a48adc0bddb, 0xacd69464ac7aa9ba, 0xac5dfbb9ab8cc476, 0xaac5d974aac40805, 0xaaae8212a99f2285, 0xa87a81f4a7b1b2cd, 0xa79ea930a6fcef73, 0xa677dd15a63cf762, 0xa616eec0a3647a46, 0xa3165ed6a249432a, 0xa1cf06afa1855bc3, 0xa0e294d5a067295c, 0x9ed952e59e13a286, 0x9dfb9d819dda858f, 0x9daf4f4d9d43a210, 0x9c08a0399ad0fd42, 0x9a1d05c79a0469a4, 0x99a6db1099722cc6, 0x98fadc4998a69e6e, 0x97eb85a497db3ef0, 0x96f3644d96c39bc8, 0x9633521594b16d43, 0x941456ff9335011b, 0x9306fc31925452da, 0x920683dc90735e05, 0x90522cd690131e4e, 0x8fda9efc8f495a6d, 0x8f4005048e399d8a, 0x8d84a7108cb434a5], fw [0xd016ac5ccf65f283, 0xced3372ecdf77dbc, 0xcdb1cddccd5f1b03, 0xcd3de9d4cd1e1d0d, 0xccc79fc6ccc12c71, 0xcc81659fcbb3932a, 0xcab0e807ca127c5e, 0xc9f34d68c9e8383c, 0xc9b3361ac977095e, 0xc9662626c7d04b20, 0xc6f2c7cdc6ee5c91, 0xc69da8eac688ad3b, 0xc647997ec5f51869, 0xc5c0848ac57f92dd, 0xc4ac005ec49c0c5c, 0xc36754aac31d7973, 0xc1c79bf6c1abd2f4, 0xc07448bbbfb80c1c, 0xbf160c1fbed7f4f4, 0xbce74e62bcb7c392, 0xbcad82b3bc5ee0f3, 0xbc4214b3bc0c6c0f, 0xbb6c9518ba3a51d5, 0xba0fcb01b9f44273, 0xb904b6bcb8f85159, 0xb7f7d5cdb6c6c2ff, 0xb6b0f6bfb5930827, 0xb50ef883b4abe734, 0xb476882cb3a0f3db, 0xb368aae4b2bddfc2, 0xb245547bb205d7c0, 0xb1c32a17b170b900], fw [0xec0c4c4aebb6c525, 0xeaac7ad9e9c8ec5c, 0xe98cb9bbe92b5d25, 0xe920e807e8e48aab, 0xe8d42e59e8c019f3, 0xe86b347ce7bfc26e, 0xe7a5a48be7a4ffce, 0xe78c9d75e64df3a9, 0xe60908a0e5bb6f1f, 0xe54086a9e53032de, 0xe511fb34e4c8f8cf, 0xe48e1b78e40eff74, 0xe3cd2b3ce341eec9, 0xe31fedbfe2fd85b2, 0xe20ee32ee1195ef0, 0xdfee1345deedc088, 0xdec08061de9f7735, 0xde6f6c35de66ebe6, 0xdde61466dd7fcb6b, 0xdcffaee0dc8713ac, 0xdc2ea10cdb7dab7b, 0xdb6707c5da8c828a, 0xda2e3431d942c61a, 0xd8f093b0d8475f26, 0xd7ee1094d74a31c0, 0xd6ee93b8d587dac4, 0xd51d73aed4fda533, 0xd40c7c42d3df214b, 0xd3016be7d2f7e69c, 0xd2945ecbd1a04642, 0xd17b5a74d0ca2b78, 0xd07316ded06e8d70], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc8ac4e, 0xff782f55ff6b2332, 0xff1a42abfce47cc9, 0xfca3c91afbb0d911, 0xfba1ea34fa395899, 0xfa3608ebf9399e2b, 0xf89d643cf848bd10, 0xf7e24b72f6e8a645, 0xf6c62227f55cf109, 0xf52f4804f4e68d57, 0xf4dcd274f4bdda82, 0xf4ac8a29f44be341, 0xf4464ca8f345f523, 0xf21d5df4f218a053, 0xf1ed1cc8f1bd6e49, 0xf162452af0afa06f, 0xf0ac025af010aaf6, 0xf00c3b61efc0c639, 0xef40203bef1a3c19, 0xeefa10d9eef2d955, 0xeed7c171ee784641, 0xee3dd43aee3c523b, 0xee233d02ecda158e, 0xecad5911ec847544]]
def HTl6 : List ℕ := [fw [0x77b3d6f0728e11d, 0x727e97f06e79745, 0x6e4337c06c4569f, 0x6a3eb52068b12e5, 0x6861962062ef5c7, 0x60785cc05f3a90c, 0x5e7f47a05bf199b, 0x564ae43054f8312, 0x53d3c68053d1294, 0x5071edd05040ab0, 0x4c5a29d04c48df5, 0x4c4568204c3bcb7, 0x4bcb8a904b003a0, 0x4959a95048a1750, 0x4363c1e042de307, 0x429ac6c0413649a, 0x3f24baa03da2dac, 0x3b5819c032efc7a, 0x316b153030e2a29, 0x2eaee4502dcc51b, 0x2da4a9002d3ab3e, 0x2c4896002c16913, 0x2ac697c02a3006f, 0x29f19e7027c4ec1, 0x27901a602580c8d, 0x2115cd601ff0fb7, 0x1eb4e4901d93f29, 0x1c5711801c26cb4, 0x189af3001810c2d, 0xf405b4008d699a, 0x89cb8500750350, 0x53fb8e0017c0bb], fw [0xf4f13510f33e0ab, 0xf0548c50f0345b3, 0xecc1da80ebb37f7, 0xe97f2750e8b6849, 0xe8afd900e6ccd55, 0xe3592c80e206e14, 0xe08e02f0dfca8f8, 0xdf94a730dce5dcc, 0xdcd7ff70db97bfc, 0xdb903bc0db6f9c8, 0xd6431750cd86840, 0xcd76b900cbabfea, 0xc8a80bf0c88a2dc, 0xc841a4d0c7f338a, 0xc7d73970c4fb493, 0xc4ed3ae0c21a599, 0xbfb399e0bc6d291, 0xbbdd3470ab11c39, 0xa9373bb0a896eb6, 0xa7b4f4b0a63e8eb, 0xa4e62f80a323c8b, 0x9a766b3097ee010, 0x97bb45d095fb11a, 0x9583056090d5069, 0x8e3060f08d289d8, 0x8cc35270881ff31, 0x87b902c08769d10, 0x871b02308594571, 0x8516585083f98c2, 0x81cd42e080af748, 0x7e723d307d2ffce, 0x7bf1f5207a067cc], fw [0x1852426e181a436e, 0x17b4963517af749d, 0x17aa0830178bb201, 0x1754310417318c95, 0x16fd0ae916f20fda, 0x16d7a50316c9bfd2, 0x16a58da2169dd8dc, 0x1670ec281663a82d, 0x162e831d15a6f27c, 0x15684f0d15580ac4, 0x154f1f751545e19e, 0x153b3e3f15200edb, 0x151a9c52151a8ea8, 0x149a81ea14769746, 0x146a08e5145b1218, 0x144110901422f4dd, 0x13ff1e4513f174a6, 0x13e6aa1813dff6d2, 0x13bd904213ac59ad, 0x131c328c131a800c, 0x12ec7dc41254ce8d, 0x1252257d124831b5, 0x122e86b2121fb333, 0x121a2d4f11f3d9e9, 0x117f50a2116f8502, 0x11491c1211137a03, 0x10d6e3a710c57f92, 0x10a6533510579ebb, 0x1030d1291025875a, 0x101c1539100728fd, 0xfe1a3320fd14f67, 0xfa5c3690f686bd8], fw [0x2085c2a2207af423, 0x205218ee204ef65e, 0x204bbd192042fbf8, 0x2018e200200954fb, 0x1fc469b21fbc5076, 0x1f4ea10b1f445fd3, 0x1f3a1f9c1f177b2d, 0x1f0071c11efbea3f, 0x1ed7fe721ec30caa, 0x1ea741771e5a243a, 0x1e50112a1e43186d, 0x1e3dc40b1e0bb849, 0x1e0121081ddbcfe7, 0x1d97fdb51d756900, 0x1d5278181d256e97, 0x1d1e821e1d007d40, 0x1cae89651c7f5c87, 0x1c73dee41c6682fa, 0x1c29f7251c28fde0, 0x1bf3775e1bc47e2f, 0x1bba00dd1b800bd7, 0x1aea0f2d1ac9de37, 0x1ab7bba11a8f0155, 0x1a6f71aa1a622394, 0x1a3814151a361bea, 0x1a21c2811a1329bd, 0x19ea9d4619e2a856, 0x19d9cb6319cbb6d1, 0x19aa3422198c9235, 0x1958bdc0194c308f, 0x18b8090118983a53, 0x186a44b8185d0d60], fw [0x2810290227e91ed1, 0x27c74fac2765dbb6, 0x2761b9b6275fe38c, 0x27251da727116380, 0x270d4d1a26f9ab03, 0x26f90127265cd527, 0x2638c40d25f8ae6a, 0x25e4887525a7363b, 0x2597817525969c47, 0x2582f031257a687a, 0x255804ba2556b243, 0x254c04bd2543b75d, 0x25367f2a250bf986, 0x24e348702486cdec, 0x246fda2b23fe851b, 0x23fd8d9a23fa7f2a, 0x23cf4f8523bb7e52, 0x23922a5d23808388, 0x237438be235fa3f4, 0x23561be423398eee, 0x231ef7ad2302f1ae, 0x22f3e52c22c4cdb6, 0x229c3c6522556042, 0x2248f29d2200121f, 0x21e43d4121ba9242, 0x219022ba217bf0bc, 0x217b46e0215d5eaa, 0x21520ac92150a525, 0x214f4fa1212d5e32, 0x2126f84b210ef22a, 0x20fc1f6120ed259c, 0x20cb1ef520b81a5d], fw [0x2fc4f7a42f9dc191, 0x2f7b2d732f621441, 0x2f38ea042ecf86aa, 0x2ebf284b2eb9b997, 0x2eb6012c2e7ae3fc, 0x2e5b0be12e5a8892, 0x2e4425232d9a389e, 0x2d36913e2d33a3b3, 0x2d1f663d2d090294, 0x2d0647972cc985d9, 0x2cbc833a2c99e5e1, 0x2c90b9a52c74eabb, 0x2c6ca5ba2c6456e2, 0x2c5c3dd72c55c8c3, 0x2b8bffce2b88f161, 0x2b5c0fc42b43fd19, 0x2b35ae532b313ff2, 0x2b1a70812b05aecf, 0x2aec19cf2ae55167, 0x2aab81a92a9584c7, 0x2a8b39a92a878788, 0x2a7da7fa2a7affa3, 0x2a4ce2952a209370, 0x29fbccc229e68428, 0x29d7de6f29c3f6c0, 0x29adc8b12995320a, 0x29712fa2293d570e, 0x291a976629117994, 0x28fe3a1928d5668a, 0x28b8fc88286b1094, 0x2850ee5d284287fd, 0x28415133283501c7], fw [0x388a1c1538871d6c, 0x3884c64a386322df, 0x3862242238316e7d, 0x37d7b48737cf41a3, 0x37991d043794982f, 0x3738df1437340ad2, 0x372567c236f72012, 0x36cdb5a936ba5d20, 0x363285d9362c104e, 0x35e0194835ce3f2d, 0x35bb7b91358e75c4, 0x357b176a3538c2ce, 0x350d966f35021989, 0x34ff9f0834a6eed9, 0x34a271d2349ff397, 0x349352f934880fc1, 0x3452f1093452cfe6, 0x3412c775340a716d, 0x33ffd8d533ea7661, 0x33b846f333b67878, 0x33a2bb4f339f6c85, 0x3380cc13332690eb, 0x3317f2e532f3b334, 0x32ecac0232eb29c5, 0x32d5cf0b32888ac0, 0x3259fa40323a3d81, 0x31dae55031a7ad7b, 0x3165487930dfa1c8, 0x308c4603306047b0, 0x30293bf0301c0421, 0x301bee4830190fe8, 0x3018660c2ff8b9ea], fw [0x41b9e21141a2aa46, 0x4166cd3141532a82, 0x411424e3410deb29, 0x4108866441035d00, 0x40f8fc3440a03261, 0x40531955403d396f, 0x402d30373fe4d918, 0x3fc45b023f994221, 0x3f302bc33ebe3db5, 0x3e9428103dd60930, 0x3db8e55c3d8e03f5, 0x3d8bef933d125276, 0x3cdf0d3e3ca90c9c, 0x3ca636323c9f9083, 0x3c987fb73c9163db, 0x3c4b6ff03c3ea284, 0x3c24efff3c1d8d38, 0x3c085fbe3c079b74, 0x3bf966b53bf06005, 0x3be9f9933bcb30c8, 0x3bbb1a413b88a9e7, 0x3b55d9b93b55b48f, 0x3b38f6a53b22781a, 0x3b03587b3ad29a9a, 0x3a659cfb3a575a3b, 0x3a367ec03a32c669, 0x3a202c193a18093d, 0x3a16fb7f3a0c1ada, 0x39d3f37939b0042d, 0x399fdc63396830a8, 0x3964d2d0395b67c7, 0x394bd83738e6cadd], fw [0x4a039a1c49fd6efd, 0x49edc5ac49d7fd2a, 0x49bbce99498aeb94, 0x4984d6524966551d, 0x49603d4f49233576, 0x491d303c48fb378e, 0x48e18c4248b39f0f, 0x48595bba48424939, 0x483be5e84839e859, 0x4805b35047d55cab, 0x47a0eefb47836348, 0x476ff446476493d5, 0x4763a266472fbfc3, 0x47189d4746d509ee, 0x4685c16f46321d1a, 0x462acfd445cb7685, 0x45baf3b6459684cb, 0x455bc0954555c6b1, 0x45502de8454290a6, 0x452b55c0452a667b, 0x44d268c644d0efa0, 0x44c29a29446078ff, 0x444f7f5e4410bc7b, 0x43da659b43bc159b, 0x439258be4363d1fb, 0x433bc851430bbe3c, 0x42dc26c442c1be79, 0x4293f9394288f7cd, 0x427a4da24270664d, 0x4269ffdb423cfd61, 0x42378179421a1c34, 0x4208b02f41fc5971], fw [0x523ed000520cf381, 0x5205392e51b251bd, 0x51a8892a519d62c5, 0x519c732d5179ad4a, 0x5169b98951180fa5, 0x510a8b4350f75cbe, 0x50f60ec250efa6fd, 0x50e1262650c7ce74, 0x50b1696b5085da3d, 0x4feba1e84fe0d369, 0x4fcc591f4fc5db5e, 0x4fa826634fa77c87, 0x4f8c02764f6d549e, 0x4f402d664f3de27b, 0x4f39dd694f18f823, 0x4ec73f144ec24f81, 0x4ebb10514ea96e3d, 0x4e91542e4e78f1d5, 0x4e6a88864e315956, 0x4e3104f54ddeabb1, 0x4dcc5e924d7c7363, 0x4d671d184d664bc5, 0x4d52869a4d41af2d, 0x4cef343b4c918067, 0x4c661f724c179052, 0x4bc3587a4bb5c20a, 0x4b7a6fd84b76ba8e, 0x4b5b13c44b50af00, 0x4b1f6e844ae11467, 0x4acde82f4abe77be, 0x4ab97f9c4a75e9c0, 0x4a53d2c24a4fee73], fw [0x583da08458313a4d, 0x57b59b35579856ba, 0x5764c94557612c6e, 0x575b2ea85731d998, 0x57309ff3572de332, 0x572d2018571b1d0c, 0x56f46bee56cde382, 0x5695f120568f5cd5, 0x56864b03566ba830, 0x5660d9b1565ee06d, 0x565deb14564588bb, 0x5634dbec55f2f402, 0x55d799c655c70d0c, 0x55c021fd559e3d14, 0x55887f7655770dae, 0x5548ca5e5535d0c2, 0x5525584a550f14da, 0x55092a7355007125, 0x54da9f4454d5ec43, 0x54c5d1c054ad39c1, 0x548ca6115444f95b, 0x543fee02541d4993, 0x53eb17ea53ddccd8, 0x53db874e53d7d158, 0x53c1b575538824d4, 0x537a285053605e70, 0x534706be53429b35, 0x53385da653312789, 0x530054df52bdf8b4, 0x52adfc36529f6e34, 0x528b565452886c87, 0x526a03e35253683d], fw [0x5f84b2df5f7e4552, 0x5f5112425f209bac, 0x5ed86d065ed5d615, 0x5ed57d455ed2ad8d, 0x5eb3d21a5eb100ef, 0x5e8e76855e7bb1b5, 0x5e4e0aed5e0ada0d, 0x5decf0455de7dc5f, 0x5de15e9a5db27687, 0x5dacfba45d6ade08, 0x5d1a321b5d0f631d, 0x5cf7490e5cf50372, 0x5cdee6b55ccc25e5, 0x5cc159a15cc016e2, 0x5cb7b0a35c99eb08, 0x5bd2e1b75bce648f, 0x5b9314925b448f6e, 0x5b41c79c5b3837a1, 0x5b1dba0d5b16f051, 0x5affb3565ac1b7a8, 0x5a438c075a3a1c30, 0x5a2646aa5a241f4e, 0x5a1716cd59f81a50, 0x59e2367359c8a898, 0x59ada51c596b1985, 0x59558b9f5942b7d1, 0x59400574593a6ba4, 0x593346a85930be20, 0x5923cc9158e028a1, 0x58936fb158853f76, 0x586c7cce586406f0, 0x5863a45358632132], fw [0x6806a223678f6354, 0x677009f967592b6f, 0x6713c37766a14e0b, 0x6676f70d665c5030, 0x665667cf662ccefc, 0x65fe4b9a65e59830, 0x6533d86264d4a356, 0x649cbbc1645067d4, 0x643869a0642d01ec, 0x6408140463ff2fd7, 0x63f96bfc63dfa34f, 0x63b8d04f63b23252, 0x63a3482963a256ba, 0x637e7e0d637509ba, 0x6371f4a4636e7417, 0x635d5ee362b352cd, 0x62aeefd062a50595, 0x629506096274f084, 0x6239d81a62197e28, 0x61c8250b61a41650, 0x619393b46178da92, 0x61727420615b9729, 0x6154c280614085e4, 0x60fea72f60e9e4d8, 0x60cb2f9560c3924f, 0x60a2cafa609ba63e, 0x608434c86075771d, 0x60663c2d6064394c, 0x604c047560402c56, 0x6039f9c3600e2db3, 0x600946125f9f760c, 0x5f9852db5f8a1b61], fw [0x6f28cea36f25fa7f, 0x6f1f54c06f1cc9e5, 0x6f1435826ef95d9d, 0x6ec720db6ea8b837, 0x6e95e0406e7a0746, 0x6e6448996e602523, 0x6e434b946df10611, 0x6df010416dcb5ec6, 0x6dbc1f9a6d510a1f, 0x6d339f676d2a225b, 0x6d1c9e7c6cd014e2, 0x6c88b8026c3ead7a, 0x6c3278256c259ddd, 0x6c186b676c0f8543, 0x6c0b4d0d6bfeb46b, 0x6b49b4c86b318012, 0x6b1e58556ab24d14, 0x6aa000a86a9e8b67, 0x6a8af42d6a38d697, 0x6a2c7a576a290b41, 0x6a06c87d69e8070a, 0x69a84038699e2c81, 0x6992ba45697de883, 0x697257a1696127bf, 0x695d5d96695862b8, 0x6943dc2969228f5f, 0x691de5e368ec2e5e, 0x68da6dc368bfd9ba, 0x68bc46de68b72844, 0x68b154e5688ddbd7, 0x6849ee7668482b53, 0x681d4098681399fc], fw [0x77d2203477d0e3c0, 0x77c6461677b0f4ff, 0x775c6e61772b75d1, 0x77276d35770ebd3b, 0x76fd984476f3d0b7, 0x76bfb077767d6002, 0x7669a0b376092b66, 0x75816c25757c40bf, 0x75741c7575694df6, 0x755f9470755e9c5f, 0x753d503175091580, 0x74dec86f747c54d8, 0x74409dbd742d0d53, 0x7426727e740e6af0, 0x73d3dda173750e2f, 0x735c143a7327fe00, 0x73167813730671cb, 0x72f26c8272cdc4d1, 0x72ca29ba729948aa, 0x7240d1eb723ea68d, 0x72276b51721820dc, 0x720ef9d971a743b3, 0x717a13a37144a71f, 0x7136e15d712341ec, 0x70f62e6b70cb5a65, 0x70bcb95370b8b1c8, 0x70b5bb68708e784d, 0x7073ca6f704ea363, 0x6ffdeecb6fda2ee4, 0x6fd869006fcbd3f6, 0x6fbb39646faa4dab, 0x6f606c866f368332], fw [0x805fdda180578a0c, 0x805349778046c858, 0x80351d9b80231656, 0x801ece8d8013420d, 0x7f9642967f6f6df0, 0x7f463f287f231ee2, 0x7f02ab547ef2358c, 0x7e55d99b7e50ea08, 0x7e078c5c7df62217, 0x7dee7a777dde5a7b, 0x7dc70d507d8ec383, 0x7d323dd87ce9a75a, 0x7c99cccf7c5a8ff2, 0x7c3bc9ea7bffbd53, 0x7bf1d3a57be75afa, 0x7bd7072f7bb6bf31, 0x7b7df3a97b7b1744, 0x7b7668fc7b6dc8a3, 0x7b63688f7b5afcc7, 0x7b00cfbb7aff266c, 0x7ae596bc7acd2ad9, 0x7aba12d87a64bd83, 0x7a3a2a7779fa0f1f, 0x79d358eb79b05d8e, 0x7996374b796a95e2, 0x7906b73a790240c2, 0x78f2703078e8d8fd, 0x78e24ac87896ed94, 0x788f00217889d215, 0x7887bb08784cb623, 0x7847930878423996, 0x784196b77827e8c1], fw [0x88060e0287f23eda, 0x87d60f4787a53c9a, 0x875a96f3874ef75b, 0x870b079486f07775, 0x86f070d186efc6f5, 0x86b60cd286aae625, 0x86a611038696e55f, 0x85ef743885ed7af4, 0x85e6f48c85d16e99, 0x858d62158546ebf4, 0x851d7fda8506bfdf, 0x84f1704e84e6a1cf, 0x84e69d0784e5753f, 0x84e1653584baa40a, 0x84a8c3d38491a56e, 0x84546c47844c8bc5, 0x84407e8a83f988e6, 0x83c4913f83b24420, 0x837e5fd4836715bb, 0x83666bdf8361ecf2, 0x835b2f1482fab35f, 0x82dfd99082930233, 0x828241c9826856e3, 0x82477d9382296363, 0x821b85d9820c2cf8, 0x820406ff81e00a1c, 0x81db030f81ba0cde, 0x81ad710181891080, 0x8154c176812ca728, 0x811c5f5e81061bc1, 0x80846e84807e15bc, 0x80706a89806fc0ad], fw [0x90dd11f290c7d1e2, 0x90c2e50f90aaf1dc, 0x909c2748905dfeae, 0x902fab658feac9a1, 0x8fd975ab8f755958, 0x8f6facf68f604595, 0x8f5b578e8f495a6d, 0x8f0663108ebae6b4, 0x8e816a3e8e7e5952, 0x8e6148148e19d9a7, 0x8e0a4c3c8df91eef, 0x8ddc40de8daf426d, 0x8d3315fa8ccc27b3, 0x8cb7d6aa8c90801d, 0x8c8eb26b8c6d813c, 0x8c5b136d8c253073, 0x8c10a4be8c098bca, 0x8be955188bd85e88, 0x8bd171d48bcdf481, 0x8bb0fd078b9f20da, 0x8b952b3b8b7d112c, 0x8b64aed38b4f28e0, 0x8b4a179b8b3811f1, 0x8b20dfac8b10fbe6, 0x8b0930fb8af90196, 0x8ac084d28aabdf18, 0x8a987e3c8a54f1f0, 0x899ffb7689603eba, 0x89414adc893ad354, 0x88ff7f1c88a6a0c6, 0x886ec32888662cd6, 0x8859164e88394dcb], fw [0x996c90e0995ef676, 0x98fb60a998f407af, 0x98efb29a98e38ab5, 0x98be9eb5983acad1, 0x982f742e9823f49f, 0x981ea5759799e014, 0x9764758b97603332, 0x974bc4a497202849, 0x971c2d9096cdf371, 0x9699621a96903c8d, 0x96863e12963c0427, 0x963b1f5e9607975b, 0x95fc44fc95ed4271, 0x95d5e63a95c22f76, 0x955408b695247095, 0x9521cef194d2a71f, 0x94cd4b8e94b6e870, 0x94b3ed7d949c8f2a, 0x94603abf9404fa6a, 0x93eed69993b9a080, 0x93adb8ce936e3dd6, 0x936e37ef93378038, 0x93337b349331e2b0, 0x9330f141930eb8b3, 0x930e65e992fd0e9e, 0x92def02e92d92559, 0x92b2ca0a92acb514, 0x925a6e979231034f, 0x91fad1d891cf2f28, 0x91baf51391b7604e, 0x9186e4139157a14e, 0x912f2773911cdb21], fw [0xa1bdeb55a1997014, 0xa16e2469a140b0be, 0xa117947ba112b0c7, 0xa10ecae0a10bfa32, 0xa107a1f0a0d95750, 0xa0936187a090b167, 0xa0740fe3a06785b6, 0xa059f4eca04cddb1, 0x9ff1adcf9ff02e29, 0x9fea92409fc765da, 0x9fc22a449f90f1e6, 0x9f868a019f31b33c, 0x9ee3e7e09eb4df23, 0x9e85f5179e83b6e9, 0x9e76cb039e55bb62, 0x9e3752be9e1d72ee, 0x9e0e91009dea5b15, 0x9de8497c9de44814, 0x9dc7c4d49daf4f4d, 0x9d7fa0989d68aef0, 0x9d3edc599d3b18e0, 0x9cfde93b9cc1e0e2, 0x9c91fdcb9c857858, 0x9c827dc29c77b5d4, 0x9c5eb91d9c31d589, 0x9c152f169bf5dec6, 0x9bba48679b623a35, 0x9b3dbe029ac6a958, 0x9a9e33859a91479d, 0x9a725d309a67ab67, 0x9a60c3a99a207cfe, 0x9a16f1e79a0a4696], fw [0xa9dc1241a9c8f917, 0xa9c82f15a980ce09, 0xa9466c23a9321cf9, 0xa91b7eb6a8e2fedb, 0xa8c112aea8abedfa, 0xa870e54fa8350807, 0xa7efb15ba7d659a9, 0xa7c484fca7c22001, 0xa7a818dca79acbe4, 0xa78808e0a75ddd66, 0xa74a4186a741c210, 0xa73315c6a714c83f, 0xa6fcef73a6ba1642, 0xa6ba1058a67aba49, 0xa66b54c3a65e14fa, 0xa65cf494a63b3d8e, 0xa60dab85a6011a6f, 0xa5f8e516a5e53ffd, 0xa5e34786a5c69cf2, 0xa58e31caa56de870, 0xa51006aca50fcdd2, 0xa495d65aa41a5cb2, 0xa40aef5fa4095dd7, 0xa406f176a3dad1b7, 0xa3b3b6dda3acb99b, 0xa3a4d04ca351d239, 0xa329dccda2e4c557, 0xa2cd0584a2bab865, 0xa285b07ca2763571, 0xa2584bc8a254b01e, 0xa251134ea20fb812, 0xa1e44d02a1cd4f1a], fw [0xb234d830b2273e11, 0xb20e0b0db1c963cf, 0xb1bda9edb1b8ba7d, 0xb181df1cb17a0796, 0xb16324e9b1310d88, 0xb11cb430b118ca51, 0xb0db0241b091dc92, 0xb0777a81b060cb2d, 0xb04c031cb041d1dd, 0xb036d467afd562df, 0xafc852d7afbc4841, 0xafba1e82af722f88, 0xaf485268af287603, 0xaee5bfe0ae99b693, 0xae866d83ae78dc13, 0xae6fb7a3ae688eb4, 0xae51bb2eae34e8cb, 0xae29a841adf16bac, 0xadd14bb9adc3adf0, 0xadbbb8e1adaedfd3, 0xad97183bad86f1bf, 0xad6d6ba2ac8b98f6, 0xac6db3d0ac148ba1, 0xabe90f0aabe82879, 0xabe3ae08abcc854d, 0xabcc7683ab9ef9e9, 0xab86d579ab65a1b6, 0xab3bb4d7ab1912af, 0xaae65c8daac4adfd, 0xaac1d50baaa43760, 0xaa94e694aa7ba790, 0xaa612fbcaa3ada88], fw [0xbb1eafebbb19cc8c, 0xbaf3495abaee2e84, 0xba7cff4cba590cdd, 0xba3a51d5ba1749c1, 0xb9df803db9a1a807, 0xb9977311b97eb303, 0xb9464cf0b91ac077, 0xb8fd7ce4b897382f, 0xb8674278b827c075, 0xb81633fdb8145abf, 0xb7f0f3a8b7a4234a, 0xb7a14fcab77c7256, 0xb71e1258b711e2da, 0xb6e0df30b6bf15e9, 0xb6aec7cfb655a63b, 0xb6498d38b63c4e89, 0xb5e138c2b5da65dc, 0xb5c7801fb59d8917, 0xb58a3ceab57ade3d, 0xb57638efb5758f13, 0xb5600920b556c8f1, 0xb544786cb53fd08c, 0xb52ec028b4add78e, 0xb476882cb4753c56, 0xb43bbf29b4132a33, 0xb3ed71eab3a5e695, 0xb39732e5b389c187, 0xb375e410b30a07e2, 0xb2eff02fb2cc4b25, 0xb2a9afd5b28b7937, 0xb24a595db23da6a9, 0xb2380c3eb235b73e], fw [0xc353fe95c2fd1f59, 0xc2f6523cc2f1faf6, 0xc2d41d1cc2bcd9b4, 0xc29ba8e8c296d087, 0xc2942d2dc28002b7, 0xc274ed16c262ede4, 0xc26093b3c23b4f9b, 0xc232a8f2c20af84f, 0xc2094c4cc1ce7034, 0xc1ae8bddc19be154, 0xc19480d1c1527d84, 0xc14e8226c0dca114, 0xc0c754c4c0c1548a, 0xc0bd31dfc0b6cb6d, 0xc054f746c045a5ca, 0xc023015bc01d3a52, 0xbff89868bfe384a0, 0xbfde18c8bfce2cb4, 0xbef9eb01bee3cd59, 0xbed32ee6beb4e9c5, 0xbea7c6bdbe844e25, 0xbe759472be49da13, 0xbe14f276be0c036e, 0xbdd82468bdc7275a, 0xbd92623abd7f6512, 0xbd702b82bcfc3670, 0xbcfa2c9dbcd81ede, 0xbccf5b1ebcb7c392, 0xbc8b9205bc86fa51, 0xbc05b0eebbd36082, 0xbb4aaa03bb439a43, 0xbb316085bb2dbb61], fw [0xcbf03942cbd9afff, 0xcba1b396cb98c420, 0xcb9539fbcb4797cb, 0xcb319e32cb1cfad4, 0xcaee8b94cad3117d, 0xcac7fddccab79067, 0xcab50e66cab285de, 0xca8666a7ca6743a5, 0xca5b63e4ca12d222, 0xc9ed9427c9e8383c, 0xc9cd2242c9542364, 0xc916d6cfc8e2f42c, 0xc8dea0b7c89cba05, 0xc89053a5c861cb52, 0xc8439415c841e210, 0xc7e0c655c7d9e59a, 0xc7cee790c7a369f4, 0xc77ca2f8c6cc3c6d, 0xc6c9c499c6b15c3c, 0xc61a63e2c60744aa, 0xc5d5ac10c5c36011, 0xc5b7436cc5a1f5ae, 0xc5a0bba2c58e1391, 0xc574e741c570d14d, 0xc54be3f0c4ff9146, 0xc4f5be8dc4e6b5ff, 0xc4dda99dc4ba2dc9, 0xc478f6e8c4472da2, 0xc42a1998c3f031ca, 0xc3eb9963c3cefe32, 0xc3b44882c389bdb5, 0xc362ab5fc360e670], fw [0xd4b3cfcdd4ada543, 0xd481a77ed4640de4, 0xd43ba0f0d43781a2, 0xd41d384cd413245d, 0xd40530bed3bce6b4, 0xd3aa49e7d370cea5, 0xd36ee572d3658626, 0xd344336ed3271d14, 0xd31d4ff3d2f5e62f, 0xd2e59264d2e15568, 0xd2df0938d2ab22aa, 0xd2735fded26aa8a3, 0xd22b482ad20e8107, 0xd1bdb515d1b35baf, 0xd1884c28d1852938, 0xd172e789d16273a5, 0xd138c814d10c2e78, 0xd0da5b1ed0570f3b, 0xd04bce2ed01f3832, 0xcfe332f9cfbfd432, 0xcf77d5d6cf6b4e6e, 0xcf5f29a2cf1cc04d, 0xcf133b02cec89218, 0xcec498cbcebd3de0, 0xce29c7b6ce103068, 0xcde8e43bcdbb9aa8, 0xcd852a76cd782be8, 0xcd614ef1cd309369, 0xccf28924cceb17ae, 0xcce57fdecc8ff75a, 0xcc8b4bd9cc237662, 0xcc209852cc15807f], fw [0xdc943015dc53a3ed, 0xdc2a20a6dbdeb5bd, 0xdbde20c8dbdafe00, 0xdbc2ef27dbb9944d, 0xdb8f580edb8eb96b, 0xdb615356db4414a0, 0xdb2d9470db2bb247, 0xdb2a83cedb2281ad, 0xdb161beddb00dd03, 0xdaf5ec3adaf5c9b0, 0xdadbd4c7da9b9808, 0xda82404cda5a240a, 0xda3fb8edda2de25a, 0xd9f0d4edd9f04584, 0xd9d1168ed94a761b, 0xd943ef4cd942c61a, 0xd8fed378d8c5aea5, 0xd854c5b2d8446542, 0xd82d304ad8088c4c, 0xd7fa99b9d7dd48fe, 0xd77e4be2d76c400e, 0xd75e1a2ed756a10d, 0xd755538dd6f8a9f5, 0xd6b4d548d6a8c5cb, 0xd689e7dbd680de60, 0xd65b0dded63fda7a, 0xd62d8e49d5adf800, 0xd55e1a80d54d72b5, 0xd53c3138d537a060, 0xd51d1e30d510a7a6, 0xd50be816d4cd5fd2, 0xd4c1fea6d4b873c2], fw [0xe441a12fe42fade7, 0xe40eff74e38013d4, 0xe34fa1e7e31da17e, 0xe30b1f20e2f8a60f, 0xe2ef3619e2c5683f, 0xe2adac0fe2733a08, 0xe25f8225e25d9297, 0xe258a2d0e24cdc8d, 0xe222bdfae211ea5c, 0xe20ee32ee1e11b6f, 0xe1cb240fe1aacef0, 0xe15bdb0fe14ccecd, 0xe14b8744e113252c, 0xe0f1bf70e0e1266f, 0xe0c31f7ee0c051eb, 0xe0a03bf4e08945ab, 0xe038f91ae0290e76, 0xdfee1345dfe110e8, 0xdfc43e4edfa67563, 0xdf72cdcfdf5d432f, 0xdf4ed0d5df3b4225, 0xdf296240df08b15a, 0xdee966b2ded37c99, 0xdec53865deba2e41, 0xde527823de3d3e10, 0xde000793ddfe522a, 0xddf7b730ddc863c4, 0xddc21f89dd800633, 0xdd7fcb6bdd375cd0, 0xdcfbe633dcf57fc1, 0xdce098addcdff9ce, 0xdcc8b480dcade742], fw [0xeb45eeaeeb26a2a3, 0xeafd61ceeafbb130, 0xeadeafa7eab68960, 0xeaa86713ea939aa7, 0xea71322cea6536f9, 0xea5928a0ea57a6a1, 0xea4c5e8cea3e9168, 0xea0df2f6e9c508c6, 0xe9793d9fe955e86a, 0xe91099c4e8c019f3, 0xe89c8505e885a229, 0xe85c97a9e84c92f1, 0xe8432286e83e56bb, 0xe82eed96e822b2ae, 0xe8203c83e81f4b14, 0xe813fd05e7eb6871, 0xe7eaf813e7d77874, 0xe7d2198be7ccd515, 0xe78c9d75e766641c, 0xe7525828e70b0cdd, 0xe705dc36e6e2a458, 0xe6887bbbe652c3c2, 0xe651992be5fe1c96, 0xe5e440c2e5bb486d, 0xe5b40c29e597aaf8, 0xe5822505e53ea5ba, 0xe50fb8efe5037596, 0xe4e5fdbce4db6e59, 0xe4c216a7e4ab8655, 0xe4763186e4705529, 0xe466b5a1e45136e0, 0xe44b172ce4474e7f], fw [0xf34197d3f325ac91, 0xf2e35066f2ca309a, 0xf29685f5f2826419, 0xf26dfa6bf22aed4b, 0xf22a436ff1ecac54, 0xf1bdf49ff178456f, 0xf14a9c6af135526d, 0xf117f584f113a0ef, 0xf0f72816f0ec5997, 0xf0dd1cadf0d92ee8, 0xf0c7de8ff0c05bd2, 0xf0be97b0f0ae4bda, 0xf080ae90f079a3ab, 0xf0588683f0227bff, 0xeff57f5aefeeec73, 0xefdcf9a0efd44051, 0xefa095e7ef721f27, 0xef4b5936ef40203b, 0xef38e646eed13028, 0xeecb89aeeec236c8, 0xee87f991ee84de1f, 0xee4d355bee4aba5d, 0xee2eb37eee104f37, 0xedc3dd8ceda9f214, 0xed9a9df5ed757fe0, 0xed58ceeded2d8edb, 0xed20e4d9ed0dff99, 0xec64dcd2ec5dec86, 0xec5d41d4ec519a0b, 0xec25bc97ec1a2c8c, 0xec098092eb656f97, 0xeb5f7890eb5b74a1], fw [0xfdcc8878fd86c5f3, 0xfd189d4afd00833b, 0xfc98fc1ffc19e660, 0xfba41b06fb8e6d11, 0xfb867798fb7564be, 0xfb16747cfaf3d515, 0xfa7bf264fa4b8ba2, 0xfa347b41fa29139e, 0xfa02013ef9fe607f, 0xf9f3508cf9ed414b, 0xf9eb24fbf9e29516, 0xf9dfe063f97c2eae, 0xf96356aef9545e7b, 0xf928aea9f9217b7c, 0xf91e92a1f914472d, 0xf8f94932f8e34024, 0xf8c253d1f7db60e7, 0xf7d9eb82f79c9eed, 0xf79ae303f782c8f4, 0xf76a669bf6feb95e, 0xf6d993fdf66a13de, 0xf654acfff63e1619, 0xf62c0a45f617543e, 0xf5f63f3ff5ed2826, 0xf5e2039ff5543bb3, 0xf5484ebff5409c49, 0xf4ff6bd4f48362b1, 0xf4756e61f46be49e, 0xf405b966f405b3d8, 0xf3fe121cf3aaf462, 0xf3a08900f37f542e, 0xf36c8229f3441535], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffe5fc04, 0xffbf5848ffa189ee, 0xff6bffb1ff52cee2, 0xff3f7cc2ff3e501f, 0xff168ffdfee4a7f6, 0xfebf058bfeb881d2, 0xfeb27d86fe866151, 0xfe66afaefe146dd8, 0xfe0089a0fdeb6284]]
def HTl7 : List ℕ := [fw [0xa16aeed0a0c057c, 0x9c7c79609c40b7b, 0x9500220093227a6, 0x92afb9208f2bff6, 0x8ee344708bf23ad, 0x8ba82fc087b902c, 0x852ccde084cc7a4, 0x81acb2c080d8f0e, 0x80552ea07eae208, 0x7ad2656079e3317, 0x77f0ba4075feaba, 0x71437ba06eaee9b, 0x6e906aa06b994de, 0x6a3eb5206a12a7c, 0x67859710647dd09, 0x614690105cd9b84, 0x59ce24a04fae560, 0x4c45682044a0d4f, 0x43429b50429ac6c, 0x4264bae036ef307, 0x3018376030061c8, 0x2f09dc502e1c562, 0x2d3ab3e02b9eaf7, 0x2adc52d029f19e7, 0x297cbb1028e0742, 0x262b5ee0184dfe0, 0x16c94c9015890ce, 0x141438d011ed799, 0x10dce0e010cd15e, 0x108450600ca22c2, 0xbb14d8008d35aa, 0x89cb8500727a9e], fw [0x16be0c7f16b3999f, 0x1647884e1605f1ac, 0x15a6462f15860af3, 0x15228b6a14d7cf98, 0x14d35d67147d0b58, 0x146dff92141a08f5, 0x13dfbdc0139b23c8, 0x1360da40131a800c, 0x12ec46e012e4ee2e, 0x129f8693127efc93, 0x127329d9126df19e, 0x11e4424f11da2c22, 0x11c246e211b121a7, 0x117f50a2117c9050, 0x11677856114464df, 0x114321b6110233b9, 0x100a89830ff44742, 0xf72c63e0f25075c, 0xec820330eafe1ed, 0xe9cceb60e181034, 0xe011c9f0dde1d40, 0xd95f8400d5567c4, 0xd4113510d192d48, 0xced6ecf0ce0d3f8, 0xcde000e0cdda501, 0xc786c300c75a1c0, 0xc2e1e8b0c272ac2, 0xc21ffd40bf15740, 0xbac70df0ae7720e, 0xaa651f60a9f3e71, 0xa990dfb0a896eb6, 0xa63e8eb0a2a74be], fw [0x23bdbff82377df7b, 0x233cd66323383683, 0x23290364231877a1, 0x2314ff6922f84932, 0x22c4cdb622941ac9, 0x2278298d220c4fd8, 0x21f7f67521db969e, 0x21cbf8b0217bf0bc, 0x217b46e02154cc0b, 0x21362b9920d91eb9, 0x20d2b88520c1b8b8, 0x207af42320638569, 0x2018e2001fd6d2b8, 0x1f69912b1f1e4614, 0x1eacc4d71e9c5767, 0x1e8725e21e50112a, 0x1e3dc40b1e0d1b4d, 0x1dab491d1d974522, 0x1d6bf98b1d1e821e, 0x1c6682fa1bc9d1a5, 0x1b5363af1b240076, 0x1b1b7d2c1a923af5, 0x1a5918711a07fbba, 0x19ec857119d7d8df, 0x199bb34c1941c460, 0x19415f5418ff02db, 0x18c74f3f18b71db5, 0x18a388a6186b372a, 0x181a436e180c7155, 0x17c7902b176e6457, 0x175906951749acb0, 0x1738577c16e5329d], fw [0x2fdefbcc2f586a8c, 0x2f1c2cb72ede3ae7, 0x2ebb18f42ea6a511, 0x2e7b3a832dcd1041, 0x2dadc5db2d9a389e, 0x2d929dd32d7b2e20, 0x2d531d2c2cbc833a, 0x2c772b3b2c47b087, 0x2c34644e2c23db1c, 0x2c102f4f2c0138f4, 0x2bfbf8872bfb325e, 0x2bc9fdfd2bc07850, 0x2b43f9632b41cf3e, 0x2ad716db2aab81a9, 0x2aaaa2e22a7b9248, 0x2a421b1929e4b4ca, 0x29cb252029c3db92, 0x29aec63b299836c6, 0x295aa1b2293b7a3f, 0x28f82fd528d7d7a0, 0x28acab4128a1ef09, 0x288835b4287b9ab0, 0x28760379284603ab, 0x2837d67f283267cb, 0x28300b9427c17a60, 0x278a0a1f26f90127, 0x26f7b9d7259e4c5c, 0x25595c94254c04bd, 0x253e5625252ce89b, 0x24fdd80124636745, 0x23ebffd323eb536b, 0x23e2953823dce76b], fw [0x3b99f9a33b950b8f, 0x3b94477a3b22781a, 0x3b0f5cf43a5bd7f4, 0x3a2ff2dd3a03a455, 0x39f4ed5a39eeb91d, 0x39d8101e39a743f9, 0x392da6dc392c1a14, 0x392ad2f23907892f, 0x3906556e38f02493, 0x38c0c22d38995931, 0x3892dd73387a7b1a, 0x38560a043820aa82, 0x3807772037d5822a, 0x36ee2a9436ce76f9, 0x36cdb5a936c38ed1, 0x369579da368e4aa5, 0x36168d3335d67790, 0x353d332934a271d2, 0x34702d86345bf52e, 0x33f2747733f22e27, 0x33ea766133afec95, 0x33ad18ab33659191, 0x331b9eea32fcc0d3, 0x32a7552f32694e85, 0x32677552321eb423, 0x31a7ad7b3147b844, 0x311ccaf33114730c, 0x3101c10430d4f651, 0x3078cdaa306fec9b, 0x306e244c3058bd49, 0x303ce4f7303078ad, 0x301e45a42fe84930], fw [0x47d116704784caf9, 0x4753f3ee46b3e621, 0x469f69b14680b112, 0x46711d294668c71a, 0x465d0d86463a9efc, 0x4609d97445dde4d2, 0x45cb205345922451, 0x4550d3e445502de8, 0x454ef97a45168bf4, 0x44f944fe44eb5f95, 0x44b7247744a6c0a1, 0x4484b7ff44711c1f, 0x446182e2445b3ba4, 0x44573a4e443c24da, 0x43dc798143ba705a, 0x437fe83b4377f121, 0x4363d1fb42f47418, 0x42c7ecca42bfa388, 0x428f272042169708, 0x41e6a25e4187ec68, 0x4105609740f612dd, 0x40bebc8a40b955d3, 0x408523e44042ab4e, 0x403d396f40274a41, 0x3fed40743feb27d8, 0x3fe192fe3fd76a01, 0x3fadad243f9e4f25, 0x3f7b8ab73f0b4a48, 0x3ef95e703df88e5c, 0x3d8e03f53d87cb80, 0x3d608de43d116cd9, 0x3c77af073c24efff], fw [0x53d7d158539c5a39, 0x539a20d4536b81f2, 0x534c5a7f5348747e, 0x52b9efea52878d95, 0x5286e3b95271c7f1, 0x52373876520f7b61, 0x51eedb1c51ece748, 0x519d62c5519aea5f, 0x5195e74a518690fc, 0x50e1262650c7ce74, 0x50bfcc8050692ab1, 0x5030e27b50253f38, 0x4fede1484fc352d3, 0x4fc348a24f5ee6d7, 0x4f4960e44ec73f14, 0x4e78f1d54e511cb8, 0x4de8c0b14de049b7, 0x4dbda78f4d39e3a4, 0x4d25dfa94c6f2d01, 0x4c5cf9f84bc37ac9, 0x4b8793bb4b6285e6, 0x4b0bc0124b026668, 0x4aec68744a94463b, 0x4a6919dc4a32eeae, 0x4a02724649ffee83, 0x49eed66649e7b2f8, 0x49d92bcd496ddb00, 0x494d0e684935d6f3, 0x49279448491ce8e0, 0x48fb378e48b39f0f, 0x48a86bab48628f70, 0x483fed484800a41a], fw [0x61b850a960f5d8cb, 0x60c9372d607ad92e, 0x6040b2db5fe757d0, 0x5fd18cf75fbe9c8f, 0x5fbde1185fae09dc, 0x5fa544dd5f4f330d, 0x5ed566765ed2ad8d, 0x5ec059fb5eb62169, 0x5e7bb1b55e6cd56e, 0x5dc820135d73e4df, 0x5d7276235d4414eb, 0x5d4390925cdee6b5, 0x5c2859ae5bfc7ad1, 0x5bfb28f15be90348, 0x5bdfe7945bd6fb7f, 0x5ba007455a65212c, 0x59c87ac659873789, 0x59595c8a59386722, 0x593346a8588cad59, 0x5863a45358286965, 0x57d8adf757bea61b, 0x577df7f357612c6e, 0x575f62675708668f, 0x56e4559e569849b3, 0x565ee06d56419b10, 0x5638d2e455f69ed9, 0x55f41af055e57dcd, 0x55ae9cc255463d83, 0x55338fd7550bc2c6, 0x54d58d5d54c5d1c0, 0x54bb8322548c7288, 0x5482e0ca5424147a], fw [0x6ec720db6eaecded, 0x6ea8b8376ea748b1, 0x6ea6a7bb6e337542, 0x6df106116dd623bf, 0x6d98261c6d5990fd, 0x6ca007606c9eb06f, 0x6c9ae5986c4fec8c, 0x6c06498e6be65acd, 0x6b50a24f6af7a56d, 0x6af533126ae402e3, 0x6a9eb3346a11f247, 0x69ed9f4669a84038, 0x6954d317690862c8, 0x6904520a68b9e483, 0x68b5bafb68788509, 0x6876038b685bd84c, 0x6826a17368197c21, 0x6810bd116742926b, 0x66b7a04866ad2ad3, 0x667e2dfc66739312, 0x664dae8b6646f1a7, 0x663ea2d7662f38df, 0x65a527ba6573f2b2, 0x6566489c64dfbd9e, 0x64abf7d863dfa34f, 0x63ae375963a256ba, 0x636e74176366408e, 0x6354c99f633bb332, 0x63158ec762de1e05, 0x62c1cf3262b34a54, 0x629bc1da628b5b5a, 0x6234f512621c9926], fw [0x7c10414b7c0c6336, 0x7c040ac47bfdc788, 0x7be75afa7bd7072f, 0x7b54ce0e7b388437, 0x7aeb72a07acc4b2d, 0x7a9e88417a6c81e1, 0x7a4bf1b27a06d467, 0x794d923e791adb0d, 0x78e1b92278d3428e, 0x78d0ef0b7889d215, 0x7885b6a1787b5988, 0x78515e67783cf686, 0x7829cd4e7827b79c, 0x77f129f777ce87cf, 0x77a1b9477795e3a7, 0x7704886f7700eb22, 0x76dbf86b76948129, 0x768211227669a0b3, 0x759873fb758ba260, 0x75816c25751951b3, 0x74b9d45274a5d057, 0x74a5267b747c54d8, 0x747a84e77479fa1c, 0x74671db974135286, 0x73ffb6a673b256df, 0x7398c6e072df7b15, 0x72243221720e4d0e, 0x719f622e7182be3e, 0x7167a3a6715eca51, 0x70cb5a657088bc2c, 0x705bf2236f526963, 0x6f0a253e6ef6558d], fw [0x886cc947884e42e4, 0x8780cfed8767487e, 0x8766103a8734cd8f, 0x8724856186efc6f5, 0x864f545085ecc61c, 0x85e6f48c85d16e99, 0x85b38bc68547171c, 0x84c22a5e84b25f68, 0x846fb8ef8441713f, 0x842bd5b484216268, 0x83f251ce83f163ad, 0x83885e8b8367b45e, 0x831fc932830bc537, 0x82d1613882b239c5, 0x8285a5c882488a71, 0x81ecc2ff81d260ee, 0x818dfb928162405a, 0x812881d28100c9a5, 0x80d6b57b80ad40a4, 0x806fc0ad8046c858, 0x7fe575887fd2dbed, 0x7fcd98867fbf7d02, 0x7f848eae7f826a21, 0x7f4661b47f3e96c9, 0x7ef935817ef1fea8, 0x7e73a9667de9fa17, 0x7dc77f267da571e3, 0x7d9ea4067d474e5e, 0x7d2ab8de7d07eb81, 0x7cd6e4d67c9fc2ea, 0x7c8bbeef7c896f70, 0x7c3b73d07c2055bf], fw [0x95e46cb095cd3d5e, 0x959abdf6956ec57a, 0x955ef68d952dc4ce, 0x9528cd95950b0700, 0x94f4e32394c46af5, 0x94adf393949be9b0, 0x948554499452bafc, 0x941ff80e93eed699, 0x93d7627693d0129c, 0x936586729352e4de, 0x93266e1192a19278, 0x926cb88c9256a9eb, 0x92452ac7922a5c61, 0x91fba4b291f13aa0, 0x91d7e2ee91ada5d2, 0x91ab33ad9134f865, 0x90847352906ea963, 0x8ff10b338fb443e8, 0x8f898c558f4d3716, 0x8f1e2f698ee8c398, 0x8de4d0528dd9558b, 0x8dd2b4b48dbf91d0, 0x8daf1c008da48ba9, 0x8d746b7d8d251868, 0x8cd2af728cc77080, 0x8bcd0e978b9f20da, 0x8b64aed38b4a179b, 0x8b3ae5608aff61c5, 0x8ac4d1638abba3e0, 0x8aa168b08a725816, 0x8a0b4c0889516780, 0x8932400d88f31d88], fw [0xa4c0a583a478345f, 0xa40b05c1a4091f6e, 0xa3eb17eea3dfd962, 0xa37db836a37931cc, 0xa36595eca34908d9, 0xa3194bc1a2e4c557, 0xa2cc4d02a2b24b0f, 0xa295a900a285ecee, 0xa238cb65a2283d77, 0xa214397ca19fb7a0, 0xa12caa62a11c5957, 0xa0d80a189ff02e29, 0x9f711aa59f4e787d, 0x9f25ea4b9ee6c45a, 0x9ed60ccb9ec0cf5c, 0x9e7004849e699a70, 0x9dc559ac9d2c6fd9, 0x9d1864a99c91fdcb, 0x9c2517299c05e6a6, 0x9bf9eaca9b934334, 0x9b8b0d489b7fa754, 0x9b717a319a6aaec1, 0x9a278e049a26f77c, 0x99ff9c7a99ea619b, 0x99a02f41992198c0, 0x98901eff98777444, 0x987140e897d47c6b, 0x97c60d2e977d8e9b, 0x974bce6d97478706, 0x96d12cf296ab3635, 0x968a15ec9639b3ba, 0x9638df32963370f8], fw [0xae344a0eae0243ed, 0xaded1c27adec5a26, 0xadd70f85adb46d5d, 0xadb1404aad8ffd00, 0xad662e32acbf0d9b, 0xacacffeeac968608, 0xac84cca5ac36b12d, 0xac093973abf2f83c, 0xaba406edab9ef9e9, 0xab9edbd2ab971766, 0xab7e5989ab63a6ce, 0xab3950c7aad03cb5, 0xaab07b0caaaf8c23, 0xaa8b0c09aa5fdfaa, 0xaa55bdf2aa509cee, 0xa9ff42d4a9fe4624, 0xa9f93814a9efd9c3, 0xa9e59c34a9a9dcf5, 0xa9a08e62a9956eee, 0xa97acc5ba9501be2, 0xa94da63ca8abedfa, 0xa89297cda88e4579, 0xa867c84da859dbc5, 0xa83ab452a7efb15b, 0xa7cff666a7bf2755, 0xa7b65223a7753d8c, 0xa757093da744fb67, 0xa73f6db0a7346715, 0xa6894432a587f1b1, 0xa56a6f57a561c089, 0xa531d1dca52cb8ec, 0xa4fe5341a4f00acc], fw [0xb7abb88bb7896463, 0xb77c7256b779b52d, 0xb776cb84b7553e8f, 0xb7436b61b73bcfd7, 0xb71177dab70982ea, 0xb6f29165b698b848, 0xb655a63bb60d219b, 0xb606980bb5ffa885, 0xb5ff4369b5f7478e, 0xb5e3f1abb5dee395, 0xb5cbcbf1b5b2c777, 0xb5a56290b5a04e1f, 0xb5758f13b53af626, 0xb53614ddb4d5b1a3, 0xb4b4a4ccb452a020, 0xb3ca7341b3bca430, 0xb38a82c1b36a146d, 0xb35b2f41b3175213, 0xb2dadb53b2969f9a, 0xb20286ecb1e3ad16, 0xb1b8dd7db1abc4e9, 0xb1a59150b1918d55, 0xb170b283b16324e9, 0xb15b24f2b1310d88, 0xb0fb25bfb0e56b16, 0xb0bfaf7bb05f97d1, 0xb04e11aaaf7cfd1b, 0xaf7c006baf503ba4, 0xaf255c48af216cf3, 0xaecda492aec5043b, 0xae80992fae723086, 0xae6fb7a3ae5360a4], fw [0xc1efacddc1d297d2, 0xc1ba9044c1903ba7, 0xc18e6133c14e8226, 0xc1207d7cc11112f3, 0xc0fb6fe6c0fabb3f, 0xc0e258e6c0bf13b7, 0xc045a5cac0456dfe, 0xc029cc42c023015b, 0xc01fcec1c00e83f1, 0xbfea5298bfe384a0, 0xbfcaaca2bfbac083, 0xbf7fa5babf43c9ce, 0xbecf6740beb04c82, 0xbeacc9f0be777fb9, 0xbe0c036ebe0b0f31, 0xbdfa78b6bdaae89b, 0xbd821a49bd7f6512, 0xbcc125a8bca32a39, 0xbc8b9205bc74d3d1, 0xbc560b07bc388eb8, 0xbc2a53c7bb98d66a, 0xbb649e9fbb5c9ddc, 0xbb439a43ba93818d, 0xba384e1db9eca93a, 0xb9d65778b9aa4d0f, 0xb92b245bb92730ce, 0xb9083d08b8f82034, 0xb897382fb87cbe6f, 0xb86fb92fb82c9421, 0xb82a0d05b81149bd, 0xb8046400b7fe5442, 0xb7d72f9eb7b8082b], fw [0xcd98a467cd7f4b3b, 0xcd782be8cd6d6783, 0xcd614ef1cd13a206, 0xccdf83caccbce1a2, 0xcc9de84acba84ad9, 0xcadac8b1ca86cdce, 0xca2110acca10d566, 0xc9ed9427c993804e, 0xc98434a3c96853ef, 0xc91b2970c901ac59, 0xc9016a02c8ee1079, 0xc8529e1ac84cba15, 0xc81041efc7f2fade, 0xc7b41886c7a760de, 0xc791193bc7847ba4, 0xc774ae98c75c82e2, 0xc716bb36c6f70906, 0xc6e08878c6a99ad6, 0xc66f7415c66a58e0, 0xc65780e2c62cbb4a, 0xc5a78689c570d14d, 0xc453057cc42d0add, 0xc41e96f3c3f87f11, 0xc3f78c8ec3f53a00, 0xc3ad3ba4c383afbb, 0xc360e670c3246cf6, 0xc30ec9e1c2d8831a, 0xc2d4935fc2b89500, 0xc29ba8e8c28e2b7d, 0xc25f2d84c24d671d, 0xc246ecc7c240c941, 0xc22f5b11c2196d6a], fw [0xda0421a7d9d1168e, 0xd9b78ad3d98ce0ab, 0xd96da4a4d910d427, 0xd8fb4e34d8e5a7c8, 0xd8e1de8dd8e0ec23, 0xd884e414d86b6452, 0xd8446542d8154658, 0xd75a6c1ed7466f3a, 0xd745d834d73aab0d, 0xd7317053d71c3169, 0xd6f764c1d66d4daf, 0xd60089ddd5adf800, 0xd5963569d582349b, 0xd55e1a80d4f8854c, 0xd4c1fea6d4c06c63, 0xd4bb72c3d4add6d5, 0xd48e46b2d4781cc5, 0xd41676b6d3c5ee85, 0xd3953f81d375d2ea, 0xd31ecc80d2d41b62, 0xd265b50bd23e5cd9, 0xd2280879d179aa7a, 0xd11bfbcad1155f9c, 0xd10bb50cd0ec215b, 0xd0deab6dd0db09cf, 0xd0c52264d08205bd, 0xd069b327d01bdd98, 0xcfc41f39cfa76c75, 0xcf5fe99ccf3642d1, 0xcf1656efcf0077c4, 0xcec884b2cea84cf1, 0xce3aacdacda19eb2], fw [0xe4db6e59e4b1cd8c, 0xe48b6e69e4667ebd, 0xe44c9b94e4474e7f, 0xe44250e0e43b90e9, 0xe431af32e42b2aae, 0xe3f2ccdae3e8297b, 0xe3d5fbb5e3bfa6ba, 0xe39f750fe35e7a2c, 0xe35414fbe3191d48, 0xe2c5683fe2c32e4c, 0xe2a3d021e27c6b96, 0xe20ee32ee201399d, 0xe1c10945e1b63b0f, 0xe0e2f02fe0cf500f, 0xe074059de0697534, 0xdfb6e751df9ef8ad, 0xdf7b547cdf6d7ad5, 0xdea7ba93dea49a37, 0xde56eec7de27affd, 0xde0a2402dde67875, 0xdd9c37b1dd7af4ad, 0xdd682333dd5d9e88, 0xdcfbe633dcf57fc1, 0xdcde73e4dcdba651, 0xdcaa96c2dc943015, 0xdc5cd7a3dc55a251, 0xdc3ec55adc3a357b, 0xdbfc654edbde20c8, 0xdb8192c3db49398c, 0xdb2bb247db2281ad, 0xdb04bb18dab2ca27, 0xda6c2a53da392d0a], fw [0xf0d4018cf0c05bd2, 0xf0b483b3f09090ba, 0xeff71b75efd5659b, 0xefb866c9ef89dd8e, 0xeee58500eea67fec, 0xee8b01ebee87f991, 0xee5a56e5ee4d355b, 0xee4641b1ee19e6e4, 0xee12a936ee061a40, 0xedf05634edc3dd8c, 0xed972edeed55e10c, 0xecf3734dec402e18, 0xec3cbffcebbbea4d, 0xeb71a67eeb5b74a1, 0xeaf33926eae07ac3, 0xeabb9731ea79612e, 0xea78cd12ea5b78f8, 0xea3c78ffea0928b0, 0xe9e33cf6e9be1cc7, 0xe990d446e8dc9c9e, 0xe86cee71e84a2ec9, 0xe7ca0e7be7c80370, 0xe7bb1224e7931cec, 0xe75b125fe73790cf, 0xe7265e7ae718b634, 0xe6ff9668e6998d80, 0xe6967464e6509266, 0xe645b1d6e629475c, 0xe6082d1ce5ed9a49, 0xe572cd25e56d7e1c, 0xe562c07ce54ac418, 0xe4f7cd88e4ee70cc], fw [0xffffffffffd5ca64, 0xffbf5848ff4e1c36, 0xff060568feb881d2, 0xfe83c8c1fe1a6418, 0xfe0089a0fd6a1dde, 0xfd656ffafd640b16, 0xfd2dd069fcab8d73, 0xfca4abf6fc730bc8, 0xfc405d11fbbc7768, 0xfb0cb9fefaa1505f, 0xfa438552f9d1b4f3, 0xf96090cff916805a, 0xf79ae303f7944fd8, 0xf792ba42f782c8f4, 0xf7765fcbf76a669b, 0xf7423f71f6d86638, 0xf69b07f2f6960a0d, 0xf616e159f5e32978, 0xf5658b48f528c3fd, 0xf4f020fef4ea3b22, 0xf4bba5baf492af7e, 0xf46be49ef453faac, 0xf3e4dc70f3d2bdfa, 0xf3aaf462f38e81b0, 0xf36a7800f356d172, 0xf324c4e8f3124a42, 0xf272ad3bf2475eab, 0xf23bf095f1ecac54, 0xf1a90207f1a2dea8, 0xf19ff7f9f163965a, 0xf13e5d1ef0f72816, 0xf0f5ddd9f0ec5997]]
def HTl8 : List ℕ := [fw [0xd4bb72c3d179aa7a, 0xc383afbbc029cc42, 0xbe777fb9bb649e9f, 0xb5dee395b38a82c1, 0xadec5a26abf2f83c, 0xa9fe4624a531d1dc, 0x8ff10b338f1e2f69, 0x8cc7708085e6f48c, 0x8547171c7ef1fea8, 0x7e73a9667de9fa17, 0x7d07eb817c10414b, 0x7a06d4677827b79c, 0x7669a0b36566489c, 0x62de1e05629bc1da, 0x621c992660f5d8cb, 0x5d4414eb57612c6e, 0x50e126265030e27b, 0x4c6f2d0148fb378e, 0x48628f70483fed48, 0x4609d97445168bf4, 0x44eb5f954484b7ff, 0x44711c1f3f7b8ab7, 0x3d116cd936168d33, 0x33ad18ab32fcc0d3, 0x3058bd492ede3ae7, 0x28300b94252ce89b, 0x24fdd80123dce76b, 0x23bdbff822f84932, 0x220c4fd8217b46e0, 0x1dab491d1d974522, 0x1a59187111677856, 0x93227a600ca22c2], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf76a669bf453faac, 0xf1ecac54ea79612e, 0xe8dc9c9ee48b6e69, 0xda392d0ad5adf800]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 9
  | 6 => 32
  | 7 => 21
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x546c671
  | 5 => fw [0xec847544, 0xd06e8d70b170b900, 0x8cb434a56d6e1652, 0x52b8776f38871d6c, 0x1fb36adf01a1877c]
  | 6 => fw [0xfdeb6284f3441535, 0xeb5b74a1e4474e7f, 0xdcade742d4b873c2, 0xcc15807fc360e670, 0xbb2dbb61b235b73e, 0xaa3ada88a1cd4f1a, 0x9a0a4696911cdb21, 0x88394dcb806fc0ad, 0x7827e8c16f368332, 0x681399fc5f8a1b61, 0x586321325253683d, 0x4a4fee7341fc5971, 0x38e6cadd2ff8b9ea, 0x283501c720b81a5d, 0x185d0d600f686bd8, 0x7a067cc0017c0bb]
  | 7 => fw [0xf0ec5997, 0xe4ee70ccda392d0a, 0xcda19eb2c2196d6a, 0xb7b8082bae5360a4, 0xa4f00acc963370f8, 0x88f31d887c2055bf, 0x6ef6558d621c9926, 0x5424147a4800a41a, 0x3c24efff2fe84930, 0x23dce76b16e5329d, 0xa2a74be00727a9e]
  | 8 => 0xd5adf80000ca22c2
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x69231005923, 0x1003e221005f2510, 0x137203003e242004, 0xa04004721300ad2, 0x50086331003b223, 0x2a223010921300, 0x6e33201962030047, 0x2150154232002431, 0x3004721400b02140, 0xaf2520112215004, 0xa0201092150040a, 0x30169213001f223, 0x40a01001122101, 0x3b21300072210079, 0x2050034214007c33, 0x1003421500422210, 0x1230001e212002, 0xe2050057203013b2, 0x1400632210018331]]
def PTl5 : List ℕ := [fw [0x9d231012033002, 0x3a22402362240065, 0x2150095231009422, 0x500cb31400582140, 0x6a332004822000b, 0x4a13008321500812, 0x3500b721600ab232, 0x4a221009130501, 0x2735100402350066, 0x2260065216028b23, 0x200b400000582150, 0x65a2120042203029, 0xb2500049231000b2, 0x2100462250083216, 0x313224004222101, 0xe221503b7260006c, 0x23201c8225006e20, 0x6016232501492160, 0x17e2320056216003, 0xe2130362230004f2, 0x13023b260033a321, 0x13e205003521300, 0x343500236223001e, 0x232002b214001a21, 0x602c4221020d2600, 0xa2260485214008, 0x7321026e22401952, 0x2606e830401fa260], fw [0x16a216019321601, 0xdc260027932502d8, 0x3500286216016532, 0x1043923201442210, 0x39d223017723204a, 0xc260074821201552, 0x1501302160433331, 0x63e260009c34101, 0x4f23101232150236, 0x2250158206014622, 0x1015e223014c2060, 0x247205036b250015, 0x521401f8b0100c72, 0x2402bb2060448260, 0x3c1223017123201, 0x2e21300b7214002b, 0x21300e2232011222, 0x1012423206c7b050, 0x28721600a521400d, 0x123600c722506322, 0x6000b4b0500c0225, 0xf922100f822600, 0xb921500b8221032b, 0x22300b622100b421, 0x5008321400d3a050, 0x16833100a6226016, 0x233000a521500d3a, 0x53011923200d3205], fw [0x1f8620021e22500, 0xf8223021d23106fe, 0x2040218232024d20, 0x600d3a5102872140, 0x74216006f231024, 0x222600e021301dc2, 0x21006b216022aa24, 0x1c4214022921302, 0x2432101e93320064, 0x26101b5215021c20, 0x5014f23000402360, 0xb72130282331000, 0x723201d522602793, 0x3001f8a240108214, 0x28215019321401, 0xc2236018c214022b, 0x213006e205003126, 0x2008e23200592320, 0x74a20203f925001e, 0x2160031212019c2, 0x260197226016a215, 0x193215006b21401, 0x8c21501c421606c7, 0xa2501f5341044822, 0x1005621303c12600, 0x176236004f214032, 0xb224001821000933, 0x4016e232000c210], fw [0x16721601c365104, 0xa3216019e33202bc, 0x2150535261024720, 0x301b521302e12150, 0x2d8330052526202d, 0xe2160182215034f2, 0x3202d12150343361, 0x2cf21602be21302, 0xbc216011022302b2, 0x226010421502a622, 0x6053522102d83040, 0x2a223202a021604f, 0x1262008a33200d42, 0x32014e2100012203, 0x2d4206009330300, 0x5934302c720604a3, 0x215013622402cb23, 0x6030623203433010, 0xd622300c7226025, 0xe226011e23200873, 0x30024b2250243226, 0x7926001aa21600, 0x26221004d230011c, 0x2130044210009b22, 0x5049622301342140, 0x36122101c3a51048, 0xe2600121b5202662, 0x13004322100c6260], fw [0x3d2213024322300, 0xa932302d7b5300d3, 0xa0303b9215006931, 0x603e32310527b050, 0x269215050e33003c, 0xf215024720402533, 0x14007a3230121a02, 0x15332020622302, 0x12230288260025d, 0x22001f621600d3a5, 0x4006931503d42130, 0x1112150155216039, 0x2235011b22101d62, 0x2300b4a140343331, 0x1d021503b2a2305, 0x25221034a213037f, 0x213029622002d832, 0x1001220603473210, 0x36023601c4262016, 0xa203035821600b4a, 0x1503fa331019c223, 0x34b204010821601, 0x93213019121601f2, 0x651018c21600d360, 0x5008734003392310, 0x1d2200286214032, 0x1225035e23201882, 0x23018522306fe205], fw [0x343351028721505, 0x4f232054d21303bc, 0x22100d3a52028621, 0x3024b223031f3050, 0x527a2303bc204042, 0x6326018422100652, 0x230421a300364261, 0x3b921300d122100, 0x7343006f22001f8, 0xa2502b521500d3a0, 0x4010221604323600, 0x31622303e624004d, 0x7230042c20601342, 0x15046321502bb204, 0x4592150307a1202, 0xbd232044e21502dc, 0x2130352213072b21, 0x401ed22504692130, 0x1502060087350062, 0x721202b4216045f2, 0x310423215044e216, 0xda213025a22003, 0xac21301f3215009c, 0x33200ca20302bb20, 0x50423216030eb530, 0x3c325000fc206025, 0xc21602f123200cb3, 0x3200693320286215], fw [0x272332062724300, 0xde22105b220604cf, 0x21300a321300d521, 0x4006726100772160, 0xca20500c823403d, 0x720500c022100542, 0x5200522510093321, 0x550203044421300, 0x4e26100a72230307, 0xa150071213017632, 0x12a21200442160, 0x3f520302a9203003, 0x620303d121200942, 0x24008c22103df260, 0x4e221059f21300, 0x74214006b215040a, 0x2300065214005b22, 0x10058213061d2160, 0x393b050571225004, 0x421400ca206006b2, 0x1000ab2150040234, 0x52621503c022303, 0xb9216034b2050401, 0x225056420605dd21, 0x5000e23200402300, 0x4a520502c8260006, 0xe20401e722601e42, 0x2602032260564205], fw [0x18262054721601, 0x4a23205b9b5301b5, 0x21406fe20605b426, 0x143252026f3120, 0xc8232014921400c, 0xa20403b021401172, 0x51002e240028e350, 0x36220500b121601, 0x91214007721504b3, 0x25003ab203011723, 0x200a7221006f2250, 0x2692130611204051, 0x8260000733200ff2, 0x5000ec21000ec261, 0x167214062cb0400, 0xe6223022f33200e3, 0x252007821000ee22, 0x500d925200362040, 0xd526300c9260058, 0xf21200d3a0200572, 0x1004932300307a14, 0x16f216007721403, 0x93a24029b3130182, 0x21400a3263055921, 0x200d521300fb2340, 0x321220031f304042, 0x6325003d23200442, 0x15026a3320393a25], fw [0x27d22102, 0x4a21306112050149, 0x2150143221024021, 0x5003223001202210, 0x5b220301db215002, 0x321014624001472, 0x2600dfa520008321, 0x9330501be70105, 0x39230019f2600208, 0x2130205215026921, 0x4006f22604242030, 0x307a130112240034, 0xb206002b21601472, 0x2400afa520184262, 0x6e203022430603, 0x1f30600ca22100fb, 0x23205d021301e521, 0x4038431300bf3300, 0x6ae36001d921504b, 0x12120116331062ca, 0x5100362050566213]]
def PTl6 : List ℕ := [fw [0x3465100d032004, 0x19216002922102bb, 0x330003f350002500, 0x24b34000b7a530, 0xf67120001a24010, 0x122100a5216020eb, 0x610328a2400c4206, 0xa23100cd32501, 0x5f614010a21501b6, 0x2210108215001d00, 0x298a21010b3210, 0x228b20009e370020, 0xf304019d22500c92, 0x12001a00003dc350, 0x233205000a22602, 0xee304021a350017c, 0x20402ac220035233, 0xf661501732160, 0x1300002d4320023, 0xfa6100e4a1403803, 0x13001000003cf204, 0x1a6214038821600, 0xa0a5200f26250132, 0x20502a434304df24, 0x3dc34001562700, 0x1e3207007920501c, 0x7207000100003223, 0x400dd20504df230], fw [0x30d321006836100, 0x1f20400f32030017, 0x236001522601d330, 0x40328a6000452170, 0x37243044b204035, 0x6a24016620504b52, 0x40034a6203c4205, 0x19c2700070b6100, 0xda33001613300350, 0xa150007236000624, 0x70173214019c2240, 0x1d1321026ca1300f, 0x13320061203002d3, 0x21022a3300025a64, 0xe1305020937001, 0xce20601d6321009b, 0x2070042000018c27, 0x1521004656160, 0x334a60001aa24007, 0x62050049362012d2, 0x4301b936000c8a53, 0x25a60002720403, 0x5675001073040005, 0x2100132207019620, 0x702c13430013a630, 0x2562230010a61001, 0x922700c224002e92, 0x7022d2500350a23], fw [0x70614008700002, 0xba21202e03210400, 0x207007720503f3a1, 0x603d02040065a210, 0x3d020501df20700f, 0x626002a622400622, 0x2000192210043236, 0x41215006721700, 0xab20200be20301c3, 0x2630226330001522, 0x501c2261003b2320, 0x3ce2070034a6100f, 0xf3160299a13047b3, 0x600298a2500d1204, 0x1bc260022b33203, 0xad20501bb2630237, 0x23200f5203029221, 0x4002032003ea3040, 0x9e3400196204041, 0xf232007061200c42, 0x400706100404350, 0x3e21000fb21600, 0xf820400c32070007, 0x321001e246021922, 0x101ba20704a9e020, 0x28322402cca12004, 0x2a230041a1301322, 0x6005120401f3207], fw [0x502b4100a900004, 0x7735000883210057, 0x216009b205009c20, 0x602db2320099a500, 0x331330008b21301c, 0x34003f3a1403f0a, 0x2101ee262047b350, 0x3eca21004d23204, 0x4320600cc6120008, 0x210022f312006b23, 0x9720504773400, 0xc12050087a63009, 0x8360024f32101882, 0x16009a00003e3a25, 0x41214007a20603, 0xdea1500990000013, 0xa60009aa0202b120, 0x4024620602252120, 0x28422702b8a13008, 0x21704a9b040123a, 0x6300f2b600043321, 0x1ba204023420402, 0xde206007c304007c, 0x23701c4f1004adb5, 0x5721702562240, 0x3f0b5003b2305001, 0xa5000512360070a, 0x630263221007a205], fw [0x2a6225008d31303, 0x62210087a600334, 0xa620087a50015fa2, 0x3020225004bb2040, 0xb9213003d210009, 0x4242021326200a9a, 0x6300523600141270, 0x3f0a2400a7a2402, 0xe61403fd20403ec, 0xa240102340001b30, 0x2030a20701ca3210, 0x8d21601f3206029, 0x2215043ba16002b3, 0x5200a72210202221, 0x20826200a621700, 0x8521603e3a2401d5, 0x24002c9204021621, 0x7019c22502022630, 0x8122603dea14002, 0x1320009aa62011cb, 0x6002f0a1202a7227, 0x99a6301d9a0102, 0x83225009c2210005, 0x3100265230017c20, 0x6007a2260145a510, 0x2ee3060363340031, 0xca21028122700792, 0x12008520401df205], fw [0x129350024126302, 0x6d20302c52060528, 0x304041120600d122, 0x100d021400ef2170, 0x1d1224011766004f, 0x520301d634000153, 0x302162140235262, 0xae213010a21602, 0xf3305010821600d8, 0x22100a9a6101a2a6, 0x100203250350a130, 0x22d22104a9e04043, 0xba14008d215026e2, 0x3402c920700b2204, 0x3e7206042520602, 0xee307030a2050053, 0x21400c320500bc21, 0xb330600cd3200, 0x2cd2210245a16053, 0x4204020ca0201662, 0x4025d3400502b52, 0x140b51020e62102, 0xa92120500b050305, 0x206041e21201efa1, 0x60170a61007e2320, 0x13cb60028b33002e, 0x9203007620400b7a, 0x61025a2120052350], fw [0x47520300f222502, 0x65262014a2200070, 0x712012933003dd20, 0x60208221000a2250, 0xe923603fe207022, 0x7206010da6201572, 0x1200ae2020039203, 0x25b13025b26302, 0x6d2070164360017c, 0x20700de213005233, 0x25527202522620, 0x1f32040455204025, 0x25100d8226034f2, 0x4024f263013f321, 0x1db5200d524702, 0xb721202572250154, 0x221006a303001ab1, 0x3011c61602572240, 0xae21200ad23204c, 0x420300cca1201833, 0x300381a130420204, 0x43ba13002031303, 0xb920600f2a2300d6, 0x206010d00000de20, 0x601fb243031ca250, 0x1dba6000e324302b, 0x1207015e20700b0a, 0x16019b2210014204], fw [0x9b2040140a6300, 0xfd23202972060162, 0x361003e314032e22, 0x7029926203973300, 0x13ca340294263001, 0xb3030245a1300f62, 0x14017321501b6207, 0x11421201f120400, 0x532320001b030429, 0x207005c210013423, 0x7010c226010a2320, 0x3313500356a26010, 0x8232005c214027c2, 0x630123a24009aa60, 0x1f302030820702, 0x8f20604622030045, 0x21302842250350a1, 0x6001f221021c2070, 0x284224043db6000c, 0x7304014062500d82, 0x25012433003b3a13, 0x35b304026327001, 0x3c6160202230011c, 0xa340042b6102b934, 0x300ce232007a2040, 0x3e92030032212011, 0x7a2300f62150356b, 0x60005833002a2360], fw [0x32204053e30501, 0x5e20503c9b500488, 0xb500035232007820, 0x400de20703082050, 0x332320032213000, 0x6310015fa6400123, 0x103762060141216, 0x16523700c320400, 0x942050070a60020e, 0xa2302b826204b520, 0x6013f23602f52130, 0x20ba63032d22404a, 0x9e50022861200e13, 0x40134321015e204, 0xda352032724301, 0x9620500a9715005b, 0x21004c72060390a2, 0x6018821703163430, 0x12f21503f3a1203e, 0xca230245a1400de2, 0x4017a351014c237, 0x10c225015f00004, 0x65b500145a6300a9, 0x101021b204017b22, 0x703e3a21030a2060, 0x2a72250381a16000, 0xb243017323202422, 0x502a722403dea12], fw [0x2e125101fc36000, 0x772400239a630222, 0x30300d8220032423, 0x4004937205072040, 0x2df26200b0b62037, 0x222501be351011b3, 0x4100192010058320, 0x1b1616039522700, 0xb520402da2720411, 0x207045e31400b0a1, 0x500a7b6301073600, 0x30820604ed20702b, 0xe205041420401953, 0x400b43210141215, 0x21b20602f124202, 0xc3262010c210035c, 0x22600cd32604ed20, 0x600a0b42009fb630, 0x34b243015164002c, 0xf263015823701ba2, 0x501ce205018b205, 0xfb21403c420700, 0x70b05014e23102c3, 0x2430045216008520, 0x501ca36001413120, 0x16a3200170a23001, 0x3b50025722601e13, 0x2101b520403b3a15], fw [0x2c0221042020700, 0x802160001a2100a9, 0x7140029201020133, 0x6837101aa2400, 0x130220019623101b, 0x1a2300d620502703, 0x240394225031a242, 0xff31500d920502, 0xfe27200a6232012b, 0x214012a22401a032, 0x1007921304f62050, 0x3262240314370003, 0x4a6002f72510473a, 0x301b620500a9a60, 0xe4b02001e32100, 0xa7621018823200c8, 0xb23021a370009f22, 0x101e32050245a620, 0xcd343004935203f, 0xa2501a620403eca, 0x2502c92060056210, 0x1df206004720402, 0x5e25002e424302e3, 0x2320300203035d34, 0x302ccb0202e92730, 0x2e6272017f312028, 0x4226036220400203, 0x24017b24300b7b23], fw [0x1c4e020001a2600, 0x5234004432040137, 0x340017c205013735, 0x79203029c3250, 0x1dba230425207009, 0xd22102d324300e4b, 0x3027821603cc226, 0x1d9a630025a6203, 0x4822501223160214, 0x3500330242030b25, 0x5032100802320, 0x4c2210473a23016, 0x6207006720500ff3, 0x32001da1603f2204, 0x1a2a02053da6001, 0x4e321001aa2601d8, 0x36000de212003220, 0x704a9e0301a12150, 0xbc31301a331201a, 0xe306005122100683, 0x510013a62019b220, 0x10a6501b620600, 0xb922501e43620260, 0x204037b221004d21, 0x1e530400a9b050, 0x1c720502be203009, 0x724003d3b5005233, 0x6000b230103c4206], fw [0xe3212024b36000, 0x34a6404a91000068, 0x331010735003ad20, 0x70123b53007d3500, 0x2332040001a25026, 0xa20402bd325014a2, 0x3000a961501f2a24, 0x32206037a22501, 0x77224040020600bb, 0x21301a3302001da1, 0x4041420701c44020, 0x1793010122332007, 0x132102b0204007e2, 0x1003f93300216232, 0x1c4e15014e33002, 0x5d33000ef2160420, 0x20601cd3210013a6, 0x40245a120010a640, 0x32e2240041a16004, 0x933200f666004112, 0x502e233002e0305, 0x4a020401a121400, 0xdf312027d32100ae, 0x2040016340026522, 0x103b7312020e2210, 0x21621500a523200f, 0xb232007822100752, 0x21027aa630034a65], fw [0x87a650228a3400, 0x3b20400c222100b3, 0x31201d834000a330, 0x20093321037e2730, 0x21f203031f212036, 0xea0304bb20600ad2, 0x100034a63031e243, 0x253312012435004, 0x4b25003742630145, 0xb41003220500e522, 0x10473a26036d2510, 0x20a2040025a65032, 0x8a01009f725020e7, 0x1303052070291204, 0x1ce20703a520601, 0xa33030311232017f, 0x330001da13002c31, 0x20070a6100f12700, 0x15fa6000d8227001, 0xaa25011c6310042a, 0x2500d6213021b205, 0x3b62150041a1503, 0x31340040434004a9, 0xf50020ba24008620, 0x5005c23202012130, 0xc42050053216006, 0x5a26034d2720013a, 0x6100a12040010a63], fw [0x67207023122600, 0x1f20501c4f140251, 0x36004c020700a7a2, 0x10087a61003e3040, 0x65a2401b6204014, 0x5b52000210003a72, 0x6201473010140a03, 0x18020403a427203, 0x3f22100a0a650236, 0x321051f2070170b5, 0x1007820202212160, 0x9422100a6313019, 0xd212002133000063, 0x5024620304c7203, 0xd6207039261400, 0xc1206035b350026d, 0x20503cb312042a34, 0x3032c21202ec2210, 0x10c2270070a65008, 0x62210117260040f2, 0x40363350039e312, 0x39522401bd21003, 0x7225001002320201, 0x32003952230065a2, 0x50390b600042a240, 0x45f3500041a14015, 0x1b23053e30400792, 0x601e43720367252], fw [0x39212015d27001, 0x77225002a2020196, 0x2210037212018631, 0x20070714051c2060, 0xa9a65000d321026, 0x7216026a21200e83, 0x4017d3130231225, 0xcca16024220600, 0x9fa0302e420203b2, 0x3040087a64009f62, 0x103d926100ff3140, 0x6306007920403b, 0xc25203ad20601922, 0x1300ae2030363330, 0x1f2b03037820400, 0x2c33004f62060167, 0x3140038305026721, 0x50259a1301c4f020, 0x4b520703a1214029, 0xc320010d6150254a, 0x2400b7a6502a3312, 0x10da6102fc21200, 0x2d330005d330028f, 0x20503bc243047120, 0x500f32040070a640, 0xafa650058312012, 0x936001acb400184b, 0x130015313032e225], fw [0x1c4f54007436001, 0xa161603952250443, 0x2050414205017621, 0x7021232102562150, 0xafa63009f62300a, 0xa60002b34301c4e, 0x5300a9a6400cca15, 0x1a2001a323200, 0xa7a25027031201f1, 0x2050001a2301d520, 0x5041527203b62050, 0x270217001b313028, 0x532100f6a1602332, 0x301c4b520368240, 0x3830604a020700, 0xa0a6302472160122, 0x31500b0a14019b22, 0x60347320001b3120, 0x2272040129340009, 0xaa63048d24300f82, 0x502be206029e205, 0x3125001f620501, 0x982160490214005d, 0x3040006321052c35, 0x1ca350027aa240, 0xb0a0201c931200b, 0x7b410257217014b2, 0x26025621600afa64], fw [0x32230502caa6201, 0x103120419232010d, 0xa640245a1500a0a6, 0x103dba0300523700, 0x2422003ea305032, 0xf221010932101a12, 0x160042a210414206, 0xa1207006720301, 0xd33140108214019c, 0x23103722210123a2, 0x60448204053e3060, 0x358204032230600d, 0xc33000f6a1500cca, 0x1403cf20602ae312, 0x3ad20404c720404, 0x4e205016235104a0, 0x20503cf20700f2a2, 0x5004930204512320, 0x41e262019221601c, 0xf61600d410102513, 0x400025a6301c4f15, 0x2902160117a2600, 0x5d305031433001e9, 0x207007c321003832, 0x104ee203001da120, 0x22430401f6206001, 0xaa2302b1205041e2, 0x4302c835100b7a64], fw [0x21e2130117a2401, 0x6b312016233101c4, 0x5040278214001da1, 0x5021033003f22050, 0x1aa21010d740007, 0x920704a950001ce2, 0x40151a65053e307, 0x10da630013a6500, 0x10a620065b0301c4, 0xf3201e8615022430, 0x501e32040065a230, 0x5d31201c4f43012, 0x3a2104622730392a, 0x23012437002d6215, 0x7b332022631201, 0x373300094206002f, 0x22100b2205020321, 0x203b1324040b2130, 0xc120702db217030, 0xa20400f275001c4f, 0x52020cb5200f6a14, 0x8520601e531401, 0x17a250209350048a, 0x2240471207024220, 0x700f2a2401593210, 0x1e861601d9a03009, 0xf102030820400b12, 0x7036c350028a362], fw [0x14221013c75002, 0xea0301e43120389, 0x32001aca60006720, 0x601d130501ae3210, 0x8b2040230204001, 0xb304005e21302b72, 0x4003d321000b221, 0x42a32000f130101, 0xc450504d03300184, 0xa620420205004161, 0x30151a64026ca020, 0x13535000bc304004, 0x2a26006834101b03, 0x4018c3430302313, 0x49626200c8a6004, 0x20401fb212024b, 0x35001e82150239b5, 0x301b52120392b030, 0x3cf205029e20704d, 0xf2500053210042b2, 0x2000b52050267214, 0x170a26002e34004, 0x872620314360017a, 0x331029031202c024, 0x30010a600025a610, 0x49b230015fa6200e, 0x62210328660047c2, 0x63011ca35041a321], fw [0x4d723200c8a6302, 0xd2330044e2060221, 0x217032f22603be36, 0x9f625022d2040, 0xf2a10002720504b, 0xa6600185a1501aca, 0x6501c450300d6204, 0x184a65003521701, 0x4633001c4105009f, 0xa6200b7a63003321, 0x70070a6204ba2600, 0x23fa600076207010, 0xa217007b30401373, 0x70000a2240108217, 0x227205007071302, 0x5621302cd20401e4, 0x302029e20601a2b1, 0x402aa3240259b520, 0x32f22500a7a23040, 0x43300254b6301243, 0x4001e43520209340, 0x34e216007061301, 0x7b22502323120230, 0x22100bf321000c32, 0x102472140117a600, 0x1d8350015fa61009, 0xf72402f3304021e2, 0x24021c2050177227], fw [0x2b32002d621402, 0xc130203b022101b1, 0x7500214370034132, 0x1044e207008b2030, 0x9c203036ea21009, 0xaa640214340011ca, 0x3003be3210099a62, 0x7010101dba2603, 0xa12320298b5103bf, 0x20401aca63040436, 0x13f36001c4f530, 0xe4a62049d33004a, 0x9f5200c420703dc3, 0x600185a140237216, 0x50520603f220701, 0xa1a23021c2040404, 0x37003a121501a2a6, 0x5003722600182300, 0x12820701a1a15027, 0x823200e4a600087a, 0x620096304002d331, 0x3a5205021a36003, 0xf2206004332004a9, 0x404027ab5301c4f4, 0x202b471601bfa210, 0x170a24009e35001f, 0x6204051f20502bd3, 0x2003a633001e3206], fw [0x3b730404c020600, 0xcca13009fb01020b, 0xa2604f6204035021, 0x503e023203e72050, 0x3e7207028121202a, 0xd30300c8a6202b47, 0x120130250025a202, 0x99a60001920403, 0x7d2040140a610151, 0xb2103e0214033924, 0x4530104a02060, 0x13ca300392a6400b, 0x7a6200b922401ada, 0x1402e521401aca62, 0x1f2a26050d27001, 0x7220400812200257, 0x21300c8640005731, 0x300afa6102996160, 0x1732170015224030, 0x32120053217032f2, 0x2001c4a1200a9a62, 0x1a2a6400a7a2601, 0xa1a140500b51011b, 0x332023da0403b623, 0x201c4e430254a030, 0x1bfa2501c410000f, 0x2616006034301463, 0x210247217047b330], fw [0x1c4e12028a37200, 0xd26203e720401ba, 0x203003d223009c20, 0x4006c32100213210, 0x1f6207040d621001, 0x9206040d62000272, 0x7029e2120145a61, 0xbb227051f20600, 0x9fb0200052620041, 0xb020059231022d20, 0x202db21400b7a600, 0x3d3a63000b225005, 0x72340057215017a3, 0x100de202009fb62, 0x4c720700c920200, 0x2722100ef2140085, 0x203004831301c933, 0x25135000452030, 0xf930300f320500a, 0x521703c9a6100322, 0x3018e36001f2a21, 0xdf343009e31002, 0x8421301cd3300045, 0x21401f3205047b34, 0x41213009d2070, 0x3b0232003b21401c, 0xfa140123a23002c3, 0x200e4a6102ad313], fw [0x42520501dbb5001, 0xa2b1300f2720008d, 0x21401cc312026721, 0x7047b37004102250, 0x4112040123a25047, 0x7360004d216020bb, 0x3020ea060183340, 0x3d27303a520700, 0x5e203040d2210170, 0xa2101df204008c32, 0x10045206040da630, 0x11ca360351320021, 0xa330007322101a2a, 0x60015fa63007a221, 0x260205003321400, 0x2727103faa2101d1, 0x30405233300025a0, 0x10398212023fa620, 0x28a3420247313006, 0xf2430220224026e3, 0x15035071302d8210, 0xb2200239a2601, 0xc410302d7314001c, 0x2620151a63031025, 0x1f2a2500433300, 0x2a721301f120701c, 0x4e420331360021e2, 0x2604333210070702], fw [0x107321007421200, 0xb12130400213023f, 0xa640151a62029531, 0x3015d221037a2120, 0x28823203af214001, 0x9207008520700452, 0x401a2a620420213, 0x17a34101a1a1302, 0x7aa26041f216028a, 0x332041d21601bb32, 0x1013a20300ae2050, 0x4722040368230002, 0xa2210145a6400d03, 0x43030520500a3214, 0xef215021433003, 0x6f2300162341004e, 0x2210140a6501ff24, 0x9b22101c4f130, 0xe3226012e203013, 0xca3602caa6001002, 0x1700a3312044e204, 0x1c4e14020936003, 0xc4204023fa650348, 0x2120185a12000010, 0x10184a6301e92060, 0x1c45010019205025, 0x9a16047120600ae2, 0x702e620501c7206], fw [0x32202015420602, 0xc920301e920401d4, 0xa12020ea05004d21, 0x700f822100672040, 0x23da0500c1203007, 0xf252036eb6300d32, 0x24009fa02004b301, 0x1c4500035010102, 0x59a1400d621201cf, 0xa130092262016532, 0x1052334000cd2450, 0x49c330004520704c, 0x205003a2210170a, 0x2504712040350213, 0x70615045623101, 0xbfa23003b210007f, 0x24304baa60050520, 0x50082262026ca160, 0xb226015fa65011, 0x33210298a26029e2, 0x4004161400fb217, 0x4c136000e136002, 0x9722100c322100ab, 0x312000a22001ada1, 0x2007320601c82500, 0x4d21404ed205007, 0x62620140a6004bb2, 0x50020210034a224], fw [0x1d130604a9f0402, 0x3d206022720701f2, 0xa23004d215020823, 0x1532100a12050, 0x11032002cca1601a, 0x1a1604c72050184a, 0x60008133001b1b60, 0x3a522100bb22400, 0x70210023c30402b4, 0x713024620701e8a1, 0x3035061600452050, 0x3a933000c120402d, 0x621601c410200b0a, 0x1200f734303bf221, 0x1be331013822100, 0xcc212009f62404f6, 0x2070041615007e21, 0x50198214005a2430, 0x298a240314340013, 0x736001c4104007b3, 0x50044f3400035215, 0x332150140a0401, 0xf1206026ca1502ee, 0x305035e304022022, 0x7030520403282600, 0x2243600035210005, 0x723201d9a6101c44, 0x101e63300184a61], fw [0x3b3616009830403, 0xce221004a21201ac, 0xa3203ad221007620, 0x602cca1505342500, 0x2032601cfa15015, 0x1a6001ca34000a43, 0x4001c4f50027bb52, 0x122234020933000, 0x7622103502160167, 0x332001da62026d20, 0x4009835004102230, 0x44320704b520504a, 0x9f02035061301273, 0x21036c36000dd206, 0xb227013f33001, 0xbfa26038161600cc, 0x26200ae20602f0a1, 0x40156343035c2120, 0x36c3040094240040, 0xda60015a312007e2, 0x170299a150298a23, 0xde2050041a6202, 0xb4a0303fb20203a0, 0x21402e5216016620, 0x601ada1501aca640, 0x1c4f12007071500a, 0x120602e030400963, 0x500001a1300f6702], fw [0x18d343032331303, 0xfc22102b47150152, 0x212016b33000dd20, 0x400b0a13019b2250, 0x42100425204011, 0xc72001d9a60024a3, 0x32050520402cca14, 0x1cd320005923003, 0xfab5301e8a150198, 0x21500b130100ca34, 0x21b20700ad2170, 0x16432101e7204011, 0x330005321500142, 0x50022e330034d350, 0x1c450202e920500, 0x9e33003812160035, 0x2160033216011e21, 0x200f320701822120, 0x20e615004a202004, 0x2a0101d130702462, 0x40168321038d340, 0x2e620300b061500, 0x7e216013220404fd, 0x232034d37001c720, 0x401d9a6503852700, 0x2c321201aa230019, 0xc227032923204a9f, 0x3052335001d4a15], fw [0x17d20301a621201, 0x5b242012a2520131, 0x203002720602b120, 0x6043ba60031ca240, 0xe830501e9205002, 0x33001d9a0400862, 0x4031435004df260, 0x12b2320259a1202, 0x7634303dea0200f6, 0x614021c206004c20, 0x401c320504272210, 0x12d26000bb225021, 0x7203037d21201aca, 0x3100dd207021a340, 0x4c020400ad21502, 0xbe204017e3210023, 0x210002d320001420, 0x10328a26020ea040, 0x11e27203a520404f, 0x334301c4f0304ed2, 0x40400205009aa61, 0x16720504bb20701, 0x5e2210065a630416, 0xb530246205051f20, 0x4011222100f32060, 0x19e2430176232005, 0xd320031ca2601243, 0x600400212023fa63], fw [0x2c9205, 0x59301009632102, 0xb1221050520700d9, 0x2030242204052b25, 0x328a250500b010, 0x552100402203038, 0x320300ce21600373, 0x40004f2100358205]]
def PTl7 : List ℕ := [fw [0x1e603003b60600, 0x6e6200274000025, 0x6070001000000cb6, 0x1001fe54000ca630, 0xba610005a04000, 0xf2210005a03003eb, 0x700035704002a101, 0x27f30000ea3000, 0x19624000aa610009, 0xa6300417030020f4, 0x14b500006f600, 0x8a020007306002, 0x5000013a200000a, 0x7200156140007a23, 0x40f40001ce3200, 0x2833000064020010, 0xa500005206001ff1, 0x4002ea71001c4040, 0xea400027e15004, 0x7f30003320300077, 0x50014a600009303, 0x26105003360500, 0x6e030027e420005, 0xa730004a13002e60, 0x50014621001ce030, 0x1ce64000fa21000, 0x1b10000271, 0x30004207000b710], fw [0x10a630034a0600, 0x12a60001fe500009, 0xa70001cf130015b7, 0x29705001ff630, 0x6f020027f63000, 0xfa610030f0300271, 0x60020e320006a50, 0x2ea760031a3000, 0xea62001fe63001c, 0x405002d610002ca6, 0x40028760000eb700, 0x33603003b206000, 0x97030002000002f1, 0x10017b60002ba75, 0x2aa640019b5000, 0x2a61003da040024, 0x6050001a74000770, 0x30022a310029a270, 0x4605001a603002, 0xb1000024a040028a, 0x400029714001fe32, 0x116210047f0200, 0x34a030030f60000d, 0xb210038b500028a1, 0x6000da230010a600, 0x1f4040002b21003, 0xeb30002961400242, 0x70027a150012b30], fw [0x90000013b6000, 0x14a63000ca210005, 0xa2400301060004a2, 0x40004601001d2050, 0xd6040003713000, 0x7000000fa600042b, 0x500043b210004221, 0x60000019b7000, 0x34a0400204040013, 0xa620030502000665, 0x3870300042060, 0x3a240005a05001, 0xf506001da60002d6, 0x300247050014221, 0x3227000410000, 0x50000004000001f, 0xf13000a321003530, 0x30009a500020f630, 0x47e50002c105001, 0xcf52000300000064, 0x1000aa300012a62, 0x2ba60002a10500, 0x2fa260020e630015, 0xb600011a40003e10, 0x6e5400153030, 0x3703003cb70001, 0x1a61000f6210006e, 0x200291010002a24], fw [0x7b03000f66000, 0x34a05000e0000024, 0xa0600047060027e5, 0x30027f40000da740, 0x6a60001db61001, 0x97040031b7000292, 0x13002db03003eb40, 0x4a07001ba6100, 0x31b60001aa23000a, 0x721000eb50001c40, 0x30002a6000357030, 0x30f050047f40000, 0xc221000ca7400282, 0x1300156050013a40, 0x19a63000ab7000, 0x27f13003ca40000a, 0xa730009a710020f4, 0x20018a720017a620, 0x9b70001ce62003, 0x27100008a730016a, 0x5100297070015a63, 0x86040034a0700, 0x7a740006a620015, 0x70300205060041b5, 0x353040001a500, 0xc000000b000000, 0xc7040020f130030f, 0x640006f540000a40], fw [0x29613002460700, 0x12a730020a620001, 0x6030027f62002040, 0x30019703003b1000, 0x43b60000c100001, 0xfe04001fe130030f, 0x140011a720040500, 0x1c1000013b3000, 0x1b530047e300010, 0x6400010a71004610, 0x37210027e620, 0xb7200020e52002, 0x410000252050007b, 0x60014604000ab40, 0x12000000fa7300, 0x13a60001fa620009, 0xb03000ea73000ab5, 0x1ea630030b020, 0x1f4030000b20000, 0xea70000260400100, 0xea20002fa31, 0x21605004370400, 0x2e221001ce130020, 0xe020025a030027e2, 0x25a0400196040, 0x27403001fe52000, 0xb500012b20001da, 0x630040f300005a06], fw [0x3a710030e6300, 0x772100047040025, 0xa730028740003872, 0x100401000024a710, 0x39a700019000002, 0x3a510046a0500017, 0x30017b300024205, 0x346050002b2000, 0x14a7100170000022, 0xa610027506001600, 0x15000001eb500, 0x1a706001fe03004, 0xe60000610000287, 0x70001fe620013a30, 0x462050027f1200, 0x30f0200136200013, 0xa73001d6040030e3, 0x2001c4060021a630, 0x2b63002e604003, 0xf04002e6210017a, 0x7000093400020e40, 0x30404002961600, 0x27404001ff040020, 0xe130030500001400, 0x271000028b500, 0x2d615003d204001, 0xba400011b6000130, 0xfa700040740], fw [0x4205002872000, 0x3b621000ab510006, 0xe120003b71000f10, 0x462100064050, 0x30f130002b70001, 0xbb600001604001da, 0x710027a600006e51, 0x77040006e5000, 0x321000102030034, 0x6040009100001e00, 0x27e3000204050, 0x2bb600037b50003, 0x405000362700073, 0x21001ca130020e64, 0x2f100001ba7300, 0x1aa740005b130004, 0xb73001d0000042b4, 0x4a060019a740, 0x297160030e05004, 0x27500027f200018a, 0x30017a710016610, 0x16a620020e6200, 0x15a740003b630030, 0xf63001f4050017b2, 0x25a070026a510, 0x3da500018207000, 0x730500101000000b, 0x300008706002fb51], fw [0x107030000a3000, 0x2ba6300296030001, 0xa760006400002aa5, 0x10000a7400111000, 0x10b600010603000, 0xaa50002970600252, 0x60043b700027e12, 0x5221000650400, 0x29a130023a60002c, 0xb4000210000014b6, 0x20a130012b400, 0x1a1000034606002, 0x8a720010b70002ba, 0x61001fe020043703, 0x20f64003c72000, 0x20f0200274020034, 0x203003eb50004235, 0x40e300000a760, 0x6e530030f52000, 0x2210002560600056, 0x21001ce060024604, 0x1fa130003b7000, 0x2b613002fa610021, 0x6040040e20001ea7, 0x10042100000f7050, 0x1aa030017a40001, 0xc2150006f1300061, 0x60022b500030506], fw [0x73040011a3000, 0x33210009a400001, 0xa710030e13003420, 0x4001e703001ba700, 0x27e640006501002, 0x97040013b500031b, 0x500006e60001cf04, 0x2a70003ca3000, 0x27040026a620015, 0xb0300291000026a6, 0x30a62002e7050, 0x2fa71003eb60000, 0x76050030403003cb, 0x600002a270025a24, 0x1a720024a2300, 0x34603000c7030035, 0xb7000051000027f6, 0x22a73000eb600, 0x46a070000a73002, 0x8a700006503002d6, 0x1300260000033100, 0x14a50004620700, 0x31b4000383210034, 0x2060011b400028a3, 0xfb3100246030, 0x187050021a74002, 0xea210000b700006f, 0x32002da730023000], fw [0x2a000001c10100, 0x76160006f120027, 0xa120034205003b60, 0x40024a07000aa760, 0x9a760017a30004, 0xf200028b400008a, 0x7000036100007a72, 0x3cb500007b0500, 0x27f640006a650030, 0xe62002db700003a7, 0x3100003ba070, 0xb500000fb41000, 0x6f510027f50000b1, 0x50017a20001ff02, 0x2610003cb4000, 0x3d10000182020006, 0xe430037b60002835, 0x9b500005a270, 0x4a210006406003, 0x4207000f60500065, 0x2000d6030006101, 0x6e140033a2300, 0x31a40003c2120037, 0xa600009740000eb2, 0x27210003a270, 0x17b70003b221003, 0x1a610002a2500047, 0x50006f420027405], fw [0x8a740030f6500, 0x7a75000fa760012, 0xa500003b60000da7, 0x50006a630041b700, 0xea760018206001, 0xf61600097210000a, 0x700006f040035b60, 0x2ea730021a6000, 0x28b60000ca75001f, 0x101002da24002fb4, 0x2ca610005a250, 0x4a250003613000, 0x9a75002ba7100065, 0x8a750029703, 0x2aa620007b7000, 0x27e400007a760013, 0xa500032a600006a6, 0x40024203002d7040, 0x7b210003a25000, 0x6e320029a240004a, 0x5001cf06000da72, 0x19b620000b6000, 0x18606002c0000039, 0x1000028a13002110, 0x1da050012a700, 0x2b0000030e65000, 0x5a260004a260039a, 0x3000ca76001a604], fw [0x2a23000fa7400, 0x2ca500033a740039, 0x604000b102000d72, 0x10012a7400061040, 0xa750038b21003, 0x2a620039606000ea, 0x740013a760024221, 0x16210030e6000, 0xc60500037040037, 0xb300011a740006f6, 0x400396050031a720, 0xfb71003ba05001, 0xa740010a030037a, 0x6100061020020e50, 0xfa410002b6000, 0x87040036a620021, 0xa70000fa75003200, 0x3b6050038b600, 0x3ba040003101003, 0x5a630001a730002a, 0x71001d6030012a76, 0x6f14000010000, 0x47f6000283600030, 0xa13003c3200012b7, 0x28730002fa230, 0x11a760002b61002, 0x1010010a76000aa, 0x740009a740034a73], fw [0x157050031a6000, 0x18a050006e04003c, 0xa120017a74001cf6, 0x30016a640003a610, 0x1a210027e50000, 0x9321002462100256, 0x40028a500013a74, 0x3ba730005a2300, 0x4a230002b500002, 0x100001ba600033a0, 0x3002d303001ba760, 0x1aa72003aa62000, 0x7b040003a2300076, 0x60003714000da50, 0xdb500001a7500, 0x19a7600242040018, 0xa070013a750017a7, 0x60016a6500021010, 0x15a760009b21003, 0x4100003cb20001a6, 0x60001a70003cb30, 0x39a230011a7300, 0x20e03000b1040002, 0x7140005705002b70, 0x3000db700038a230, 0x2d7060006f03004, 0x2b300014a76003da, 0x60000c6030021b61], fw [0x22b300006e6100, 0x19b600000a200002, 0x713001aa75000560, 0x50017b400012b500, 0x2d705000da73000, 0x6e42002fa30000c7, 0x140011a500001601, 0x2d100003b20700, 0x610300076040002, 0xa51001da75001910, 0x351000010b510, 0x34a240018a04001, 0x7a73000ea50000d7, 0x400296040035000, 0x16a63004660600, 0x15a75000ca730030, 0xe030006e65002710, 0x1002fb50000eb300, 0x1ca02000b740001, 0xba21002bb40000aa, 0x710009a73001ca15, 0x1eb600025a0500, 0x65060008a72001b, 0xa74003da61001ce4, 0x3001aa760007a730, 0x346070004604000, 0x2a260018704002e1, 0x36150014a74], fw [0x20f60001ce0200, 0x23210010a73000a, 0xb6000141000041b6, 0x157210003a600, 0x466070008a76002, 0x4606001fa1400336, 0x60007a710040f50, 0x24a05002bb6200, 0x1cf0500087030047, 0x500000ca70000261, 0x40001b500006a610, 0x3ea61001ff60000, 0xfa710016102001cf, 0x650046a06001da70, 0x86030037a7200, 0xea7200301000033, 0x6040030e020047e0, 0x2001da74003ca700, 0x216030005a21000, 0x4a270036a7300462, 0x60014a700004203, 0xb101000fb6000, 0x22a50000ab300041, 0x1000047e600035a7, 0x4003ba03001ea740, 0xb103002d703001, 0xf100000fb610010a, 0x21001ca140003a26], fw [0x1e1000003b2100, 0x1aa70001ff120013, 0xa72003b204001c50, 0x1f1030012a400, 0x10a40003aa73003, 0x5b5000283400038b, 0x7000081000025203, 0xeb40000460300, 0x1fe4200252040005, 0x6040030e040006f5, 0x3000ca510037b700, 0xb7500006105001, 0x870300242060031b, 0x300040e620046a03, 0xa100002837000, 0x47f500040e500005, 0x207001c105000f10, 0x10003b61000da760, 0x146030001602003, 0x9a7100462030012a, 0x720043721001cf15, 0xcb60001cf1200, 0x1c103000ca720038, 0xa710028216003920, 0x3003fa62000aa400, 0x17b500011a71001, 0xa704001ce4200161, 0x4000aa750009a72], fw [0x1b603004710000, 0x1ca12000ca600028, 0x3200010a42001ba7, 0x1001aa730040e140, 0x26030020104001, 0x9a7300466030012a, 0x75000c2050018a02, 0x12a300017a7200, 0x1eb400016a61003d, 0xa730015a730020f1, 0x400404000020f120, 0x40e400040f60001, 0x1a750020103002e6, 0x60039603002bb70, 0x33a700010a7500, 0x2ea70001a605002f, 0xb3000026130011a7, 0x22100003ca730, 0x3b205000fa72000, 0x1b7000011000014a, 0x730004703003ba21, 0x1cf030000b4000, 0x40b50002aa600022, 0xb40000ea750031b2, 0x20f5400042040, 0x3da03001ce04002, 0x8a60000da510013b, 0x40000b1060022b70], fw [0x19a75000122100, 0x29a030006e130028, 0xa200018a06001fe1, 0x60017a7500076030, 0x1cf020012b60001, 0x5a7200252070040f, 0x140005703000ea60, 0x1fe60001062100, 0x1f500001f501003e, 0xa73002ca60002971, 0x3000820200231030, 0x1ce16001fa12001, 0xc10200072230006f, 0x630009b10001ea73, 0x17a600035b0300, 0x1ce53003d6030038, 0x1000014a75001c10, 0x4000f60400275000, 0x42b600038b40000, 0xa500046604001c4, 0x13a71001da73, 0x96030014b7000, 0x20e6000161010020, 0xf0300077060025a0, 0x60009b60001ce050, 0x1c5010015615002, 0x5603001eb7000161, 0x300404050005606], fw [0x1fa15000c62100, 0xa600020f620001, 0xb600027b50004310, 0x1fe12000aa600, 0x1ea750042b70002, 0xe15001c50200157, 0x400076230020102, 0x2bb500006e5200, 0x3b2030012a20003d, 0xa700020e43000625, 0x2fb700021a730, 0x161050003705001, 0x1a210006f50001da, 0x7200416100005706, 0x20e160013b2000, 0x3ca500017a500015, 0x1000037b40003ba0, 0x6001ff6200205010, 0xfa31001fe15003, 0x5b040005204001ca, 0x16001f1020004a03, 0x3b607000520300, 0x1ba75001ce120028, 0xb20001aa71000361, 0x40020a1200064030, 0x10a410040a62000, 0xd321001f1040002a, 0x5000371000018603], fw [0x25605004332100, 0x46a04000b7600044, 0xa73000d703000650, 0x50026103001ff640, 0x1bb700028b70001, 0xb2210043a7400462, 0x40004a040023101, 0x1f1060006f6200, 0x470700153210005, 0x607002e6030001a6, 0x30023102001d6050, 0x1f5020005603002, 0xa1500064040047e, 0x400020e120005601, 0x7100001ba5000, 0x31a500042a730026, 0xa61000c604000460, 0x600086050010a700, 0x5a07000d100001, 0x4a21000f6030028b, 0x300025a23003ca60, 0x201000024a2100, 0x297150023a61000a, 0xb210015b210022b6, 0x1ff500013b700, 0x1a600022a71000, 0x6f5200036040031a, 0x700027e60000f703], fw [0x7a7000, 0x730300231050016, 0xa60001a2030027e1, 0x60003a7300112210, 0x46605001b621004, 0x1b40000ca0500036, 0x30027501003db62, 0x1cf14002875000, 0x19613001d1000009, 0xb400046a740026a6, 0x4000460700132200, 0x3d6040013a70001, 0x240002510000182, 0x3000db600025a26, 0x11b700024a2600, 0x23a640020f500002, 0xb710002a730022a7, 0x50011a60001da510, 0x201060010221000, 0x87050002703000ea, 0x1000052050043705, 0x3ca20000b73000, 0x2fb60000fb510031, 0xa20001ff03002050, 0x2000021000017040, 0x3b6030005704002, 0x61010021a72003d2, 0x30024a03000f260]]
def PTl8 : List ℕ := [fw [0x4010000e4000, 0xf3000005050000, 0xf6100004030000f5, 0x10000e510000e100, 0x4020000e42000, 0xf620000f5200001, 0x500005000000a64, 0xe600000f5000, 0xe6400001000000, 0xe3100001020000e6, 0x500005060000a600, 0x1030000f63000, 0xf6000001010000e, 0x200000f430000a62, 0xa630000e2100, 0xf410000a650000, 0xf200000f540000e3, 0x2000040600005010, 0x1040000e43000, 0xf31000050400005, 0x20000f100000f21, 0xf40000050300, 0xe520000f420000, 0x1060000e300000e4, 0x100004050000e540, 0xb400000f64000, 0xf650000e630000e, 0x620000f320000400], fw [0xa610, 0xf530000000000, 0x4040000e530000e, 0x500000e610000a50]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 87 (Sgen 87 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_36_7 : span (Z 4) 7 36 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_19 : span (Z 4) 19 24 = true := @span_join (Z 4) 12 24 7 h_4_24_12 h_4_36_7
theorem j_4_0_43 : span (Z 4) 43 0 = true := @span_join (Z 4) 24 0 19 j_4_0_24 j_4_24_19
theorem z_4 : span (Z 4) 43 0 = true := j_4_0_43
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
theorem h_5_552_7 : span (Z 5) 7 552 = true := by decide +kernel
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
theorem j_5_528_31 : span (Z 5) 31 528 = true := @span_join (Z 5) 24 528 7 j_5_528_24 h_5_552_7
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_384_96 : span (Z 5) 96 384 = true := @span_join (Z 5) 48 384 48 j_5_384_48 j_5_432_48
theorem j_5_480_79 : span (Z 5) 79 480 = true := @span_join (Z 5) 48 480 31 j_5_480_48 j_5_528_31
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_175 : span (Z 5) 175 384 = true := @span_join (Z 5) 96 384 79 j_5_384_96 j_5_480_79
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_0_559 : span (Z 5) 559 0 = true := @span_join (Z 5) 384 0 175 j_5_0_384 j_5_384_175
theorem z_5 : span (Z 5) 559 0 = true := j_5_0_559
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
theorem h_6_1992_9 : span (Z 6) 9 1992 = true := by decide +kernel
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
theorem j_6_1968_33 : span (Z 6) 33 1968 = true := @span_join (Z 6) 24 1968 9 j_6_1968_24 h_6_1992_9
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
theorem j_6_1920_81 : span (Z 6) 81 1920 = true := @span_join (Z 6) 48 1920 33 j_6_1920_48 j_6_1968_33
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
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_1536_384 : span (Z 6) 384 1536 = true := @span_join (Z 6) 192 1536 192 j_6_1536_192 j_6_1728_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_1536_465 : span (Z 6) 465 1536 = true := @span_join (Z 6) 384 1536 81 j_6_1536_384 j_6_1920_81
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_0_2001 : span (Z 6) 2001 0 = true := @span_join (Z 6) 1536 0 465 j_6_0_1536 j_6_1536_465
theorem z_6 : span (Z 6) 2001 0 = true := j_6_0_2001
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
theorem h_7_1332_11 : span (Z 7) 11 1332 = true := by decide +kernel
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
theorem j_7_1320_23 : span (Z 7) 23 1320 = true := @span_join (Z 7) 12 1320 11 h_7_1320_12 h_7_1332_11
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
theorem j_7_1296_47 : span (Z 7) 47 1296 = true := @span_join (Z 7) 24 1296 23 j_7_1296_24 j_7_1320_23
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
theorem j_7_1248_95 : span (Z 7) 95 1248 = true := @span_join (Z 7) 48 1248 47 j_7_1248_48 j_7_1296_47
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_192 : span (Z 7) 192 960 = true := @span_join (Z 7) 96 960 96 j_7_960_96 j_7_1056_96
theorem j_7_1152_191 : span (Z 7) 191 1152 = true := @span_join (Z 7) 96 1152 95 j_7_1152_96 j_7_1248_95
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_384 : span (Z 7) 384 768 = true := @span_join (Z 7) 192 768 192 j_7_768_192 j_7_960_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_575 : span (Z 7) 575 768 = true := @span_join (Z 7) 384 768 191 j_7_768_384 j_7_1152_191
theorem j_7_0_1343 : span (Z 7) 1343 0 = true := @span_join (Z 7) 768 0 575 j_7_0_768 j_7_768_575
theorem z_7 : span (Z 7) 1343 0 = true := j_7_0_1343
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
  refine prove_base 7 87 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (98 : ℕ).testBit i.val, fun i => (99 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_107709__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_107709__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281893531430407389036816703646859264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281893531430407389036816703646859264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107709__k10.upper, PEqualNP.Outside.V_meta_107709__k10.lower⟩
