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
namespace PEqualNP.Outside.V_meta_108925__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffffffffff80000) 64) 0xff00cc00f0000000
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
def rowsT : List ℕ := [82, 40, 24, 20, 12, 10, 19, 41, 25, 21, 13, 11, 20, 44, 26, 22, 14, 14, 21, 45, 27, 23, 15, 15, 22, 81, 80, 34, 40, 24, 23, 81, 35, 41, 25, 24, 82, 38, 44, 26, 25, 39, 45, 27, 26, 48, 67, 64, 27, 49, 68, 65, 32, 50, 69, 66, 33, 51, 70, 67, 34, 52, 71, 68, 35, 53, 72, 69, 36, 54, 73, 70, 37, 55, 74, 71, 38, 80, 75, 72, 39, 81, 76, 73, 40, 82, 77, 74, 41, 78, 75, 44, 79, 76, 45, 77, 48, 78, 49, 79, 83, 42, 28, 28, 28, 42, 83, 43, 29, 29, 29, 43, 84, 46, 30, 30, 30, 46, 85, 47, 31, 31, 31, 47, 86, 83, 84, 42, 56, 56, 87, 85, 43, 57, 57, 88, 86, 46, 60, 58, 89, 47, 61, 59, 90, 56, 83, 96, 91, 57, 84, 97, 96, 58, 85, 98, 97, 59, 86, 99, 98, 60, 87, 100, 99, 61, 88, 101, 100, 62, 89, 102, 101, 63, 90, 103, 102, 88, 91, 104, 103, 89, 92, 105, 104, 90, 93, 106, 105, 94, 107, 108, 95, 108, 109, 109, 112, 110, 113, 111]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xcd, 0x54b4b4b4b4b4f07c, 0x2fc0fc1cd54b4b4b, 0x4b4b4f07c2fc0fc0], fw [0xa1, 0x6a15ea15ea15ab14, 0xbfbe8e3a16a15ea1, 0x5ea15ab149f3c861], fw [0xaf, 0xa451bbae4440670c, 0x5fff71cafa451bba, 0xe444066041efb618], fw [0xaf, 0xffee66622233fef3, 0x8fbefbeaffdcc444, 0x11dce30db6db6], fw [0x51, 0x266666666677ddef, 0x775d75d500222222, 0x2223399ce734d34d], fw [0xfe, 0xd999bbbbbbaaee73, 0x88a28a2549111333, 0x3332266318082082], fw [0xff, 0xffffdddddddd118c, 0x7041041ab6eeeccc, 0xccccc01086000001]]
def NN : ℕ → ℕ
  | 3 => 2
  | 4 => 61
  | 5 => 699
  | 6 => 2289
  | 7 => 1368
  | 8 => 72
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x8524c3156405d026]]
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xfffffffff2459250, 0xea9fef90e3ed5d59, 0xe0b23089dd7427fb, 0xd68ae524d53fc2a7, 0xd4dc5030d27fb8c8, 0xc9488973c7428e5b, 0xc1488423bd81c24b, 0xbc8db0f4bc5fdc6c, 0xb9c5ff21b92df2e6, 0xabca57c2a71d7b6b, 0xa5ee0356a2fe21ad, 0x9cf785b99642c8a6, 0x90c4ed978f351cac, 0x8f0a16c588997069, 0x874aca5981ea27a4, 0x796a5fb277252d9c, 0x749d156c72da23e5, 0x71bbdc4970b3866a, 0x6faa1ee16e61a0c9, 0x6a23de596508edbe, 0x5db890985a614e64, 0x54a3645a4cd79c17, 0x47859b8243e9facf, 0x43b8fac9427d4dc3, 0x354a7e2f3098545a, 0x30079eab2d4055f4, 0x2266506c21bfe5af, 0x1bfcc4c71a9ab7f2, 0x196effec18e30a2e, 0x14635dff0cd97c3f, 0xb2d5045012fe5e8]]
def HTl5 : List ℕ := [fw [0x188ba380182ec5ad, 0x181d5ad218008394, 0x17c98e4a177ff121, 0x1737053f16d50668, 0x161f45a515f3c323, 0x15ea3fc515d471b6, 0x15b01b1d15a41ecb, 0x1599bf25155a6af9, 0x152c043015074f66, 0x14cd03a4145bc0f7, 0x129db4ac120e7f33, 0x11f67ea011c8ef61, 0x11c7309e11c0b20b, 0x10207a4810179cee, 0xfb76ddb0dd56ce0, 0xd70e4db0d5267fa, 0xd486d6d0d0f2e95, 0xbc0730509aa2976, 0x9a6e39009952ef2, 0x9790f0808de2de2, 0x8504c5f0838c1ef, 0x7e8a50407bbd1e3, 0x7a5f5b1079126ef, 0x6e3ee6606a53d27, 0x560c39b05533506, 0x510cb0d047950bc, 0x44a7ee002cb89d6, 0x2715cd3024a7b15, 0x1f2c04e01c20c47, 0x1bea13d01a41058, 0x144b72901388836, 0x12fe5330029e8d2], fw [0x2fda961d2f56c519, 0x2f43c32a2ee60099, 0x2e97f1d12e925a78, 0x2e10d40e2dd3d508, 0x2d4367152cbbc6c0, 0x2c0677a72be27273, 0x2aed4ab22abbaa1a, 0x2a8d5a972a541b5b, 0x29f865e429c22c22, 0x292f446b28c12c2d, 0x28b4d5f92872cf79, 0x283332fb27fd445e, 0x27ed06c727b41a5e, 0x27b2ca8e261ecddd, 0x2562db4924f49ede, 0x23e64dfd23be330a, 0x239d2572235db49c, 0x2337b1be2316075a, 0x2307c91422f5cbb0, 0x22d9096622909288, 0x226e4b882261786c, 0x221da98b21f582cc, 0x216fce5121642860, 0x211a8f58210cbfaf, 0x2094f2491ff163da, 0x1edb99bd1ec6376c, 0x1e53dbf11dbd5221, 0x1bca75e61bc348df, 0x1b4a311a1aa0a858, 0x1a6d6bcd19db7903, 0x19896e7e19284853, 0x19182d36189778c4], fw [0x48cb3d70482334ab, 0x48019520476c728a, 0x46deed8b4660da34, 0x462f49d5460e2d6c, 0x45f2d91845825167, 0x454f94044493f6ca, 0x436aac2643287dc6, 0x411064d641092a75, 0x4067eaa93f9365c2, 0x3ee308b73e33ad89, 0x3d20d4683cf81658, 0x3c55e5603beb8bed, 0x3b197ccb3b0bc2ab, 0x3a5aa0113a303c68, 0x39a27f9e395f95ba, 0x390116f638ed7e23, 0x38927fcc3870d520, 0x38674d94385e2820, 0x37ee9ce437b9222c, 0x37a85832377f32de, 0x3771a62937545f70, 0x36a3c9ef36819658, 0x364aac6c35e701b2, 0x35a519fa351703b8, 0x3513d0b334aa148c, 0x34878f03347acf7c, 0x346f6e9b346e73cb, 0x338ece09334da789, 0x330dabf232eb4906, 0x32dec15e32133eda, 0x31d6b75b31123c4d, 0x30c61100300efb00], fw [0x5bce06d85b89f919, 0x5b683a855adc6831, 0x5a1edc315a1d8f4c, 0x59eed64c58fd5365, 0x58655fc557c55234, 0x57693412569f2a79, 0x5609e35155f6be0a, 0x55b148e955587fbc, 0x550bd5b454a21fd2, 0x5484bbaf54791d55, 0x5472dc8c5460b38b, 0x5457e66d543abf17, 0x53e61d605384a787, 0x53666e3952d2c2e9, 0x52be4e8e51f909b6, 0x51a006f250d59e1d, 0x50ba239f5097b113, 0x5085ed2d505a901d, 0x5023f9664fcec288, 0x4f8e498a4f6482de, 0x4ed789794e47569d, 0x4e45cb724e3cf9e7, 0x4e3248c74e043b9b, 0x4d733c2a4d418f97, 0x4cd975c44c6fede2, 0x4c4f81df4bd8b134, 0x4bbd584a4b2cbd54, 0x4b2bfdde4b082d33, 0x4a84914c4a71a6a0, 0x4a08090249c9b02b, 0x498f0a60494cb095, 0x4910386048eb5672], fw [0x71bbdc4971b88c6d, 0x7192566b71448943, 0x711f036a70e8eb6d, 0x70ded2b370af47ee, 0x70a918406f937099, 0x6f8fc1966f7f8303, 0x6f71857f6f194755, 0x6e435a5f6dea4dc3, 0x6dcb1d506d370ded, 0x6cfe66af6cf60338, 0x6c770ee56c527a57, 0x6c0072ba6bf610d0, 0x6bdf49946bcd7b03, 0x6b3a47306a94fa1e, 0x6a4418886915f75e, 0x6889b781688688d6, 0x6780fd4f672ef502, 0x66ccb7fb669c4a91, 0x66563f0e65c7e4c7, 0x65c63858658ec372, 0x652f68be65133435, 0x639c6d816377cc4f, 0x633386af6288d112, 0x62868bc36273bd74, 0x6272f92661a02103, 0x617c90966060bbdc, 0x600f5916600b0bac, 0x5f8f716f5f406267, 0x5e95283b5d321ec0, 0x5ca12dc55c7f5951, 0x5c528fcb5c4ff56a, 0x5c19b45e5c022842], fw [0x86d02ef48610e792, 0x85d22dff85b1066f, 0x852429dc84904238, 0x83e3f5d583d4d309, 0x836de13c8344356a, 0x8312d4ff82e24c56, 0x82b1918e82851ace, 0x827f7cf282745589, 0x820e8cc180ddc608, 0x8093b1977ffbb347, 0x7fc3e2907ed45008, 0x7eafea027e2f24ae, 0x7df78f147dadcc81, 0x7d01182b7cd07952, 0x7ca9e2657c9e01de, 0x7c3969957c2f128e, 0x7b88d7e07b5aff1c, 0x7b4f39947b3dceb9, 0x7ae2a56b7aa8d45c, 0x7aa065087a25f300, 0x79e35ef779b3f3a0, 0x786826ab78648487, 0x78621c697827c34d, 0x778e2d70773f8c2c, 0x77109a4476ee37f2, 0x76e05174767739ab, 0x76271ab876117ca6, 0x75c677ff75a31cdd, 0x74e125f274a7f09e, 0x74662c45745fc635, 0x73fbbbaa73cdb347, 0x73b542dc732894bd], fw [0xa1bc96f1a1980c80, 0xa19251a2a191d343, 0xa0f94058a09afdbe, 0x9f0b6bbf9de71d8e, 0x9d8976d19c7fea0c, 0x9c71db9d9c440715, 0x9c20c0cd9c03862c, 0x9beb33f29a9ec34f, 0x99d48f22997faef9, 0x9945b9e6992656d6, 0x99121d8f990add03, 0x9900c4af989c3555, 0x98135a68970202e5, 0x970038ad96730832, 0x957b0b7f9572f69e, 0x95521cf995067199, 0x94b31cd794a3afe0, 0x949ecaf694832235, 0x93f24b039363e3c0, 0x918cdf4c911ef3c3, 0x90ffebbc90d22d60, 0x90a2d4d6908dccc9, 0x9005c6238f98cdb1, 0x8f94f2868f5fb645, 0x8f3a647e8ec794f4, 0x8e21daf38dcbc4b1, 0x8d197c1f8ce2a009, 0x8c19508b8ba4cfdd, 0x8b0d7aae8adcc2c3, 0x8a3725678a007a13, 0x89e94dcc88ab4462, 0x8705a0858701a614], fw [0xb9e3fa62b9b00918, 0xb98b2158b9758014, 0xb92df2e6b91731f1, 0xb829bd2eb8215e8b, 0xb799913cb74cf7e1, 0xb7058736b6dee018, 0xb66e6dc7b526fbb1, 0xb523ed50b52049e8, 0xb4e7fcd8b4d5c233, 0xb4c07ad9b335e5bb, 0xb2cb2db8b2188e6b, 0xb16a80c9b151646c, 0xb0d13d1db0a047cb, 0xb084415eafd02fe6, 0xaf9d897baf7d25b1, 0xaf5d0c51af4d1b2b, 0xaf31f571af0d691b, 0xaecd4f01ae760150, 0xab24b2ffaad19bf2, 0xaaa1e96baa35fd35, 0xaa31f40ea9f57dd8, 0xa9814e1ba92cb41c, 0xa9299e2fa9256071, 0xa91a8bfda8d9aab0, 0xa8ae07c2a7b8db97, 0xa743029da726b904, 0xa6d7b88ea68b200d, 0xa674bb06a63ef750, 0xa5ee0356a5d25378, 0xa5184e03a4e16efb, 0xa33ca8e7a2fe0023, 0xa2b2a13fa29cd320], fw [0xd3cfbbd5d2fe8a0b, 0xd2b527f3d229bcf9, 0xd2165a41d0e91d6f, 0xd06c0e1ad01eda96, 0xcf723e90cf57d162, 0xcf20dd6dce7b26f5, 0xcd83b7decd544b36, 0xcc36512dcbff2626, 0xcbfa45eacba2bb88, 0xcafb022fcac1aaf3, 0xca841a39ca345358, 0xc9f5aa58c9ed2be2, 0xc981768cc976b2f5, 0xc93b055cc8af3759, 0xc84d0773c80d8eb9, 0xc7ab3471c78483b6, 0xc76af2d1c6bed232, 0xc6bba93dc60d9b9b, 0xc5df040cc5c8cded, 0xc4f67153c4a5011f, 0xc4428fefc35a389f, 0xc26e0bbdc0fdfa4d, 0xc0ad67e4c0965b32, 0xc08f813ac047449a, 0xc00f155abfeb071b, 0xbfda3d48bf9fcd38, 0xbf229c29bed50ee0, 0xbe6eb059bdfeab21, 0xbdd243fcbdccb901, 0xbd5852a4bd3ba5d0, 0xbbd24d63bb7ad360, 0xbb78467dbb5fcace], fw [0xe90283c9e8a2d40a, 0xe89ce45ee88016e3, 0xe84eb9a2e843ab54, 0xe82d2488e75f2e75, 0xe72d17d8e6b1ea13, 0xe6b12c45e525cafd, 0xe46c5939e4406f87, 0xe4155962e41108f8, 0xe3685274e346be6b, 0xe2fa1ea3e29aca8b, 0xe296ac37e27551bb, 0xe26e677fe1b9567a, 0xe0eab0a8e044cb49, 0xdff0ed39df939330, 0xdf6f05a0df315e14, 0xdea2b7f5de641b1b, 0xde35590bde0f04a5, 0xddde202eddc94843, 0xddc65709dcf3f3b1, 0xdc8dae6edc60af34, 0xdc3bf460dc0a6005, 0xdbba8781db889a92, 0xdb743972db608d56, 0xdaa58db5d9d668bd, 0xd8bdbf5bd8291c03, 0xd7d14cbbd6d8f8fc, 0xd6ac7b1bd5951db0, 0xd56a7b8cd5388bf1, 0xd4dc5030d49633b5, 0xd48e41a6d489e1a4, 0xd4713c58d464fd2a, 0xd451323dd4336108], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffdc7755, 0xffb8a620ff9bd3cb, 0xff9b1001ff79e2c4, 0xff23fa13fde40fbd, 0xfc01cd58fbfa4557, 0xfbf6bb9efbe0ef6b, 0xfabb7c0dfa7ee296, 0xfa11aad4f9917cbf, 0xf9611ae1f91acc62, 0xf915a29ff8e38a59, 0xf8936a85f87c4747, 0xf7c423c7f7b8df3a, 0xf7a4dd66f78be1c5, 0xf70ee957f700604a, 0xf659d073f63290c3, 0xf5828386f503c8b9, 0xf4d5f431f48b988f, 0xf44788a3f436ae02, 0xf32a500ef26e834c, 0xf0bbe9bff0297c4b, 0xf01b1375f0175444, 0xef7bfff4ef3c182d, 0xef1f2762ef18c9be, 0xeeeae2c4eed895ca, 0xeec55fbeed57994e, 0xecffb64becbda6e3, 0xecae4e9cec9b3756, 0xec5be43beb57bfaa, 0xeb2cca74eaf9a8b0, 0xea3781c3e9315c78]]
def HTl6 : List ℕ := [fw [0x6fb4fdf06f13ebf, 0x6efe97c06e7bbbf, 0x6ca520106b62bb4, 0x68eb2b0068074e4, 0x67d21580661ccaa, 0x654a7bc05d34866, 0x5aa0fcf0590ebd6, 0x57aec4705771b81, 0x52d9ea304b2c3d8, 0x48b85930482f6cb, 0x4753df004329faf, 0x42571060413fa9b, 0x40899f303ed7533, 0x3bf7af70387a063, 0x37119f903704607, 0x35f78c2034d7ed0, 0x33b92e4033a6d9e, 0x32e1a64031bdc67, 0x2ebf3bd02d9f659, 0x2bd340f02af043a, 0x2aa6b22028023eb, 0x27fb949026bc222, 0x2611bfc02402e4d, 0x2392d8702346184, 0x20ddbe0020065b0, 0x1fae3d901eef4cf, 0x1b3618601aeb89c, 0x1691f4901522c8d, 0x14d833500dfcc92, 0xda1a8d00c31f3d, 0xbef4770078d9dd, 0x6a853e00325020], fw [0xdea94ce0ddbb150, 0xd9c866e0d9576fc, 0xd5e14d90d5267fa, 0xd5151ea0d3c17a9, 0xd2f42bf0d2847f6, 0xd0c4b7f0ce75422, 0xca074650c6555a3, 0xc45d39f0c3c3d88, 0xc3325130c0ec7c2, 0xbfac5ae0bd57ecb, 0xb9286290b8a2748, 0xb8801e70b787ef3, 0xb74a1d50b3d2466, 0xb2b7ef00af65552, 0xaeb76980ae04cb9, 0xad1755b0a9b04af, 0xa7d8e120a792c13, 0xa700b9a0a62beaa, 0xa3846040a1a42fc, 0xa161d7109f3ba22, 0x9dc908d09d10317, 0x9aa67250985915f, 0x97fe2d508d65b21, 0x8b26a7208a710ee, 0x8a20c76088f97e6, 0x8627f110856fa22, 0x843d96407aad659, 0x7a7277607a362c4, 0x79e6f6e07766a96, 0x76f6f36075e6164, 0x75a756f075357e0, 0x7092b7a06ff7bcb], fw [0x148bc69f14835d03, 0x147d9fd51452b357, 0x14529e74144fbb9d, 0x14309f4b142954fc, 0x141ea92513cddbf9, 0x13acdbc913a187ff, 0x13871ae61372f8b2, 0x135577e013547014, 0x134a39ed1346c2ab, 0x134205171331d232, 0x13148e561311cfc6, 0x130fef521304405e, 0x12f836a812ceba12, 0x12b36361128bb31d, 0x128b553c1289d965, 0x128250f3126ed67f, 0x12619b3e125a2b87, 0x125232f81240c81d, 0x123a7dcb12106908, 0x11e8842711be33bb, 0x11bae20411a35e6c, 0x11a1bb5111954d38, 0x117fcb691110d7e9, 0x10d8615c10b36257, 0x108b6d1c106d7dd7, 0x1065315f10448f51, 0x1039c824102cd160, 0x100454d50f6d34ac, 0xf2abcb10ed0178b, 0xec9681e0ec8b15f, 0xe8efd1c0e8dc6d1, 0xe5646ad0df14a26], fw [0x1a67aa761a5d3a33, 0x1a3d1d6a1a2f6e44, 0x1a10f70819e298e7, 0x19bfd08219bfb4ca, 0x199b7e211996a7c9, 0x198a13461986aa47, 0x19728dd5196ba9c6, 0x191858c218eca995, 0x18e4f64d18e0d599, 0x18da5f6818d42cc2, 0x184cb8e5184b783d, 0x182cbb2118239561, 0x181434cb17f73de4, 0x17e0bf6c17a57325, 0x17910557178c82db, 0x178c0fd517635d87, 0x1762a1b31757a5fd, 0x174d90f5174d85f4, 0x174751bd17472ec7, 0x172f814116d46a13, 0x16d120c016bfb239, 0x168ffd35167407da, 0x1665c101163e664c, 0x16281cbd16271b96, 0x161c953916184c9b, 0x15ea3fc515e01f7a, 0x1576190c156a97a2, 0x156a0b7b15663a0f, 0x1515c8391503c638, 0x14fbb9d914f47c67, 0x14ccf55314b5c3f7, 0x14a2973f148e3f35], fw [0x1fa773cf1f92cfd0, 0x1f8df6041f85c503, 0x1f8209731f60af40, 0x1f2a0a951ef05f74, 0x1ece36611ec73360, 0x1ebc91741eac6f4b, 0x1e6ff7481e6b040d, 0x1e6662fe1e486173, 0x1e0a55471e04d9f1, 0x1e004c991df2d950, 0x1de34fa11dd9485e, 0x1dd62dab1dca9223, 0x1db902d51db3e504, 0x1da7eb891d9db816, 0x1d6b35ad1d578a6f, 0x1d48ec5d1d372e5a, 0x1d2ed2141cfc8a16, 0x1ce77f8b1cb3ffd3, 0x1ca22f551c33e850, 0x1c2d6b291c2d35dc, 0x1c1afdaa1be5c69e, 0x1bd7612e1bc94ddf, 0x1bbcd6351bb63997, 0x1ba08cc01ba01d13, 0x1b933b9c1b814172, 0x1b3a1c581b27c205, 0x1b248ea01b194ce7, 0x1b193b641b142411, 0x1b10e2551afda774, 0x1af626f21aeb6985, 0x1a8861a31a802471, 0x1a7948ff1a6ea50e], fw [0x257f195a257d749c, 0x2575ce1525667c10, 0x25351f8724de0b1d, 0x24d071e924a20e12, 0x249412982468e02b, 0x2408ae0223fd4afc, 0x23e5996d23b679e1, 0x23afadb2239038ba, 0x2387a506233e7250, 0x233a4cb3232aca9c, 0x232165fc231ab66e, 0x2316075a2314a21c, 0x22dc86c522c77c5c, 0x22bb974a22ad998d, 0x22a9d2e1229cabcf, 0x22890bfd22850f4e, 0x2268f37c2248caea, 0x22346849221f0943, 0x2210741221f582cc, 0x21ee0fda21ea959c, 0x21d52edc21c9c947, 0x21b0f12c21af6651, 0x217a82de216f5c7d, 0x21680c5721290b02, 0x210cbfaf2105e054, 0x20e8ee7120ca7649, 0x20b9c31e20870db1, 0x20836a492056485b, 0x2044dd80203c96bc, 0x203212f32023c92f, 0x20239b3a20002b54, 0x1ffd31821fbd03c1], fw [0x2d0fc9732d01b059, 0x2ce22a482c898164, 0x2c7059e72c61c9e7, 0x2c5845362c3a34bd, 0x2c020b832bf0abc7, 0x2bd3ef612bbcdbdd, 0x2bb85e612ba4171c, 0x2ba067d82b93321e, 0x2b883e752b472ae5, 0x2b2ee4962b10bd30, 0x2b0ba7212ae49b16, 0x2adbf2ae2ad37160, 0x2ad0f02f2abfbe8d, 0x2ab815362a579ed8, 0x2a55d1492a460950, 0x2a31571c2a2ce628, 0x2a0d264d29de3357, 0x29baf03e29b49f55, 0x29addad4299750ff, 0x298184022959bf3b, 0x29442f602930db3e, 0x2908ab7528de5bed, 0x284f78d2282e40e3, 0x27f9948227f217be, 0x27b2ca8e27b22ff7, 0x276c2ff027639389, 0x27509d3326a9ec37, 0x262b7ba8262b6895, 0x2616c4ee260714a9, 0x26064efb25e4d4cf, 0x25c0beb125bcb49f, 0x25ac495a258900fe], fw [0x350300e234fa2dcf, 0x34d7e03934a34626, 0x345d47fe341257ba, 0x34102fd533fef275, 0x33ddf2ef33a9d7fa, 0x3392fc8e337d661c, 0x3368d2303317c8ae, 0x32e7cf8a32e11cca, 0x32b6ed9232abe405, 0x328db692324a01c5, 0x323e5bac3212ecc7, 0x31e9aed031d96a37, 0x31abd738318bba69, 0x3130245d31086853, 0x310077c830f82a31, 0x30c23b8630b9c8c6, 0x30a6220030a56d4d, 0x309e4e483095de60, 0x309314e93071dadb, 0x3062c5ea305ff107, 0x30148975300a77db, 0x3001f98f2fabf454, 0x2f96b6d02f738042, 0x2ef02a842ed7c16e, 0x2ed289162ebbb422, 0x2eb18c3e2ea37dfd, 0x2e2032a62dea8027, 0x2de316b62dd4c6f1, 0x2dc902462dc47b39, 0x2d7829462d68f46c, 0x2d5b271e2d4f2ae7, 0x2d361b1e2d1e51e1], fw [0x3e147a473db7b843, 0x3d99a93d3d8e1971, 0x3d8d7af13d25218e, 0x3d2038513d1faf2e, 0x3d17b0153cfd69c1, 0x3ceca9d13ccb92df, 0x3cb190fc3c953290, 0x3c554ac93c3b2742, 0x3bd4a7a63bc5065d, 0x3bbe82913bb6f6fc, 0x3bb419673bb39b82, 0x3b964da43b1631d1, 0x3afaec6e3ae77498, 0x3a932d193a8aedef, 0x3a8904893a54ef34, 0x3a4fd55c3a38240c, 0x3a18e8e73a06fa5e, 0x3a0567bd39d300f5, 0x38f7ca6138f69c83, 0x38af86ff389d9016, 0x389aeb6538674d94, 0x38498a6e38108263, 0x37effa8e37dc6012, 0x37b9721237b657e0, 0x37a97cdd375ab939, 0x3750b45f37301d98, 0x372b89ae36b15b4c, 0x367cd36136658b52, 0x365a2787363ee1e4, 0x361ebc4e35c250e8, 0x35814b3c355cddf0, 0x353caa6535228aaf], fw [0x46d7d48f46d00013, 0x464f01f24645c1b7, 0x462ed53b4626d338, 0x45be853245ac0f70, 0x45aa8b874585465a, 0x458124d145528259, 0x454d0340452dd91d, 0x45060f014505e0bc, 0x44d7649a44b953c4, 0x44a51461448cd0f2, 0x4441f98b44352245, 0x43f06e06438c3f40, 0x4380982a437bea9d, 0x437872e143218ad8, 0x430b051942f26b70, 0x42e2f00342e27652, 0x42c43d0942be203d, 0x42927b3242908c3f, 0x426ab66c425723cf, 0x42414bd64216c482, 0x421559a641c57be0, 0x41a4cb2b41879dd6, 0x41844bac415445a7, 0x415392d140fe161a, 0x4084477f404382aa, 0x402faba64018f76d, 0x4002d09a3fef3655, 0x3fd9eada3fd6b9b6, 0x3f5a062b3f397390, 0x3f2254a33f1397f6, 0x3ef729bf3ebfe436, 0x3e972a4c3e786535], fw [0x4ea135a04e9c8aa0, 0x4e955d6a4e885ce2, 0x4e69dae84e60fcdc, 0x4e3d57024e1a3690, 0x4e036c6c4def89da, 0x4dbad5a24da3a33d, 0x4d8142ef4d6cd02a, 0x4d6aa88f4d586cd2, 0x4d4aaf794d2ebfd2, 0x4cfa786b4cd975c4, 0x4cd3d8a24c931560, 0x4c5b398e4c36a500, 0x4c03f7b64bfdd40b, 0x4bc3743d4bc31b9a, 0x4ba01e414b922ed4, 0x4b8347774b773bcf, 0x4b5434914b3880d4, 0x4ad9014d4a8496f8, 0x4a6bc8464a52b557, 0x4a36c9d049ac356a, 0x495448ae492e73f1, 0x492c9b7b48e9bfa5, 0x48e2077b48b4f4be, 0x48a0b995489fcc7b, 0x486de22a486ab37f, 0x4850bb434813b710, 0x47d6b31347d09bb5, 0x47cd92a847a529c0, 0x478a0c2347648538, 0x475dc686475abee1, 0x470bf5ac46f51f84, 0x46e2250a46dc8e50], fw [0x565334d1564720ca, 0x5625958d56241051, 0x561c2a4256181136, 0x560b45615600c476, 0x55f7607955e806b1, 0x55e5d5c955dbbdb3, 0x55c20ef555aeb902, 0x55a9196255a2021f, 0x5588f91d5575dbdc, 0x555e251954f41da5, 0x54c5509b54a4efe1, 0x5472dc8c54591945, 0x53fd20fd53ee4795, 0x53e284e153dfe653, 0x53d2ffa553c048df, 0x53996d855320e80f, 0x53171f5a530e7a1c, 0x530cbf6652f025a8, 0x52d83f6e525190c8, 0x524e1d7451efa90e, 0x51be924451a006f2, 0x51938ce351219491, 0x510c1d7950fe7991, 0x50e296b250937297, 0x5062be6b502b52a4, 0x501a2b5550089a92, 0x4fecdaa44fe194ef, 0x4fc437294fad1d04, 0x4fa402494f8a8f6a, 0x4f72b9ad4f55b028, 0x4f4734fd4f208aa1, 0x4ee9af8e4edd1294], fw [0x5d6ee0b65d635ee4, 0x5d126f625cfd52d5, 0x5cf219f95ca6faa4, 0x5ca0a0035c8d7cd4, 0x5c6e26835c45679e, 0x5c38348e5c1e67e9, 0x5bd299325bc0a748, 0x5badc9835b7de0d9, 0x5b6d02895b6be375, 0x5b6a13be5b68f56f, 0x5b4f212b5b3f29c5, 0x5b364d335adc6831, 0x5ac7d2cb5a7f9c0c, 0x5a61a0045a4e420a, 0x5a28612c5a05e84e, 0x59e8307559c789a0, 0x596dd365595c6e96, 0x5958d49b5946bd94, 0x5945b21b59407036, 0x592febc458fc725a, 0x58d73b6f58cab329, 0x58933fc958677b9f, 0x5846471258369d6b, 0x582135505819dec9, 0x580cf6d458083ca5, 0x57d1ac7a57ad42d0, 0x5782039f5775846b, 0x5763767e5720ee88, 0x570ee0c556edf43c, 0x56e61cde56b8fcb6, 0x56b4617e56a2c69c, 0x569a7fd756942378], fw [0x643495b0643231e9, 0x6429aaf06426de9f, 0x638685d463636277, 0x6338783c63361dac, 0x630eb2d0630cf5ba, 0x6304fdbc62f6ffa8, 0x62ca332062bd5162, 0x62ba52f662b35ee7, 0x62aef77762a6873e, 0x62968f24626e7da9, 0x62657b2f620bdd61, 0x61fba62061e7b2b1, 0x61e6497a61d9c113, 0x61c371d461a55c30, 0x617512c7616de249, 0x6105611d60f02546, 0x60e8e73e60c9d9ae, 0x609ee3e0608dbd59, 0x6079ac5960418e77, 0x600f13695fc5144c, 0x5fb230bd5fada8eb, 0x5f69c7525f27b1ca, 0x5f273d545f24b36e, 0x5f1dfe395f0cfa18, 0x5f03ca415ef3b9c6, 0x5eec539a5ed9e4a2, 0x5ebf38b25e8d8ad2, 0x5e7d38c15e799042, 0x5e6d1a745e497f9d, 0x5e4207a35e1e40b8, 0x5e134f575dfd7f77, 0x5dec11c55dad7430], fw [0x6be45e2a6bdf4994, 0x6bc3bf4e6b94236b, 0x6b9093146b6fb51a, 0x6b67f68e6b518fd0, 0x6b37f66a6b17ea83, 0x6b06ecb16b042043, 0x6af4ef746ad2b539, 0x6aac6a526a9e928e, 0x6a917e676a846e38, 0x6a75c13e69f71ae4, 0x69cd787569ccbfa5, 0x696e292169583667, 0x693fdb1e6937ae8a, 0x6932d625690c975c, 0x68c41c8f68abae93, 0x68961e6f6839706f, 0x682f912667ddadca, 0x67cea2d367c2f782, 0x677aa094677370cd, 0x675adaff6721d3fa, 0x6700ecd666fb7be6, 0x66d3682b669739a7, 0x6677157066489991, 0x6645958f6641f5e2, 0x6636a7b5660fd208, 0x660195b365e202f7, 0x65da2b5b65a57306, 0x659420496571492b, 0x656064da64c21b46, 0x64a6dbff64971789, 0x648d406a648c1744, 0x645037d6643d768c], fw [0x71fcf69a71f164c1, 0x71d4afe171ac60d0, 0x7195678d714e0685, 0x7148686e71031e6c, 0x7100290d70edaea6, 0x70e4166570dd6559, 0x709d4b9a709979e4, 0x70769d997050e455, 0x704fb6a6701e6ff7, 0x700efe476ff54aa3, 0x6ff23bfd6fd98cb6, 0x6fd7bbdb6fd6bd2b, 0x6fc5fd486faa09f9, 0x6f9203036f7e0ae7, 0x6f791d2f6f43c13a, 0x6f3e46106f3c594c, 0x6f2ea1da6f1f7d53, 0x6f1e8f276f0bfca7, 0x6ef7ae1d6ef43aa9, 0x6ef240e06eda7a39, 0x6eb3bb0f6e8d7ca3, 0x6e7e53116e7dc1bc, 0x6e6b1f236e20ab73, 0x6e07510a6df8debc, 0x6debb22e6db64620, 0x6d999ffa6d9133d3, 0x6d6d2b2e6d6b84e9, 0x6d202c516d0a9671, 0x6ce609326ce48b90, 0x6ce254326cde2206, 0x6ca056bc6c6b8cc6, 0x6c4b093b6c04e5ce], fw [0x780f5e0578067d49, 0x77d8f37f77d637de, 0x77c6fd81776d4df2, 0x7759207c77463952, 0x772c1d7476f3e69d, 0x76a2968d767ff68b, 0x7676a1f5765732db, 0x765053447631867f, 0x7601fc1275da149c, 0x75d1576d75cacd54, 0x75bbe55175a87bef, 0x75a66933758c0210, 0x757a9f6e755f3628, 0x753647a2753607cd, 0x7535b8897526d785, 0x7525e95d750feeff, 0x74f9285f74f866a3, 0x74e024da74cc41a7, 0x74b5c11f7458f327, 0x744aaa69744029fd, 0x74343b2373fbbbaa, 0x73a614427396d498, 0x738f9490738468a4, 0x737bbf4673795f16, 0x732894bd72fb75dd, 0x72ef274f72de058d, 0x72d93cf372b45fcd, 0x72b141b772a7977d, 0x7295303a728b93f6, 0x7288cd08727e541d, 0x7254dae0721c0062, 0x7218976372022eb7], fw [0x802ad357801fc960, 0x80159a0180121cb0, 0x7ff4aaa27fe28a4f, 0x7f9868f27f80108d, 0x7f18dc107f1058b3, 0x7f0e266f7eef9668, 0x7ed52e797ec57dbc, 0x7e669c2c7e5a2be2, 0x7e3d31c67e39c0ce, 0x7e3337727e320612, 0x7df8692c7de2f5f0, 0x7dcd81097dc08a77, 0x7d8edf807d881e5d, 0x7d6da17a7d4a090a, 0x7d302aca7cfe78d1, 0x7ce8b3bd7cb0d3ba, 0x7c2f128e7c1b1d4e, 0x7c158cd07c04eb76, 0x7bfdccbd7bf520fa, 0x7bcf5e9b7bcefae9, 0x7bcd8c0e7bb30dd0, 0x7b790f347b2463f8, 0x7b17b1cb7b0bb3ae, 0x7aa8060c7a82edf8, 0x7a7819e47a6e65c8, 0x79e35ef779d4df1f, 0x79cc5b3379bfce1d, 0x798cfeba79755ad4, 0x796c0bf17963d9a2, 0x7914ee5f78ef07ac, 0x78d6ca9c78ac2efb, 0x787a8f59786a1dce], fw [0x862321f986204b2f, 0x861b897e85feb423, 0x85f77bf385e1cb66, 0x85b7a75c85adcce7, 0x85a654c68580802b, 0x8563ee78855a9bed, 0x85558fc884f7fc00, 0x84dda65a84dce723, 0x84d2d2e584cee6d8, 0x84c18ac984b35496, 0x84986575848f993c, 0x847e09db8474244f, 0x846083ab845a92b2, 0x845993d0844ec8f9, 0x844a25bd8433d210, 0x84326b0c83d0a035, 0x83af899683251904, 0x8320d390830a6528, 0x82e7be6582d0570a, 0x82b8088982820ff3, 0x825e59ff824f17a8, 0x8243f528822dd8ec, 0x8220830781c34723, 0x81c2c85a819fe65d, 0x81982d508196700f, 0x8187a66281691b10, 0x815af040813c8b88, 0x80ff75a880f95658, 0x80dd6b0180b970c9, 0x80b9542b80940e98, 0x808fa959808ba994, 0x8066da208034f558], fw [0x8dffe04a8dcf3890, 0x8dce97818dc498c8, 0x8d6b333a8d4b4806, 0x8d197c1f8cef351a, 0x8cb0f0378c7704c8, 0x8c76ccf58c42af29, 0x8c22cc878c071a64, 0x8bfc3b4e8bfabf4c, 0x8bf8ca888be6df3b, 0x8bdf779f8bb8106e, 0x8ba3dddb8b8f1e71, 0x8b48daae8b418b1a, 0x8b0af8438aeab3b3, 0x8ab2b68e8aad73cb, 0x8aab7c138a861414, 0x8a6e642d8a62f8ab, 0x8a4523e98a1a27de, 0x8a061f9489efc3a0, 0x89ec7fbe89d761bc, 0x89a83cf48997ca69, 0x8994f99a894bdc7c, 0x894bb5e289303b64, 0x8927cb7c89250422, 0x8916082c88fc4914, 0x88a9c8f18896bd88, 0x888d3ab088701c94, 0x8863d82f8862b894, 0x884cf3d9881bfe16, 0x87feca5187f5eb2c, 0x87e73bb387cd5214, 0x874da13e8748f99d, 0x86bbb23586a07e6f], fw [0x94cc278194b9ecdc, 0x9485a52194675249, 0x945f213f9445889e, 0x9445212c94137164, 0x93fbe9b593c5e134, 0x939c2ab1938f8b09, 0x938bfa5293504123, 0x9328c2c89318ac54, 0x93173aba92f45ef5, 0x92e1c278929b83fe, 0x9293a7119270fdf8, 0x926bb5c69264ee11, 0x925ea81592595916, 0x923decb3923a66bd, 0x9233fc0392302dc0, 0x9173f809913d8778, 0x912b55ba91292e67, 0x9125226b910af40e, 0x9101f99390db778a, 0x90a455ef9094a75f, 0x90907829908d4282, 0x90831406903b69f9, 0x90113d898fb45a8f, 0x8f9663e98f89527b, 0x8f81b4248f3f137c, 0x8f25c5838edccb2c, 0x8ec71d2b8ebd58a1, 0x8eb694b88ea529dd, 0x8e9a24b88e994790, 0x8e5a2bf98e2e47a0, 0x8e2a67248e180d54, 0x8e1309738e07c02c], fw [0x9afca3889ae910eb, 0x9ae3d62d9ac36601, 0x9a8827dc9a8478a2, 0x9a81cfac9a5ac22e, 0x9a46c48c9a1638c8, 0x99f5280c99e38d02, 0x99dda27899cfd7a5, 0x99ba9cc499b500ef, 0x99acc6739967fdf5, 0x99677a1e9959aabd, 0x993c69d799186193, 0x99121d8f98ae8594, 0x9886585698853e6e, 0x987400c3986ebb59, 0x984d8499982c4281, 0x981ee71c98058934, 0x97f79d5c97ee80f7, 0x97e92c3797d0a696, 0x97c71a5197b53c56, 0x97b2d5ff978ad937, 0x978077a4977dbbe5, 0x975e04d597423799, 0x9738df1c96e38f41, 0x96dfaf1296a66763, 0x96a609e1966f10ac, 0x9665e32c96529870, 0x96408c5e9626f377, 0x9610685496068af1, 0x95d0ecf095aa6751, 0x95521cf9952be678, 0x950b265a95089e7b, 0x9502d61294dac9f3], fw [0xa271b253a1cdab92, 0xa1aaf792a1a66afc, 0xa1924feca1784d63, 0xa17727c8a167d9a0, 0xa14b0db1a0ffcf46, 0xa0fca09ba0f94058, 0xa0982851a0872bc4, 0xa06fcb29a066ba02, 0xa064bdbda049fb2d, 0xa0107cdf9ff5c2e7, 0x9ff340039fecabfd, 0x9fec06c69fd204e3, 0x9fcaa6b99f3bbb4e, 0x9f38f4a19f121971, 0x9eda6fed9e8f8e6f, 0x9e74d5d29e43658d, 0x9e3f150c9e3dfc8c, 0x9e1d80389e1d14ad, 0x9e18990c9e0700f0, 0x9dfc4dde9dd35636, 0x9dc896ee9dc7e816, 0x9db66ea59d9a794c, 0x9d703ea09d29dae6, 0x9ce9bb799ce7f279, 0x9ccb328e9c6ced2d, 0x9c6a57919c2e5171, 0x9c1285469bfe675b, 0x9bec146f9be18cc5, 0x9bd6e2249bbdf00d, 0x9b649c409b57f8b8, 0x9b43f5779b3f7628, 0x9b0bca8b9b037e31], fw [0xaa8d1680aa874471, 0xaa31f40eaa278b1b, 0xaa187e01aa0e5be1, 0xaa0298f1a9e69de5, 0xa9d9d501a9d0964a, 0xa9a42b4ea966359e, 0xa94ea668a9299e2f, 0xa9255fb3a9169180, 0xa8db6057a8b49a67, 0xa89d03f7a8609804, 0xa83705aaa836b2ac, 0xa83571a6a831321c, 0xa7e79d44a7e1737a, 0xa7c187e0a7a6a1ab, 0xa784dd4aa7799aea, 0xa7582d64a70c2d65, 0xa70808e3a6d7b88e, 0xa6850677a6798c4b, 0xa62c9765a5febd46, 0xa5d2d92aa5c32eb5, 0xa58cff7ea582a576, 0xa5604ecea5593222, 0xa4ed26aaa4c8921c, 0xa4b88f50a4892bc8, 0xa48234f3a47f6fb5, 0xa4556159a444bfc9, 0xa42b08daa3c950be, 0xa33c6262a3344d35, 0xa31a4233a2eb1d78, 0xa2e9c97da2e88ab7, 0xa2d29cd0a2b79efa, 0xa2947f1aa27c07a3], fw [0xb170652cb15d60b7, 0xb116f899b10ffdc1, 0xb0f64af4b0d8342e, 0xb0c304f4b0b8f26a, 0xb0b5a018b0a1a9fe, 0xafdb3a77afbf2571, 0xafba3611aface336, 0xaf9fbe5aaf8c2bbd, 0xaf7d25b1af4855a9, 0xaef8f942aed6ae4f, 0xaece44dfaec8103b, 0xaeb9539aae9d327d, 0xae9c3db4ae8d8c21, 0xae8573c0ae80bd4a, 0xae74a878ae709156, 0xae5f519eae175f5e, 0xadcd6617ad7be1c5, 0xad750011ad573db7, 0xad509a4cad3fd0b1, 0xacf776a9acc31ff2, 0xac97ec69ac95f70a, 0xac9385ccac9364b5, 0xac91c8beac8ff8b9, 0xac894396ac71d36f, 0xac4c6263ac18e219, 0xabf84668abe350cf, 0xaba08f2eab9eac82, 0xab5fdc67ab333bfa, 0xab2f1ee6ab118b96, 0xaadff975aadf2cd8, 0xaad6c670aabc17f4, 0xaaaa800aaa99cb9b], fw [0xb8964fc3b839f090, 0xb82939feb819a86c, 0xb7c082f1b780329d, 0xb7407692b71e4ef1, 0xb7151409b712882b, 0xb6d2eb28b6c8d530, 0xb6a53c73b6a4a660, 0xb690a5c4b658d8b6, 0xb6517234b64f606e, 0xb610998fb5ef1582, 0xb5e29038b5ccfad7, 0xb5b5828eb5b255dc, 0xb5b1f637b5afa626, 0xb5a2ea18b59fbb6d, 0xb5840715b56b295e, 0xb55c66beb5524b04, 0xb50c48e4b4f29323, 0xb4c07ad9b481a182, 0xb47a5e5eb460c216, 0xb4556701b3feefa5, 0xb3f8d90bb3e9f4ce, 0xb3e8deefb3df312a, 0xb3d116e1b3b65596, 0xb3b3e67eb3a71102, 0xb38259dfb359bfe7, 0xb32d31d0b32cafb0, 0xb31d86dfb30cf137, 0xb2e2b4b4b2e1175e, 0xb2c40979b2ba88a7, 0xb2b0e9efb25976bc, 0xb24d2a79b22f7f9c, 0xb1efa05eb1e492bf], fw [0xbf9255f7bf747a8f, 0xbf41accebf0f585b, 0xbedac6cebed50ee0, 0xbe317a7ebe216eea, 0xbe12c9b6be0ebde3, 0xbdc87a85bd6f95f0, 0xbd64da0fbd5e99c6, 0xbd5a005dbd0cf59a, 0xbd03274ebce8a93f, 0xbcda4abfbcd81e5a, 0xbcc62ae8bcbd4ec1, 0xbc9fc77cbc9b1400, 0xbc8ab816bc71d917, 0xbc50c1ccbc1fd9a8, 0xbc0c34b9bbde892b, 0xbbd24d63bb9eb22a, 0xbb88ecc4bb113d62, 0xbaf169e6bac5b908, 0xbac4b522bab520a2, 0xba699c8fba2aa09c, 0xb9ffe8f7b9f27b31, 0xb9e1a8e4b9dfdd23, 0xb9d0d306b9b2e41c, 0xb99675a2b994e0b0, 0xb990417cb98cd742, 0xb98a9e59b96bacee, 0xb93c0f0db9329905, 0xb9116d89b909374e, 0xb8fe3788b8f87c2b, 0xb8e4eee8b8dbe32a, 0xb8d63143b8d06698, 0xb8b9b055b89898e8], fw [0xc8357171c82caf39, 0xc827d5fdc80b0a4b, 0xc7fcdab9c7b7a04b, 0xc7b07c43c79b2bb4, 0xc7501033c6fc918e, 0xc6eaf742c6e2a7b2, 0xc68398d1c659be78, 0xc603ff77c5dcea11, 0xc5da5ac4c585ef16, 0xc57b4f00c576ddbe, 0xc5661fc6c5580b97, 0xc546693bc51908c4, 0xc4fd6963c4eea66a, 0xc4d92096c4d57986, 0xc4cfb008c4c49392, 0xc4b78a02c44b1c73, 0xc4294b7cc3ee4a86, 0xc3c7adbfc3ac96c2, 0xc3404d4fc32de045, 0xc32ae914c31add17, 0xc2e87460c27ef534, 0xc25f6591c2597c64, 0xc2540c74c250d43c, 0xc22683edc1fa5889, 0xc19d8123c175a828, 0xc114ee41c0ec2c24, 0xc0bd1c1fc0b23325, 0xc0a84cb9c09b613a, 0xc0714a68c06c0746, 0xc067311ac0513fdc, 0xc041c754c032e349, 0xbfa1275cbf99c6dc], fw [0xcf3356e3cf2042d6, 0xcf1a9a6dcef76aa9, 0xcef27818cee91ff7, 0xced5d93ace9689a6, 0xce84aeafce81403e, 0xce76308ece749f88, 0xce6b467dcdf95c27, 0xcdf12344cdc834be, 0xcdbf0675cdbe31cd, 0xcda309a1cd72cc79, 0xcd4828bfcd26353a, 0xcd15fabdcce3e0f4, 0xccdc20b3ccc1ef3e, 0xccc18c90cc9a0f33, 0xcc7e8d15cc5e3d6d, 0xcc1586aacbc3ca55, 0xcb7f8206cb75f7fe, 0xcb485745cb3b9c06, 0xcb398499cb00ec60, 0xcae6ea7dca4b3af6, 0xca2721e7ca1fa6dd, 0xca1bac6cca0afbb6, 0xc9fc6d8bc9ef72df, 0xc9e7ab5bc9cc9421, 0xc9b8885ec9b42e5b, 0xc99d2977c9950b88, 0xc9760381c9443368, 0xc93b055cc8e70491, 0xc8ae8eb3c8a46f66, 0xc89e3194c883a330, 0xc876b717c87431b3, 0xc8597068c8538126], fw [0xd592f46cd590a553, 0xd538b63ed51d6a81, 0xd5177e8bd504cef7, 0xd4a7db79d496d892, 0xd47b1b38d4753189, 0xd46fc338d45dd3db, 0xd437b2fbd4365d96, 0xd4085abdd3ff27c4, 0xd3ed0f5bd3e0ff74, 0xd358ef83d314db14, 0xd307285cd2fdc3bc, 0xd2f7a246d29d3715, 0xd292155ed289f74d, 0xd27a791ad25ccd33, 0xd252adf5d2078a6f, 0xd1f5c6bed1f0c932, 0xd1e79bded1d9b9e3, 0xd1d017dcd1a3810a, 0xd19bdc67d18987ae, 0xd180f4c8d16848c6, 0xd13d374cd0f681c5, 0xd0f1e3ced0d97f4b, 0xd0c61a14d0c5e1fa, 0xd0c489d6d0b713eb, 0xd0a7dc03d093714c, 0xd02c0796d0165d44, 0xd007b084cfb1e3a1, 0xcfa5502dcfa22898, 0xcfa0bb83cf94e5a2, 0xcf7f9fe3cf723e90, 0xcf688cedcf602a9d, 0xcf534257cf392791], fw [0xdcde0e19dcd18bd3, 0xdcb5c1bbdcae251d, 0xdc929356dc8a8075, 0xdc843b31dc78b4eb, 0xdc539715dc408b3d, 0xdc390c1cdc24e35b, 0xdc16927ddbd5f6b7, 0xdbbffddedbb2c0ac, 0xdb926372db743972, 0xdb6ae10adb427e17, 0xdaf196eadae33891, 0xdac450d0daaa401d, 0xdaa3c79cda5598ea, 0xd9f05417d9898e12, 0xd9839495d96f581d, 0xd969611fd96793d8, 0xd94b6d25d8f9cd48, 0xd8ee3745d89e0ea5, 0xd86c2351d85e3534, 0xd8408e1cd83ed408, 0xd82845aad7f587a4, 0xd7e2491cd7da7882, 0xd7ce757ed7c109c5, 0xd7b908b6d7a6eda9, 0xd793353dd7818384, 0xd7700c6ed764a0ad, 0xd719a594d6d8ef0f, 0xd6b5d937d6aa531f, 0xd699d2fdd691119e, 0xd670a301d662f4ef, 0xd5ff8e96d5bf65a4, 0xd5bdeab1d5b38058], fw [0xe3d6001ee3bdfe76, 0xe3b4827fe3ac7668, 0xe3ab355de390404e, 0xe38c3ac9e38bf1f1, 0xe38635bae346be6b, 0xe3180130e304629d, 0xe2c051a9e2ac14fa, 0xe29aca8be2943e16, 0xe275e72ce26b4f90, 0xe259647ae2558777, 0xe23a2a10e2152e7d, 0xe2024c33e1d3cfc9, 0xe1a636ebe18e3630, 0xe18dcc76e18ba0b7, 0xe15ac313e13ba8d1, 0xe1257f29e105bcbc, 0xe0f5d6e2e05df4f3, 0xe05d0032e034dfc4, 0xdfdc9f6bdfd1f784, 0xdfce82f8dfa34544, 0xdf94364fdf939330, 0xdf89d945df5e0d6d, 0xdf5ac828df4f1d5c, 0xdeda36f3dec8cc18, 0xdeb71ceddeb50f15, 0xdeab1b64de83f1d5, 0xde38265ade2b6267, 0xde25ecbfde191e53, 0xddea8669ddde202e, 0xddc83a66dd548706, 0xdd52b88fdd47e872, 0xdd20204bdd09363e], fw [0xeadb3f05eaa85967, 0xeaa2a968ea85d17d, 0xea41e5f3ea31a093, 0xea0c1cf0ea099cd2, 0xe9ec1911e9da38d1, 0xe9da047fe98ea0f0, 0xe9778b17e95e79a6, 0xe9456c40e93c03ce, 0xe939b787e9226085, 0xe9165f90e8ff0b99, 0xe8fc0315e8c25886, 0xe8562a42e84647ab, 0xe843ab54e81dc76d, 0xe81b3f97e8168584, 0xe813a140e7fcbf81, 0xe7ef5abfe7ea1b7d, 0xe7cc584ee7b7f5e6, 0xe79e7dc2e78cb47e, 0xe783de66e776eba5, 0xe767213de73716f9, 0xe6ec1915e6d1bbe7, 0xe6c8190ae6ac4d18, 0xe6a5b475e698e190, 0xe6670dcae644a37f, 0xe64269a1e6240f9a, 0xe601069ae5de63e2, 0xe5af4807e5a77b9c, 0xe59eaea8e52ce19b, 0xe50b2b1ae4e495f5, 0xe4d2a9bfe4b28404, 0xe4a71d8ae468c367, 0xe41551e6e3dda874], fw [0xf1d619e3f1a4dcaf, 0xf18b8857f130a367, 0xf118752bf0efd257, 0xf0c4670cf0ab30fb, 0xf09fd4f3f09ad4b0, 0xf08ba721f078d2b5, 0xf06d9d68f06a3757, 0xf055db7ef0454e3e, 0xf0314af0f01943e0, 0xf00fa901effe02c8, 0xefeebc6befcc91dd, 0xefc97134ef4fbd76, 0xef3e0750ef253622, 0xeeeff5b6eeee2dfd, 0xeee4858ceedc4da1, 0xeed88455eeb043d3, 0xee98780dee5b5b74, 0xee1f06a7ee1b0710, 0xee1272efeddd0914, 0xedcffef2edcbeffa, 0xedc9298bedc41aa7, 0xedc34f74ed9d1376, 0xed7606fded7457cb, 0xed4bd9f8ed2c9811, 0xecf35939ecde4b81, 0xec8e3f00ec86b2c2, 0xec26448aec249e56, 0xec002472ebec6b24, 0xebdc0325ebb84f22, 0xeb47c8e3eb46663a, 0xeb07af9aeb060fc1, 0xeaf01a19eadcc3bf], fw [0xfa55095afa5262d9, 0xfa39ae5cf9bfa3a7, 0xf9b6fa1bf9a8b2fc, 0xf97a51eaf952ac47, 0xf8e6b64ef8d3ec0f, 0xf8d13c6cf8a780cc, 0xf887b5cff8852d1f, 0xf84f913af84e463d, 0xf841a45cf82cf5d6, 0xf7f07dd2f7ec2502, 0xf7e8d1e7f7e772ed, 0xf7d0611bf7bb1c02, 0xf7b0c506f7a089c4, 0xf787c630f7380b3d, 0xf733e54bf729f6b3, 0xf71b2fe3f7001878, 0xf699d4f4f67089fd, 0xf6485bc1f63a26d8, 0xf6145725f6037049, 0xf5e6a538f5d816da, 0xf5d7edc7f5c8a249, 0xf550a1a7f52b4616, 0xf5183147f503c8b9, 0xf4fe3e7cf4d5f431, 0xf4d5d14af477b249, 0xf44bc9a1f435181f, 0xf42c1a93f3cadb86, 0xf358485df35829e7, 0xf3456c96f2fcbc71, 0xf2b78898f2b47376, 0xf294b156f26323e0, 0xf1f2a9d7f1eb97d9], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffd58e7e, 0xffbc4615ffb8a620, 0xff99df0aff897ac4, 0xff85ea14ff72c25e, 0xff6b1626ff54a36f, 0xff4e7df1ff14cdf7, 0xfee0a378fe7cf3a4, 0xfe551bd1fddc288d, 0xfdd0c9fefdb97a62, 0xfd7890a2fd71b2cd, 0xfd6d4e31fd4f3b35, 0xfd341943fd1ef240, 0xfd1b18e4fcedabd8, 0xfcd5b3b6fcc5c180, 0xfcbe5a69fcbae5f4, 0xfcb6bc12fcb33e7e, 0xfc5e3862fc5e3656, 0xfc5bee2afc518a35, 0xfc2485cdfc1db028, 0xfc162d94fbdb0659, 0xfb8f33e7fb7e6348, 0xfb7dfa79fb56531a, 0xfb26372efb25a14a, 0xfb23dc6cfb10f213, 0xfaf5ad84fa883a42]]
def HTl7 : List ℕ := [fw [0xc68c86e0c630dc6, 0xc37e63c0bf3f96a, 0xbe5e4870bbfc236, 0xbb8ba830b6ddbb3, 0xb3259f00aef2159, 0xaec9b490abfc70a, 0xa9b40740a6f7103, 0xa1998d40a161d71, 0x9b67664098a5ae9, 0x9390c4409098916, 0x8b7fcd0086a84ad, 0x8330f210814faa5, 0x813f99f08126b8c, 0x7c161bd07b324ca, 0x7b31ac107a0f71a, 0x77403f20752b00a, 0x74351d906f1b151, 0x6a715d8062d0105, 0x57fd78e057e4b57, 0x53640d405206caa, 0x49c995e04753df0, 0x3f3024a03d25087, 0x3a350200377042a, 0x37119f903683839, 0x35d955d035d0247, 0x2e8ecfe02aa6b22, 0x28152320280d678, 0x23fdf7e022cf593, 0x1d9be700199d0a5, 0x182af160179f4b2, 0x1334b2301069783, 0xc31f3d0049b1ef], fw [0x1921026618c45e71, 0x1898f1a31852bc9b, 0x184b783d181a1efc, 0x18001d1917a4dc57, 0x178ea2f817625996, 0x173ee3e216f7a7b3, 0x16f5a35816ec7478, 0x16227c6b16178600, 0x15b9f1ea15815d36, 0x156a0b7b15623efd, 0x1556c56d153cba32, 0x149afb25148b17c1, 0x1451ef0a1448fb75, 0x1442c646143615a8, 0x13d52c9913c6e3fb, 0x136a2e6f130205ac, 0x12bf3a9b12a0aec1, 0x129cf741125297c5, 0x121aab2f12107124, 0x11ffa5dc11a76583, 0x117b1348116c6003, 0x10f41e7910e23b1b, 0x10a9f30c0fa8ead3, 0xf6f22200f05f577, 0xed931420e9bfb33, 0xe357d6e0dd3e79c, 0xd9c6ac80d8d9655, 0xd7045340d5267fa, 0xd0c4b7f0d098b5d, 0xcf3f41c0cf13302, 0xcdda4650cb90b74, 0xcb0c24c0c9bd85d], fw [0x241fc31923f7466f, 0x23bde0ad237069e9, 0x2340cf9523301fbf, 0x232aca9c232a8b0a, 0x22d8984022cb5f3d, 0x22be879e22ad998d, 0x228f2d24223bad92, 0x2230b127221e3641, 0x2217473721f3c625, 0x21c889e921944dd4, 0x213780b220e240c3, 0x20d49ad520b9c31e, 0x20ae5dec2057b275, 0x204ed5e0201ec092, 0x200b0ae61fad2ec3, 0x1fab150e1f97321d, 0x1f7f28ab1f1d378a, 0x1ed7ee211ebcb3a6, 0x1eb9aef01db89bae, 0x1daca3e81da4b5a4, 0x1d592c481ce1946a, 0x1cdd46a51ccacb3f, 0x1cb2e69a1ca789d7, 0x1ca22f551c86055b, 0x1c214d271bd531a1, 0x1bd462ea1bbcd635, 0x1b9928931b959afa, 0x1b783b911a81ae35, 0x1a371d451a321dde, 0x1a2f6e4419c3877c, 0x19bccfe6199b96f3, 0x1997855e1963f658], fw [0x30c5836f30c467f9, 0x302a5f883001f98f, 0x2f887ed32f57389b, 0x2f4e43fc2ef320fa, 0x2eac24172ea1777c, 0x2e8920812e80b549, 0x2e52eb432e472f71, 0x2e3eb1c52e0f6cc3, 0x2dfa6ce02def4be5, 0x2d7829462d41d804, 0x2d1623852d01b059, 0x2cf40adc2caf9786, 0x2c6b94eb2c501cc7, 0x2c3a34bd2c020ab3, 0x2be1feb42ba165c6, 0x2b6579b92b308be1, 0x2b2da0622b1cab7d, 0x2af576582ac8da98, 0x2a7ec87d2978b564, 0x293e15f7291b0cf7, 0x2910ec7a2891b6ae, 0x287bc63e286b47f6, 0x284f90f628428766, 0x28339fc1280ded72, 0x27f217be27d62b86, 0x27b22ff727982109, 0x274b106226f93558, 0x26cd19dd26a2c0ae, 0x26332c9b2592b85b, 0x258555ed2575ce15, 0x2553b372254fdf4b, 0x2536ad022528b666], fw [0x3d47898d3d14748c, 0x3ca1d55b3c945847, 0x3c8da7623c84caac, 0x3c4f14483b8d7e94, 0x3b60efa63aede6ad, 0x3ae774983a813c15, 0x3a76c2833a61bb6b, 0x3a24d06139d3a935, 0x390468d038e0d064, 0x38cceffb38a867e5, 0x38674d943860fb7f, 0x384c04a7384b8f69, 0x37effa8e37ba2281, 0x375ab93936ef002a, 0x36d4fe47369d275f, 0x36524057362bf04d, 0x3616b52c361202d5, 0x360469a235e7ca97, 0x35ca0072358ce65a, 0x35670433355cddf0, 0x352b8de8351651f6, 0x350658f734dc2490, 0x34d69acc34504995, 0x3447ab823416f634, 0x33e7510033a9d7fa, 0x338af65e3327b4d8, 0x32f2a4c532e54cae, 0x329d439f3269c3d3, 0x321b2a91321225c1, 0x31ece47b318bba69, 0x31529e76314a03d9, 0x31271bf4311f6987], fw [0x484edd7e4812f725, 0x47b27a2b47aae6f3, 0x4779b2de473f7fe3, 0x46b792d4468a4c5f, 0x463690954620a383, 0x45f3fcb145ed1eab, 0x45be853245924fea, 0x4587742c4585465a, 0x4577a1dc451ec8ff, 0x44f3158d44d913aa, 0x44cd67de44c6a635, 0x4477bd8d445a371b, 0x4449f52a443ce147, 0x43a6284a437bea9d, 0x434a917c430edc07, 0x42d7b1ff426f5642, 0x426f039e425e34fc, 0x41ad796e41626f43, 0x415445a741165496, 0x410592554101765d, 0x40f46c1a40ead05b, 0x40692f023ff33e12, 0x3fd2e3993f603d0f, 0x3f5a062b3f216ef8, 0x3f1397f63f0b7240, 0x3f0b67fd3ef1705d, 0x3ed3fdac3eaf8d97, 0x3e9aefca3e384b53, 0x3e2924813e1e4970, 0x3e07039b3dfdeb26, 0x3de76d033dd4daa9, 0x3db4074c3d959c22], fw [0x526381b9525e4c7e, 0x52002b0b51f98594, 0x518bc1fb5180c0d7, 0x5156ed5e50f22f1a, 0x50e296b250561e01, 0x5035ca20502f693b, 0x4fd602574fb18ed1, 0x4fad1d044fac90a0, 0x4fa1cc9c4f994927, 0x4f5c424e4f25ddb5, 0x4f09a7b84ec7eb33, 0x4ea2083f4e955d6a, 0x4e92acfe4e6d4465, 0x4e69dae84e624792, 0x4e36c9ce4e209627, 0x4deb7bb34dd78a51, 0x4d9413f24d4b82b7, 0x4d1392f34cc0ed05, 0x4c76a9314c5d3d53, 0x4be5f5e44bc3743d, 0x4ba382444b7a5823, 0x4b3d2bd44b297b26, 0x4b1549994ad573f6, 0x4ac12dce4ab6dfe2, 0x4a923d6d4a8ae569, 0x4a8496f84a61993a, 0x4a408b484a36c9d0, 0x4a19822349c9eb84, 0x49c1a94549b0ea4e, 0x498a69194922046b, 0x48f6c4974885a118, 0x486edc16486188f3], fw [0x5ef3b9c65ecb839e, 0x5eb959225e7f27d6, 0x5e5282285da267fb, 0x5d9d5e8a5d934f57, 0x5d6250e95c88e87a, 0x5c71b3b25c2264eb, 0x5c1e67e95be29ab5, 0x5badc9835b6be375, 0x5b4f212b5b1a69b9, 0x5b17a8565b12c394, 0x5b11d38e5abee2af, 0x5ab1a5a05a166188, 0x59c789a0594d09c4, 0x591c47f658db9f0b, 0x58d43d6658cab329, 0x58baf54558677b9f, 0x57f388ae57d6c705, 0x57cfa9e157cf648f, 0x57be1ece57b5bb3d, 0x5797a62d575c3b02, 0x5735dcad56e29450, 0x56bb8e575659c694, 0x56170c8856052a3c, 0x55460e1455300509, 0x55220b7554df682f, 0x54d5d86f545cde1c, 0x544c1c1c543badfd, 0x5416a48553f64068, 0x53dfe653539aa665, 0x538c8287537bb73f, 0x530cbf6652dbb103, 0x52d351f852b28baf], fw [0x6cced8646c79e1d7, 0x6c33bc816c2063e5, 0x6c0b4b026bed7c70, 0x6bc3bf4e6b204cd3, 0x6a966ab26a8cfddd, 0x6a7865ba6a012072, 0x69dc026769cba259, 0x69be98c96962a70a, 0x695fc69768b9bf57, 0x6883105f683dc137, 0x67f8117567b55205, 0x679a115e6752e3c6, 0x6727a40365fa0830, 0x65e46d3565a4ff71, 0x6585e138653ae926, 0x6539f2106539ba71, 0x65154e7465049bf4, 0x64f1cad864c1ffd9, 0x64a55a9064800966, 0x63eca5df63d233a3, 0x63783e8763636277, 0x635da3d06335c7d0, 0x62ca332062aef777, 0x629fcb5b6233ff35, 0x62281fd161e34649, 0x61cfb50961bff34d, 0x61a2631c613f1ae9, 0x6113438060e8e73e, 0x60a458a86061d38f, 0x6047d1ac601d72f5, 0x6017458c6003f409, 0x5fcc95f85f524ec3], fw [0x79742ddf790c1c8c, 0x78c1353578b1eb2d, 0x7892b03d779966ff, 0x7763dbfa7759207c, 0x7730589a76866658, 0x7621ae1a75b93e77, 0x75738186753647a2, 0x751c901d74e6178a, 0x74e0061774b895d4, 0x746c681a743cd5fb, 0x7429b3477420715c, 0x7415397a73fe4d4b, 0x73c7b80f739d2bb3, 0x7391c3f673840cd1, 0x7369af0e72f1041f, 0x72e229d972c6153c, 0x72c376ff7288cd08, 0x7257757b72189763, 0x71d2c8fc7185ca8a, 0x717c38ad70dd6559, 0x70a911c0708bd88d, 0x707f1f96701e6ff7, 0x6ff54aa36fd0d0fe, 0x6fb5de666f61fd81, 0x6eedf5b96eea7541, 0x6ee9ba876ed83d5d, 0x6e88690e6e20546b, 0x6df5f9066dcd0a80, 0x6dc4b5886db36339, 0x6d9ccc616d7eb9dd, 0x6d202c516ce48b90, 0x6cde71ef6cd688d5], fw [0x85712a27856c8485, 0x84cee95e84a67741, 0x8473ebd083bd1052, 0x83b9e1a783b711ca, 0x83ae9899831cd6f2, 0x82fec9a882f0c00e, 0x82e7be6582d3edf9, 0x82cf4821827dd9c1, 0x82727bb8826c2e1c, 0x820faec2820aa8fe, 0x8200c70c81c2c85a, 0x810aeb2c8100fb1e, 0x80fb3d9880dd6b01, 0x80c0e42380b89c98, 0x80a8b01280909742, 0x8007b1e07fe28a4f, 0x7fd0d6a67faed162, 0x7f4eb1497f25efb6, 0x7ef254237ed52e79, 0x7ecfc6527ec519b7, 0x7ea177267e94f28e, 0x7e271fb27df8692c, 0x7dc89a1e7dc5d859, 0x7da651f77d876849, 0x7d71d04c7d5a0480, 0x7d497ace7d4201e2, 0x7d39ae8c7d1e0260, 0x7cd379d47c025705, 0x7ba0e1c47b9c196d, 0x7b48c6e97b00f1a8, 0x7ab77be37a28fc0a, 0x7a2479487a21b98e], fw [0x90147ec3900ebe61, 0x8ff335f98facab35, 0x8fab129b8f2f147b, 0x8ed7ebae8ed7b3e0, 0x8e8abf948e7f0cef, 0x8e628fe48e5bed8e, 0x8e46f9c58e36deaf, 0x8e34d33e8df7efcf, 0x8ddf75088dce9781, 0x8d826a778d73d2d8, 0x8d24c8e28cf66986, 0x8cef351a8ceb5b74, 0x8cd7a22f8cada955, 0x8ca58c898c539b0b, 0x8c1834878bc42bd6, 0x8b84b9d78b8491e1, 0x8b4ec3058b3d9302, 0x8b363ab28aa4de50, 0x8a82efc78a71f8f5, 0x8a2b8e748a271b14, 0x8a169c588a119758, 0x8953f4278932d111, 0x89303b6488bb9146, 0x88812ea0881d1c43, 0x87aa67b6878ea085, 0x8773df758712a265, 0x870ec63986bde93c, 0x86941be38662f736, 0x8653ad038642b798, 0x863b9f4c8610c20e, 0x85fbbbdf85eac24f, 0x85db7db98580802b], fw [0x9c1285469c040451, 0x9bb5bd379b85bf2f, 0x9afca3889ae910eb, 0x9ad5f5419a94e1b4, 0x9a57b06e9a1638c8, 0x99627d7f9952d868, 0x991706a298fddd38, 0x98e3d59998c3ee32, 0x98af0faf98a0890b, 0x98852b2e987c97f4, 0x9851b36b9813ba11, 0x97fbf92a97c8e358, 0x979d55199769fe9e, 0x97388e4c9735f156, 0x970f9fc6970a3556, 0x96a731aa968e57ed, 0x965350c5961fe9cb, 0x95d976a995d40abd, 0x9593374a9592b5e8, 0x958029d89516b7c8, 0x9510fb30950622ba, 0x94700d219444ecbf, 0x940822e893f304b8, 0x93df931c93bcb52e, 0x939ce63493987bc3, 0x9395753a936b351b, 0x9368348992e1c278, 0x92d2fec192d299fc, 0x92980e2e9264ee11, 0x91a11bf2910f078c, 0x90ef798190cf72c3, 0x909b49479024e8cd], fw [0xaacb1526aac84b57, 0xaac259b6aac16ada, 0xaa921827aa7e289d, 0xaa6dbd4faa31f40e, 0xa9b9d29aa928d715, 0xa8eb7d86a8652788, 0xa8144a8ba8118193, 0xa7e79d44a781ea86, 0xa72d3c58a701f29b, 0xa6df6f32a6adec09, 0xa67d68cfa5e82a20, 0xa5619aaba515ac78, 0xa4ed26aaa4c8921c, 0xa4a40306a49130ce, 0xa4724f32a4556159, 0xa42a4f48a3d22f4d, 0xa348ccfea2ff0860, 0xa2b8469fa25d70b0, 0xa242d76aa1f54543, 0xa11a4f4ea0ffcf46, 0xa0fca09ba0472861, 0xa046d464a027acb3, 0xa0168d1ba0118914, 0x9fc9da379f497ff0, 0x9ebef1779e85e9cd, 0x9e462dd09e3dfc8c, 0x9dedc5159de4c344, 0x9dd356369d1feea6, 0x9d10e7ff9d0236cd, 0x9cc6c1db9cb337a0, 0x9c8ed4f79c42c2eb, 0x9c40294d9c3af412], fw [0xb4c1966ab4b307ca, 0xb47d0916b478b04a, 0xb45f45e1b43e35d4, 0xb3ec9ac2b3eb5902, 0xb3d116e1b359bfe7, 0xb35361eab3396007, 0xb333e123b329049f, 0xb2d7ca69b25976bc, 0xb24d912ab23d15b7, 0xb1ff6870b1e7f01d, 0xb1e39588b1cd9951, 0xb1c119d9b1c0a7d4, 0xb187abb3b14ce261, 0xb107ef9cb10173ea, 0xb0d8342eb08575ca, 0xb034c8afaf843b2a, 0xaf6b4cceaf4e511e, 0xaf494e59af4855a9, 0xaf174cb1aee1b885, 0xae9d327dae777bad, 0xae6b9628ae532db2, 0xae41bcc3ae3bc14e, 0xadf6c5a5adf40447, 0xad698dd3ad573db7, 0xad284600ad0c1a99, 0xac7db971ac71d36f, 0xac61a920ac524c94, 0xac406febac33448d, 0xab9eac82ab7d7c63, 0xab752a5bab653f14, 0xab5256b1ab444977, 0xab1bf46faae51709], fw [0xc00859e6bfe2d367, 0xbfbc2b0bbfb087c4, 0xbf7cadb7bf4306af, 0xbf3532f9befc8de1, 0xbed83be8bed37866, 0xbeacf6c1be6fdfc2, 0xbe1cda50be11db2e, 0xbe08e494bde4c30f, 0xbddcf8f5bdcba78d, 0xbd97e869bd69f415, 0xbcf32907bccd90c2, 0xbc10d3fabc0be322, 0xbc090e04bbe0aa0c, 0xbb88ecc4bb2083a1, 0xbaba0cedba8a9e65, 0xba5987cdba4e3640, 0xba402f21ba3ec490, 0xba1a2342ba15fc21, 0xb9ffdf87b9d10805, 0xb98660e0b96db8bb, 0xb92cb696b8f87c2b, 0xb8c8961ab8bccfa2, 0xb895e125b8504dfa, 0xb808e73bb7fd92f9, 0xb7ebe7d0b7a9b214, 0xb762640eb74b463e, 0xb7269499b6ef92e9, 0xb6a53c73b678060a, 0xb5d21c20b5c66e70, 0xb5a3904db5840715, 0xb56ee138b54caad6, 0xb537afdeb4fba934], fw [0xcbee6110cbbfee1f, 0xcb71b1e5cb398499, 0xcb2bf38ccb155119, 0xcad0e24ccac38291, 0xca59c869c9f05ba4, 0xc9c2f7dfc9c00ca2, 0xc9a95a21c9950b88, 0xc977f4b3c9760381, 0xc95172a9c91d34b7, 0xc89e3194c8968c6b, 0xc88eb3c8c827d5fd, 0xc80b0a4bc7f6ed7b, 0xc7b07c43c7919d39, 0xc71b41a2c718fff7, 0xc6fc918ec645d90a, 0xc6455055c62edd4e, 0xc5effd33c5544087, 0xc53fd29bc52aa9fc, 0xc528909cc50462dd, 0xc47758e5c3ba6783, 0xc38f6006c35f89c1, 0xc34efbb0c34ada8d, 0xc33ed5ccc32ae914, 0xc30eb0fac3084d8b, 0xc2a7107bc28fced6, 0xc270b09dc2282cc7, 0xc21e54b9c1dc039c, 0xc1d3e98ec1a4d284, 0xc1725021c114ee41, 0xc109a9d2c0be98db, 0xc0bd1c1fc0b2ab70, 0xc041c754c0412b1a], fw [0xd8b816b8d85823fe, 0xd840be7ed790f534, 0xd7818384d76c0ca5, 0xd74565b0d692c92b, 0xd632b2acd60e2970, 0xd5ff8e96d592ad5b, 0xd511869dd4dd5422, 0xd4aaa8a9d4a8d8e5, 0xd43f28c3d41b27ff, 0xd4199944d3dab405, 0xd39a3e6dd3467257, 0xd331c32fd3248da2, 0xd314db14d2d5013a, 0xd2c17bf0d25e9c42, 0xd25e50ebd24fe014, 0xd2386aded1fde5cd, 0xd1f5c6bed1f3a4f7, 0xd1a1c698d1909026, 0xd180f4c8d1249d59, 0xd0ab25ded0a8c1a4, 0xd07eff59d0744148, 0xd06c223ad05a5482, 0xd02b541bd0091b04, 0xcfe7dac0cfd7fef1, 0xcf5d27bfcee91ff7, 0xceab1893cdf34eec, 0xcdf12344cde29268, 0xcdc834becd5a119f, 0xcd54365ecd50d3f5, 0xcd11de81cd00a344, 0xcccc827accbba063, 0xcbfdaae7cbfd272e], fw [0xe35c2f0ce3180130, 0xe26b4f90e211d6e5, 0xe1c4be2de1ba5337, 0xe192e340e15ebb35, 0xe13eaff8e1266199, 0xe1131bbce1125cdd, 0xe0e13100e0c59153, 0xe0a7dfb7e09967fe, 0xe034dfc4e0259eda, 0xe0167ac4e001fb30, 0xdf58896ddf284b69, 0xdee752badeda36f3, 0xdec8cc18deb50f15, 0xdeac5db7dea2af2a, 0xde404757de2b6267, 0xde031743dddf21fb, 0xddcda298ddc05336, 0xddbc37bddd55dd76, 0xdd1ece0cdca6ce28, 0xdc56702fdc30eece, 0xdbf97e88dbb2c0ac, 0xdbafe91cdb61353d, 0xdb426e2bdae86b27, 0xdae5c07cdae120a9, 0xdaddee06da9a7dfc, 0xda1a57e3da120f2a, 0xda0ac719da013c91, 0xd9f564cfd9e9d18b, 0xd9b3ae2cd96f581d, 0xd94fa35dd94730f6, 0xd938c647d919667c, 0xd9059ccdd8ed4a3a], fw [0xf06db5d0f06d9d68, 0xf035f341f00fa901, 0xf004500fefb1f2c1, 0xef61090deee4858c, 0xeead92c2ee98780d, 0xee83f3ecee3208ed, 0xed9d1376ed910387, 0xed4bd9f8ed083c39, 0xece3d950ecd6d9db, 0xec4a751aec19e3e0, 0xec0f2777ec092ab6, 0xebf566afeb9fb52f, 0xeb46bcf3eb1de890, 0xeac3423eeaa92b0e, 0xea012e21e93c03ce, 0xe8e91504e8b67246, 0xe88a7a0ce884c5a5, 0xe87dced7e872f561, 0xe86f6146e83ba9fb, 0xe82f6f73e81b3f97, 0xe813a140e7f97a32, 0xe7e6baaae7327ef7, 0xe6ec1915e683f86a, 0xe66fd27ee65acdd8, 0xe62e5b00e5c7b82b, 0xe5c42857e58a0b8c, 0xe567ac29e534830f, 0xe4ce6eede4991c01, 0xe468c367e465ae9c, 0xe416a6f3e3fd71ca, 0xe3e24df3e3c5b853, 0xe3854fd6e3806044], fw [0xfb70b932fb56b5e3, 0xfb30fd35fb2e6117, 0xfb21b34efb1f25d2, 0xfb08b944fb05d8e6, 0xfaec72d7fa969140, 0xfa41439cfa3df4e0, 0xf9fb5493f9f00dfe, 0xf9d79de1f9c7a0cc, 0xf9bd4c55f98ce521, 0xf987ccc3f8fc9690, 0xf8cf88e6f8c757a1, 0xf8c5003df8b9c1c5, 0xf8852d1ff86c515c, 0xf84b39d6f750de93, 0xf7280c7df71bdda3, 0xf6eb99e3f667d8ff, 0xf64e7b03f6485bc1, 0xf646b608f600bfdd, 0xf5bf93aff5b6368e, 0xf5aa6a37f57b5416, 0xf56ffa93f4d5df1c, 0xf495f16df488247e, 0xf446320af420c0bb, 0xf403e3fff3e7acbb, 0xf3c7f13af345c9fc, 0xf2e86b02f2dfb454, 0xf2a63215f29ff9e6, 0xf2978e05f23a92bc, 0xf2201cf7f217d281, 0xf20c8d67f201bfdd, 0xf201872df1eb97d9, 0xf1dee367f1907500], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff77c108ff44d9e4, 0xfef88f83fec71398, 0xfe7a173cfe6f0abe, 0xfe551bd1fdcaa0e6, 0xfda5eb08fd7e3a0d, 0xfd1b18e4fd161033, 0xfcecaf4bfcc3e8ee, 0xfca90558fc88ac35, 0xfc636d22fc361e50, 0xfc344f55fc2a11ae, 0xfbf1e7fafbea6cf0, 0xfbb29f40fb84b764]]
def HTl8 : List ℕ := [fw [0xdb61353dd840be7e, 0xd3dab405d1249d59, 0xd02b541bcdc834be, 0xc6455055baba0ced, 0xb74b463eb25976bc, 0xb08575caac71d36f, 0xab9eac82a67d68cf, 0xa45561599f497ff0, 0x9e85e9cd98852b2e, 0x979d55199516b7c8, 0x8f2f147b8e5bed8e, 0x8b8491e18712a265, 0x8580802b8473ebd0, 0x83ae98997ec519b7, 0x7573818670dd6559, 0x6fd0d0fe6585e138, 0x5b12c3945abee2af, 0x58db9f0b57d6c705, 0x5416a485539aa665, 0x526381b95156ed5e, 0x4e92acfe4b7a5823, 0x4b297b26473f7fe3, 0x3a24d06138a867e5, 0x35e7ca97314a03d9, 0x2910ec7a23bde0ad, 0x20b9c31e1c214d27, 0x199b96f3184b783d, 0x173ee3e2149afb25, 0x11ffa5dc10e23b1b, 0xe357d6e0d8d9655, 0xcf133020a1998d4, 0x377042a035d0247], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf750de93f495f16d, 0xecd6d9dbe416a6f3, 0xe1c4be2de1131bbc, 0xdea2af2ade031743]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 11
  | 6 => 36
  | 7 => 22
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0x6405d026
  | 4 => 0x12fe5e8
  | 5 => fw [0xe9315c78, 0xd4336108bb5fcace, 0xa29cd3208701a614, 0x732894bd5c022842, 0x48eb5672300efb00, 0x189778c40029e8d2]
  | 6 => fw [0xfa883a42f1eb97d9, 0xeadcc3bfe3dda874, 0xdd09363ed5b38058, 0xcf392791c8538126, 0xbf99c6dcb89898e8, 0xb1e492bfaa99cb9b, 0xa27c07a39b037e31, 0x94dac9f38e07c02c, 0x86a07e6f8034f558, 0x786a1dce72022eb7, 0x6c04e5ce643d768c, 0x5dad743056942378, 0x4edd129446dc8e50, 0x3e78653535228aaf, 0x2d1e51e1258900fe, 0x1fbd03c11a6ea50e, 0x148e3f350df14a26, 0x6ff7bcb00325020]
  | 7 => fw [0xfb84b764f1907500, 0xe3806044d8ed4a3a, 0xcbfd272ec0412b1a, 0xb4fba934aae51709, 0x9c3af4129024e8cd, 0x8580802b7a21b98e, 0x6cd688d55f524ec3, 0x52b28baf486188f3, 0x3d959c22311f6987, 0x2528b6661963f658, 0xc9bd85d0049b1ef]
  | 8 => 0xde031743035d0247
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
def PTl3 : List ℕ := [0x132320003223]
def PTl4 : List ℕ := [fw [0xca2100115, 0x2040184305021232, 0x1020534001623150, 0x18f2240047301000, 0xb324003d302005b2, 0x1300ab21400cb221, 0x98204007a33100, 0xbd20300802010295, 0x203005a224008521, 0x36204022b3200, 0x193200013213005, 0xb214008120400382, 0x1200992230068315, 0x13232000f20301, 0x9f301005d2310026, 0x21000de34000d931, 0x300d531300a32210, 0x8d232029520500b, 0x3343008d34100763, 0x41006d203011e213, 0x11225001122100, 0x4b33200a13200295, 0x20401df204000835, 0x3000434102072040, 0x1a420400ae350018, 0x9312009921402552, 0x2000aa3240145331]]
def PTl5 : List ℕ := [fw [0x4da204005e35100, 0xf522501722040791, 0x3300077232012b33, 0x100f131207772500, 0x6bb3400004203024, 0xe221072e20307f16, 0x2028631502a4203, 0x4634100c221505, 0x7c20404ab205073d, 0x30605a7204030f21, 0x607bf33000792040, 0x40f60403c424001f, 0xd2060411204040a2, 0x50212203000d332, 0x818304044d61203, 0x6d33007fe20304ab, 0x20401fe32102aa24, 0x3078230601772100, 0x19132101c1306049, 0xf34106f8224013e2, 0x2008153600103330, 0x20b33604df30500, 0xc3231008b3050286, 0x242040c360058520, 0x401a335000212040, 0x3aa21402d0302056, 0x973000ff21006ef2, 0x2057420104be204], fw [0x364313045332106, 0xeb204076f224088a, 0x20403fc24200a921, 0x206b133102ae3600, 0x97232028732001c, 0x2223006135206513, 0x3000c8224005b363, 0x5736100de34103, 0xbeb20073d3050098, 0x321004c350067222, 0x102cc35000c22160, 0x52f21200e4312029, 0x2204049324200582, 0x1206ca20402ef314, 0x45f634046720300, 0x1c3500020202001b, 0x351001a353001936, 0x2017421503273300, 0x4fc251051f320007, 0xab12005e332039b2, 0x60049215004f221, 0x6d303078230503, 0x22407d6b100362, 0x2420139214012022, 0x40366206065db300, 0x63920406be20507f, 0x6613010521401042, 0x1000d9321088d303], fw [0x211202076e20204, 0x4b335018b3400144, 0x20300ff21407f1a5, 0xb533107f16030, 0x13a36000b9210005, 0xe301026f20500c03, 0x1201e720302b5350, 0x23c330062f60401, 0x36360009b226008f, 0x340047c24303d231, 0x3071721201063210, 0x3d9360070e203038, 0x220400f4350015f3, 0x32045e241071f204, 0x7be232018534100, 0x31003052020166, 0x2130169b1300e235, 0x300a834004662060, 0x78224021421400d, 0x3351087021301383, 0x3205d120307de340, 0x1dc32100c036200, 0xf42340391312063b, 0x20400bb35200b235, 0x100ac35200cc2040, 0x62b30407f1a03024, 0x304009735006e42, 0x4041934000f1313], fw [0x14f72405e520402, 0xe636000a930103b8, 0x3200032330021c35, 0x3000520302153510, 0x20f32104f3204067, 0x220408b720603092, 0x401593500201350, 0x77e204011720301, 0xf723101fb353002d, 0x201018d340006020, 0x408eb34001c63410, 0x1f335101f420401e, 0xf362001c23100993, 0x4000f422401e0363, 0x15f33105f262103, 0xc420301a33030036, 0x3200601321059520, 0x4012022101ce3610, 0x20d3130543204008, 0xb340064734006d83, 0x4000223130138331, 0x1d021001b723104, 0xd020401b4351015a, 0x71404d0342014fa0, 0x501fe30301b33260, 0x1a336300f4221013, 0xa303063420301963, 0x5301532030328a01], fw [0x2d6342075423000, 0xe430500de3150323, 0x31302f6213032131, 0x302d035201dd2040, 0x3f7224012a210032, 0x8b530236241001b2, 0x402b320505deb02, 0x44321003b32101, 0xca341055b302009c, 0x321027d33203cb21, 0x401bd331009c3010, 0x86235005c6203054, 0x8303073934000632, 0x4028f313028e353, 0x86234000e221200, 0xc2214078a2140287, 0x326027833001fd20, 0x402d034301392130, 0x5a20401cd33000e, 0xf324034234002a23, 0x13025b323015f204, 0x25a313000a20402, 0xacb430135232011a, 0x321024a35000f522, 0x4037e3210328b210, 0x112230142332034, 0x1205008a20307972, 0x502ce202033a203], fw [0x3ea312009f20406, 0xd620401a521405ba, 0x230019a223055b31, 0x2009a221021d3200, 0x93203037435207a, 0xe62402fb34003912, 0x3025f341039a212, 0x2fa342018421504, 0xa2040364204029d, 0x330039e331034520, 0x40343323006f2020, 0x18220406da304046, 0xf224014d22102cc3, 0x4002c73410084332, 0x32f351000034001, 0x48234014720401cc, 0x2020287321013f22, 0x404df30401473120, 0x37233100ff215036, 0x23310313323011f2, 0x35003c2030290204, 0x5ef314073933002, 0xc4360004223202f9, 0x3630521221034920, 0x4011230502eb3230, 0x2e83300101325074, 0x4a0300fe30101752, 0x402de24200f5301], fw [0x4c1234048a34006, 0x3d204070d3400250, 0x312008b321047435, 0x1016833200852040, 0x1fd20500e0204004, 0x9242045c35200e63, 0x4102f52140093220, 0x545b20044635301, 0x4f7210246305002b, 0x241044436300c435, 0x105f532006202040, 0x4892150285212011, 0x1321000a20503ff3, 0x13006f2100592202, 0x8f215048424302, 0x8b32101e0303021d, 0x31505c4204005121, 0x3f836203532030, 0x2e7205025f33105f, 0xc204081120400ec2, 0x2101112400176220, 0x3dd35303a333203, 0x6a32104f32050123, 0x3200101320025a30, 0x306b432301d72340, 0xf120304eb204002, 0x212026836106ea2, 0x4006f342001a214], fw [0x52636000bf33205, 0x5f3210395231040f, 0x20301fe30502d6b4, 0x2040220303392140, 0x51f31200ed204077, 0xf360040fa5005433, 0x13014a2420149232, 0x53f351053e36300, 0x7a62404c033001cc, 0x22503ad204078420, 0x401fc34101e32020, 0x4963310181221047, 0xe34101bf332013e2, 0x1004d531402ac612, 0x827b20002520402, 0x5c20402be33206ca, 0x205018a214035930, 0x6048b351001e2020, 0x2cc31602bc20402d, 0x67020017202009f2, 0x2104892140160332, 0x25933200de32001, 0x1330001b2030035, 0x210015a60400c223, 0x2015e34107f12030, 0x39320402ee21307e, 0x6204049d36300203, 0x4005032003e4316], fw [0x44321404b321401, 0x7c330065d720024d, 0x205014fa5204f961, 0x3042120400cc3010, 0x67c330018f624062, 0x135102aa31302952, 0x2400e6332040f603, 0x3fb221024d20406, 0x4360007e2130169, 0x63505fb35005f736, 0x103da23505af2030, 0x3d4204021d30101f, 0xa22105db34003d23, 0x2503302040281330, 0x7c136004e420404, 0x7720408422040162, 0x24104d331306da30, 0x5056834102832140, 0xe20407ed360068, 0x7204015d35006d42, 0x200303204069e340, 0x5ab361077335003, 0x6620503852050227, 0x205021f223069b30, 0x405df313044d7140, 0xdc22400cd634014, 0xfa04001230100122, 0x40460204000a203], fw [0x324204019133000, 0xff335008f35003e6, 0x34000cf20401ae24, 0x2053236008b82030, 0x1cc212049c204058, 0x20300d623007842, 0x500cc3150285204, 0x675331019c31201, 0x69730014730204cf, 0x3250147342053120, 0x102de34101fd2210, 0x3292130371214002, 0x2312016124202af2, 0x5045f6140107204, 0x872204015024203, 0x6e201049a204043c, 0x203013a30500fe34, 0x1056632102ef2130, 0x8235000f5351046, 0x620402bb20206562, 0x4020331202f2224, 0x2af204046322402, 0x233210438340040f, 0xa030606204015936, 0x45e340044d2130, 0x2a02200784206003, 0x5324009c34102822, 0x200ff216042d203], fw [0x14fa0300a221, 0x569b40013d2040, 0x3fc3300453340022, 0xa331040b22101593, 0x40002230202e9634, 0x82360038c24100, 0x533140052330052e, 0x33103eb230044da1, 0x3084220505942040, 0x2292420099321026, 0x9204006931307823, 0x40037314074b204, 0x58e306025832104, 0x1d32100403100049, 0x312042332000e220, 0x4020d25401fd2030, 0x50832100ec304038, 0xf21205f933003762, 0x4060b32103b2330, 0x332203004920207, 0x3d304062a360018f, 0xb14022d230060b35, 0x6a022002873430, 0x3e6350019520401c, 0x6313031f23203292, 0x14038e2050842206]]
def PTl6 : List ℕ := [fw [0x3a0203012135000, 0xad205000c703020c, 0x340010731203b923, 0x429b3000133120, 0x1ff63504f3a03029, 0x920400cf6210125a, 0x2014b203004b230, 0x27e220037720404, 0x7734003db3040016, 0x426341037923, 0x2010521304083600, 0x26f35002f6330040, 0x1a60001100001782, 0x41042d73402b3b60, 0x115316052770401, 0x8520401f16410026, 0x3400175242009632, 0x101b7720000c0000, 0x53120501af331012, 0x137002ce33103d6b, 0x3000583040070321, 0x1fe24004f8b6003, 0x6e20404f1b64016b, 0x231029ab61024522, 0x503db306044a2040, 0xb03050100330000, 0x100001ac25004483, 0x16049e3600125a52], fw [0x10f24000d820501, 0xefa140152332027d, 0x2210048000007430, 0x401b6243004e2350, 0xd92250047000019, 0x3420270220044c2, 0x3000484020145331, 0x14432501a234001, 0xf3a6200d522100e0, 0x34001f1a63012920, 0x402c620403ee2040, 0x39235000c2321003, 0xe214012a32402663, 0x4001a12210479340, 0x2fb343003b23502, 0x91312007c3400154, 0x350042db53003000, 0x242b30020a3400, 0x28037002f9343027, 0x42250035224033ba, 0x302702250036221, 0x4a8721025b23001, 0x4713020861401e0, 0xa2304f6b05019124, 0x2015320401e33300, 0x173230262205020, 0xc35003b334003762, 0x401302040189241], fw [0x43731503eb20401, 0xd9221020333001c7, 0x603011435001bd35, 0x2044d206006d6300, 0x339230016f343018, 0x7220028035000aa2, 0x4002f320403c1350, 0x3a3704029b22101, 0x33204010b3210440, 0x320006122102b3b4, 0x125b5202512420, 0x426313012b104021, 0x36050212a6302536, 0x402ec20403c4634, 0x12bf03006221400, 0x1735001987520037, 0x232054c2070048e5, 0x404ce350028a2510, 0x202210533370006, 0x231016333501422, 0x50254a6002a0a60, 0x3f242032523203, 0x1a34302383430378, 0xe40000cb50008560, 0x30287224004f2040, 0x1ffa62012bf51045, 0xe204016734101862, 0x21044c205021f330], fw [0x8d23501c775105, 0x3335000022200265, 0x2020290340005122, 0x1023c320003b3600, 0x23020401c3752025, 0xc634007f216001f2, 0x30016b54004e221, 0x167332012510200, 0xae321012bf04030a, 0xb120000100013b23, 0x4972300011b630, 0x8023401ae225018, 0xda2105333400198b, 0x40044831401bd304, 0x34c605007e23104, 0xdc206000cb530230, 0x20300732060048e3, 0x27860304083400, 0x127a010440325007, 0x1206049e34004d13, 0x6002b6240031c202, 0x12b40502dd32100, 0x12030371b60044c, 0x2040057303006d00, 0x1b2401133320, 0x1c13420065330005, 0xb323030663000712, 0x34015d3200154321], fw [0x6b22100ff31301, 0x35b6002112120516, 0x2050125a6201d622, 0x5003074003172040, 0x2786150338203046, 0xd325039234001b53, 0x3201893400231321, 0x2f3205002c32102, 0x323300225212039d, 0x215046a324021920, 0x302aa703018da410, 0xca0200eb304001, 0xd321009d231045f7, 0x4015620402ec205, 0x95207018032101, 0xa3240015d326008a, 0x3010151603032c22, 0x104ed340025d3300, 0x1fb314053a270019, 0xf331000722001a8a, 0x51012be310137321, 0x1732101f520403, 0x90a610336704012b, 0x402009021300a333, 0x2015a303008cb500, 0xbc340019c34301e, 0x135201fa24204a03, 0x3101f82420042340], fw [0xc4604016230700, 0x293010294615028d, 0x3120216613018832, 0x10072351048a3250, 0x1293130336705018, 0x33260057350003b3, 0x30004232100ad230, 0x42b204005232101, 0x5171300b02100181, 0x30704e2b03033f20, 0x301ce315003b3210, 0x24b33201a231300b, 0x400001b3330000a3, 0x62007c370021d315, 0x99324000836200, 0xaa22104bf340004f, 0x2070048b12001523, 0x21e23102136030, 0x1a8a2100c8313004, 0x7b25010a32001493, 0x60173b410301207, 0x30321018ab5000, 0x48f1201662040009, 0x10000ae224046422, 0x5e35000c13240, 0x1612050048f10012, 0xd3200048404002c3, 0x3101da2210392360], fw [0x45363004d30702, 0xc820300484000342, 0x2320166206007f21, 0x7007532100813400, 0x54c206024f23102a, 0x673102c933204592, 0x404ca2070159320, 0x253a600127a0500, 0x7e35003c8340007f, 0x2140425302024924, 0x1054f37004502040, 0x35860501b232501f, 0x431200c7250017e2, 0x20008b3300073207, 0x6db6102a920602, 0x43a0400c13410317, 0x221005e32102eea6, 0x7120704e63400, 0x175204029ab0304a, 0x5315033c32100263, 0x610048e340044221, 0x33a31200cd00002, 0x42a6001ad22002a0, 0x635044ea03028034, 0xcc21303823320, 0x51732001ffb0501f, 0x922604cc23001d73, 0x200378f50042d632], fw [0x3222400048e5301, 0x2bf500099331011b, 0x2050048f24052530, 0x60127b5100307210, 0xe410001b6214015, 0x1b600220203018c2, 0x6048b2020043312, 0x412a60026a30500, 0x41221034630400b5, 0x220050a350009f34, 0x10035002a43300, 0x66312042d720033, 0xfa03003633200bf2, 0x40055723002a6a63, 0x1b5204010622400, 0xe3304013f3600017, 0x340006b20302d3a6, 0x8cb5200952040, 0x104a61004d30300e, 0x620401c220405003, 0x30021f3400254a03, 0x85b54020a36002, 0x9aa6301f0b50008e, 0x23000fa224007233, 0x2002435003c4a040, 0x2433100a7302015, 0x1a03004233000022, 0x300f72210158323], fw [0x220206054320402, 0x24350003063103e8, 0x2060164b50044723, 0x24e3430378f400, 0x963730127a03014, 0x8204014620300ac2, 0x4300cdb5103c9603, 0x48720400f035000, 0x48501011334101f5, 0x2050272752007c30, 0x600ff22103907150, 0x9821000ed71003b, 0x7603012be0204e26, 0x602c4321035b204, 0xc4b530151b6100, 0x81231010b350008d, 0x2030209321004235, 0x12920601ffa120, 0x30320027270202a, 0xe2070127000003b3, 0x5004fe73002a0605, 0xbc350002c33000, 0xb4b5404812040037, 0x2170149340049124, 0x451304026b3120, 0x32a2050475704015, 0xe20504f3a60007a2, 0x3202ee62404ed350], fw [0x30120400a733000, 0xc7373017d2030104, 0xb230238325005120, 0x3034c615002c3420, 0x17303028b21500c, 0x1321025ca1203c13, 0x4000f03210349a60, 0x30735012630600, 0xb732401263040022, 0x33200b4b02004773, 0xbc321033f6460, 0x160210007e330031, 0xe340016921302ff3, 0x21007234100b2231, 0x9332102f632101, 0x2824004f6b0302d1, 0x2070272a51013735, 0x6e34003785000, 0x13f32100b732700c, 0x4a010336646004d3, 0x6027e22500aa361, 0x47631053120701, 0x2034000a123102b6, 0x241038323103e820, 0x502b423100712030, 0x25ca52000b321014, 0x521001e6221018d7, 0x4005e340006f204], fw [0xa522000f436300, 0x442300047b2300fb, 0x31000e1340018db6, 0x102d360503973400, 0x18ab61014322103a, 0x933001f0b61020a3, 0x7001082310136340, 0x294730049665002, 0xff2210254203007c, 0x3500127b24019870, 0x200c732102426040, 0x99330007b621010, 0x632002a92050030b, 0x230129207028c336, 0x19c20500de36202, 0x7c21400eb3020066, 0x232016323200c460, 0x1052530503463050, 0xc60201f0b30011, 0x4340006d6350432b, 0x6000477350016b50, 0x272b500272a4101, 0x37330018b2300048, 0xe04005c340008d20, 0x4007730301832050, 0x4e93070367b4002a, 0x6751000222103683, 0x41017f20304f3603], fw [0x1da22004e930500, 0xb463100a133001bc, 0x242015033202b120, 0x6004c37000b73260, 0x429b40011b363011, 0xa330004810001f06, 0x202cd3120060203, 0x429b5001d620401, 0x3e205053230501e7, 0x60400f6321051e20, 0x300ea61601187250, 0x16a600116321007, 0x5332023d20300484, 0x1010b2410474206, 0x42d730010b36300, 0x7b72401cc203049a, 0x204008c603005324, 0x2032a20400b22050, 0x1c32040358703047, 0x13500142207006d7, 0x31012e10101bd205, 0x185205006d73400, 0x9163501992420525, 0x30400e7321018c20, 0x400ab30202b37400, 0x135b6104ac202009, 0x6240018e30305572, 0x5000fc6060051223], fw [0x484221013f36101, 0xfc204034b2040096, 0x37000b4730013a32, 0x3005534000933500, 0x208a2000a0321006, 0x7301054da0303633, 0x20001e210008c704, 0x13f340014721000, 0x773210434250012f, 0x21003b7614018f23, 0x202b334003b66460, 0xf53420112331015, 0xbb030170b2400f03, 0x4001f0a51007bb52, 0x177217019a30603, 0x70221037d2040235, 0x33002a9204019a30, 0x40121360004f2030, 0x4a3210381340004, 0xd30401e7a60008a3, 0x41017721401ab302, 0x2a2310001a6001, 0x1f23001a8b3003ab, 0x35003ec302009173, 0x100eaa0203d33600, 0x3ab340006db63012, 0x23620430b5000b96, 0x3102f5350001e232], fw [0x191206027a30300, 0xb4b53000ca6000a1, 0x321001021000ac25, 0x2030421302c72040, 0x3c3400124321026, 0xb340017130103496, 0x50025224009d321, 0x139302041134000, 0xd23003da3400218, 0x2030134370033ab0, 0x5047220304502030, 0x16b510151714036, 0x7b5000cc32003b22, 0x3004ca204004f206, 0x15c210014f73001, 0x6c202044d2050153, 0x2410383204012be5, 0x40139312014d2310, 0x91730004c340018, 0xdb23012572101187, 0x1601a23050243721, 0x4a6a6001ff00000, 0xaf204018ab5300b0, 0x341027c312046770, 0x502de204009b2300, 0x48d22000b4734009, 0x1b63027b34002492, 0x4000b9735017c206], fw [0x129203012b62100, 0x8f22100f834103bd, 0x3030170b40005730, 0x40397241007f2150, 0x15035101dd217025, 0xe604030120501256, 0x310290330023b204, 0x9334004fa31201, 0x12303004763400bc, 0x370018637100c632, 0x1024724002d36030, 0x1a32120037216007, 0x32040302350011a3, 0x2100ea7350071205, 0x479306021260500, 0xdf33100ea7360030, 0xb210390b40033a71, 0x200d034000306340, 0xe57240179312013, 0x4321005b303018a6, 0x100208b5002f8221, 0x4bdb20012bf3101, 0xe932100b462104c7, 0xb5004c2330017360, 0x30527b6000c23700, 0x7634000b9b63051, 0x134000ad20601357, 0x401b1b2403d5204], fw [0x263204006220400, 0x2f3300127a040048, 0xf2000cb303020721, 0x301c7a6004662050, 0x351205014d203000, 0x520101b420302a13, 0x5024533000fe226, 0x48f520016b2001, 0xf0b53018f30101ef, 0xb6402f5370048422, 0x1cd212017c2050, 0x390a6003c324003b, 0x6b160198a3001632, 0x1600fd3300257204, 0x26a31301a560501, 0xc3a0400532030121, 0x3400095206002622, 0x1009932102293400, 0x15430301a023100e, 0xab1300fa350033ab, 0x12012bf2301ff720, 0x39833000e5b5200, 0x48e140535340039a, 0x305022a32100c330, 0x100b732504972210, 0x19b20201a620200b, 0x4b42005822300193, 0x400114360027f240], fw [0x12be230216b5201, 0x6f3200048f5303f6, 0x3050213b64000b32, 0x14221027f2310, 0x16462100e131203e, 0xb205022233001752, 0x21011433000c4a60, 0x411321019120402, 0x5cb6202d933000db, 0x3320531204024720, 0x60208b5100882240, 0x44b646007b62300b, 0x9b6000eaa0501163, 0x30010eb520533330, 0x4850000cd60303, 0x78e20015b6360083, 0x23101f7332012be0, 0x405132040357b520, 0x125332044d207036, 0x9314028834000813, 0x604307040270205, 0x12b724023b22101, 0x25732017360501f2, 0x3130432704007e30, 0x6013a22104a66040, 0x68205011c32103b, 0x6b1203bf32101257, 0x35017d20203c8350], fw [0x48e330020236100, 0xb963400b4b510411, 0x241021130100b463, 0x204c13400118b020, 0x720300eb303037, 0xf2420030b2000153, 0x21051e606033c306, 0x2205004810404, 0x552040085a6000e7, 0x3200349603044ba2, 0x3018220202b53300, 0x48f14047564103c, 0x5320034b20504742, 0x4015b7350281302, 0x151203012be0301, 0x8332102a66300089, 0x20404fe605011b20, 0x4006c32100a92240, 0x7122301a560200a, 0xb3030048e13017c2, 0x4009220402d1204, 0x48e1001b621501, 0xe7312008d2060037, 0x21501b7730009163, 0x400bf230009f3060, 0x417204012f370027, 0x2b6101e131200882, 0x401a420500ce340], fw [0x8340013934000, 0x7421303781000455, 0x2060048e20002c35, 0x7320300b97300, 0x1c100028f205003, 0x8306022036100252, 0x503512070158321, 0xe5a0202c520402, 0x54b54030a7400204, 0x342022935002c220, 0x201fb351031b3300, 0x1b76250119330029, 0xf341028c23201813, 0x6052320203b6b15, 0x24b204006820402, 0xb120401f4340006e, 0x220015bb1304a2b1, 0x302cd31303c4a030, 0x30730012b103023, 0x832000d13060243b, 0x6401a02030308330, 0xed730006320302, 0x42b520251212020a, 0x37103e5a6002ae21, 0x400b6330007b7300, 0x45825001b623202a, 0xb20500b320500c62, 0x3100fe243040d312], fw [0x35c203012bf2100, 0x4a3300151605018a, 0x6140239730025c21, 0x2002920204662040, 0x1b3331002a362015, 0x93430048f0402ec2, 0x24023e34203ee203, 0x4e024204cb20301, 0x5d32502eb20301b7, 0x72402de206008ca6, 0x9220505572400, 0x2c4303024e320019, 0xc30202e320401543, 0x6008d20500ed634, 0x358a60020a35000, 0x46204011530600ea, 0x63400fc705041275, 0x100cda6004542040, 0xf32130425352023, 0xa301031d36000e56, 0x23017f30204a7b03, 0x33ab32043d20400, 0x1a0303b7a6001cf, 0x20404be630038b21, 0x5002522100f03300, 0x34ca6002d520402e, 0xd24003da36004dc2, 0x5025cb5302b0230], fw [0xe573102b120502, 0xa0b23018ab310184, 0x3130125634044122, 0x6018a10101883250, 0x48505033c340026, 0x230017f34300916, 0x5018332502a3221, 0x16b40018030400, 0xbd221023e3620145, 0x34001f5206003922, 0x1010830101b7b120, 0x1ef62002ef330022, 0x43400023321030f2, 0x30048f500406620, 0x30720500b320402, 0x16b61004850404d0, 0x203026b302001a37, 0x10e623003f2060, 0x1562310107304028, 0x8350011222102023, 0x4001f3624027b321, 0x45321015522001, 0xae2240034315024a, 0x2310357b3202a836, 0x42a7620502b300, 0x4ca20600f4321042, 0xdb50025ca02039ca, 0x401cb2040024321], fw [0x37210006422103, 0xb6b1301b83400063, 0x221040e35001fa20, 0x4009935001ab3430, 0x1b202008432001b, 0x2324012630501813, 0x501b33400060221, 0x3220022f32102, 0xad33001792400216, 0xa5103f2325001624, 0x1027b323052c3400, 0x312330003920302a, 0xe2060177216018b2, 0x5000cf6140016a41, 0x2a8321043423002, 0x5d27000edb6001f0, 0x614027a32301eb33, 0x1011862401ca2300, 0x13a20500ce35001d, 0xa22500ff20301ef7, 0x24006733103ee206, 0x14c20201d622402, 0xaab5301c3a600157, 0x340005b36001ef72, 0x502b120700952030, 0x4c7730012b623005, 0x72130198b5002536, 0x303813600127631], fw [0xb1342013733200, 0x9e331004622102e9, 0xb5300dc32002a920, 0x701ca32001632150, 0x64320015821002a, 0x6351004f22101573, 0x50008322100ba204, 0xc70402ef35001, 0x8130401ef76003e7, 0x225029f361016d20, 0x40048503029a7140, 0x1ae231044521301f, 0x372102e9621033d3, 0x4002de2070087340, 0x15b634005933003, 0x6d20404513120013, 0x30300052040371b4, 0x2a230100ce3600, 0x18c20701c3b5001f, 0x3b52008035001f1b, 0x5300dd2300016b21, 0x1efb62006f21202, 0x8723001b163000a8, 0xb600144205054c20, 0x5010730503133400, 0x1a5a020125b6204a, 0x8b03001d26100772, 0x1300c0330047bb50], fw [0x1d24002ae20500, 0xc420103a3705000c, 0x63104f170401ab20, 0x301dd215049e3700, 0x343202039963001a, 0x6203012b101000c2, 0x2037840203ed204, 0x45b616007322101, 0x2bf0102c931402df, 0x320035c204034a23, 0x2000164500a86050, 0x71221041d34003c, 0x9a60012a21304983, 0x4001da24302c6221, 0x306b5404f320300, 0xbe3310408307029a, 0x61503da3700127a6, 0x1000a240029a6140, 0x22830302c9317002, 0xa221008c60100692, 0x120358b62027b350, 0x516204049223000, 0xc60102b373000a4, 0x35001fe230053120, 0x601ba30203bf3200, 0x12bf5400b3231021, 0x2730033ba61050a3, 0x4002a83300262240], fw [0x294635030120600, 0x170401d32030038, 0x30400fca2000cdb5, 0x53a2600118b120, 0x551b3000eab21050, 0x2b40045824005363, 0x30033bb25033ab13, 0x2b333002c071503, 0x81370025cb500151, 0xa210378e5301aa22, 0x4007f21000952210, 0x1cd23101c5221019, 0xa3050048e1202b3b, 0x30049e35004f1b60, 0x1b7623011130303, 0x9a21401363030269, 0x23001f924302a835, 0x367a4101442040, 0x169330035b21301c, 0x2231024035000882, 0x2100ce3700007201, 0x241230040a30202, 0x3a2040016641012b, 0xe430001701012433, 0x1e5216011d3400, 0x371b50007f232001, 0x1635049034000fc7, 0x40048e510191205], fw [0x48f3401ef62300, 0x81330018aa6103af, 0x20401f831600d820, 0x403543410242b210, 0x402400302332007, 0x630500252200378f, 0x300ae2510001605, 0x39d232013020300, 0x48105000160301ba, 0x20302ae204023533, 0x1039835003512060, 0xf72040358b13035, 0x7b53001d320025c6, 0x400f33200238321, 0x30e203029921200, 0x4862401b02300047, 0x651012b502019873, 0x2031d34003463120, 0xcd704008a340050, 0x1340009e33000182, 0x300048e240166207, 0x55330004d32100, 0xb9b0401f0a130062, 0x2210156205022020, 0x400c8332018aa600, 0x2aab5002a5350000, 0x1b200198b5202dc3, 0x7004677040163214], fw [0xdd2210294b6303, 0xe5b62015ba01012b, 0x5050378b42010120, 0x301f1621043d2050, 0x1263120378f42009, 0x2203030234001442, 0x3028d3720014204, 0x3784030047a6301, 0x38303006d615001e, 0x21402f5360042f36, 0x51ea0301186260, 0x1c773101bb240012, 0xb501010461301172, 0x2103d633001c3742, 0x242b20044b63005, 0x1e60503cf340025c, 0xa60024034001c7b5, 0x100d922103e82040, 0x30a63026022100e, 0xb31202e234002c93, 0x1601c3b5201f5207, 0x367b52029473103, 0x3123200d924300f8, 0x2400381350015320, 0x601f362304757050, 0x2c062502ee604036, 0x7b21052770301443, 0x410120341027e221], fw [0xa7312020c32100, 0x7ba62002322000b7, 0x3310136323022a21, 0x34972501143700, 0x2c0b1203fe23204f, 0x220401f9220005b3, 0x21036a3610306631, 0x303323004840303, 0xa3b2402c834103d6, 0xb20012bf02002430, 0x4002921200e73400, 0x2ab2200378e13011, 0x530401ce20401041, 0x1010461502d3a03, 0x1f231012b10000, 0xeaa0304966300399, 0xb64018da60007b72, 0x33f603046e3210, 0xc1304028837001e, 0x7742002a20700b4a, 0x3205162070390b23, 0x8564101a420302, 0xbb332005535000a3, 0x301015170403ed20, 0x502a220401efa120, 0x34c60302e962401e, 0x7b1201413420048f, 0x1302ec2210138350], fw [0x2bf30300cd61201, 0x2be5002f23200091, 0xb2101c93210378e5, 0x16a3002f53400, 0x2aa7040087321006, 0x820702e9b5203067, 0x34006f2020010220, 0x2602040208b3000, 0x8032101a8b500458, 0x2300306732054923, 0xc46340239a120, 0x13c212035771201c, 0xf2050091a2301bb3, 0x210468330017e230, 0x170b5000d124203, 0xc9b2403133060058, 0x210012be52012b50, 0x4034724002d73120, 0x39cb4100b4641012, 0x9221016a204009b2, 0x5003e8207018ab30, 0x26d340010e72000, 0x2122100243300032, 0x20303af33202d320, 0x3013d23002396230, 0x170a30027f23002e, 0x972302a2221019e3, 0x4200842300533360], fw [0x20203025c70300, 0x7c2420048e320125, 0x6240034341013e20, 0x30486630012bf430, 0x1a2312015326100a, 0x4321012322004c82, 0x40038d370026d350, 0x34b2060306b5300, 0xb0340001330200b9, 0xa230525307018d70, 0x3016230502546120, 0xb4a630122212027, 0x9204042a70200143, 0x25008f20300a6241, 0xee3040378e5103, 0x9202012b102023b, 0x23000f2242006923, 0x2042771404742050, 0x3652210378f23012, 0xb50002c9315018c2, 0x501a33410499304, 0x2a4350003072003, 0xe5b5103512040475, 0xb6001ce332006c33, 0x170a60018f2040, 0x3482040119340037, 0x1360019a32100cf6, 0x3402d2220001e215], fw [0xeaa23034520402, 0xe321022e2520215, 0x23200cf72000d333, 0xb32070401a040, 0x40360501a8714012, 0xbf5300e5a62004e2, 0x30272b520177210, 0xab31201a520205, 0x16206028c2160052, 0x340029463402b222, 0x85704022d3300, 0x18f20501b0250029, 0x3213039f21400753, 0x4002642600037336, 0x247230010463503, 0x49a030378504012b, 0x4030089241017e24, 0x303f1330018d7150, 0x1772320468340018, 0xa71400cfa6201c02, 0x403a3616001b212, 0x127a31000e22000, 0xfc646049931300e5, 0x7210253a03005d23, 0xb63040048f510, 0x92207043e203020, 0x3200124320029aa, 0x61008d2070033320], fw [0x49a20502a533000, 0x48f5404dc204012b, 0xf41052c330022e34, 0x30005203010ea620, 0x412351003430100c, 0x4b50006832503da3, 0x50012bb0201aa225, 0x1c0205006432400, 0xed6050135615040b, 0x361004f2050294b2, 0x1049c31201862040, 0x125b030253a0402e, 0x320201f3b610104b, 0x61012b10500bf231, 0x4db302004324001, 0xb424300593210058, 0x31400e9331039f23, 0x2033bb0201b42200, 0xb423201ad243019, 0x125100343320239a, 0x14002c320007b750, 0x27c20400d610102, 0xe235001f83320406, 0xa6001de321048720, 0x603892040551b500, 0x34920300aa24200e, 0xda2301e0a0301d32, 0x200367a600278605], fw [0x1e52320378e0301, 0xf2225022b331033f, 0x606007320500b4b5, 0x2008d326037a2210, 0xef33000e923101d, 0xd232008e25000712, 0x40115312004d305, 0x371760054320500, 0x2c34003e56040375, 0x372015b656043e20, 0x403d3340012ba520, 0x3b760400f530100e, 0x2420223312003e3, 0x210048f320408305, 0x127a630467b2400, 0x4810303702040007, 0x221042f34000c135, 0x10125a6302cc3210, 0x15d3430151645002, 0x83400048f3000fe2, 0x250278b6001d3243, 0x1e262000d925300, 0xba3030378f20047a, 0x20403f3370050820, 0x5007431601f22200, 0x32e33001b522100d, 0x432001fb33200462, 0x201e33400166205], fw [0x274220018a63400, 0x28305015ba2303a5, 0x372047bb3000b332, 0x5039233003784040, 0x12b404031a204053, 0xa23001f830102673, 0x40496b6503a1372, 0x29c230009520500, 0x6621001f16300210, 0x30301383210306b5, 0x1010824103c13600, 0x40e340014fa63018, 0x8343003e2100048e, 0x5000481020482202, 0x115210008ca0200, 0x94340018334300e3, 0x35204ca20501bc33, 0x4850200322310, 0x53c240028d330001, 0x4301006e35003912, 0x4006c3200173615, 0x170641025460303, 0x8d37100da3400437, 0x314007924204e930, 0x401b0240028c2150, 0x360221029a715021, 0xd332004840500613, 0x400b83400092324], fw [0xb635004eb20401, 0xb0260041260303f0, 0x2040251203013c24, 0x2026f33001047150, 0x12bf52042761304c, 0x204034523200692, 0x3054c204017b203, 0x398340031b32002, 0x8a32101d833000fe, 0x220014420703db30, 0x5038f30604ea2030, 0x2673060343203044, 0xd204034020302152, 0x1401b164103ca312, 0x107306016236000, 0x623010016a6100ad, 0x20401a863400cb31, 0x2043d20601a56350, 0x5262040048101005, 0x330008620402532, 0x300252300127231, 0x1b2331051e60300, 0x48e520013305002d, 0x320045fb500164a6, 0x2025034201082400, 0x33fa2100e5751013, 0xc204024b3510390b, 0x30018d63500a6210], fw [0x1e0646, 0x1f0b40025320400, 0x222401b1a630036, 0x23001f834103ad23, 0x2d2300127b210, 0x2a0a010162340020, 0x236001ec230049e3, 0x6101562420099340, 0x4373170125a3204, 0xdc207017c2070037, 0x21404de33001f730, 0x1053a250003d2300, 0x4fb20300f5315024, 0x2b50028234300fc6, 0x300b636004d2204, 0x1a0204003a30300, 0xee31303fb331042d, 0x6310030a61033d32, 0x10035305048f2020, 0x426340011f24004f, 0x870403c1307034b2, 0x7053a2400242714]]
def PTl7 : List ℕ := [fw [0x247160033e6000, 0x18b5000275060033, 0xe54002ba620031f5, 0x2002eb700042a070, 0xdf32002aa62002, 0xeb04000d5020028b, 0x4000020000027605, 0x2a100002b10000, 0x275050026606000d, 0x10600417260044b3, 0x12a700045a300, 0xaf40002c716000, 0xde13003ae040011b, 0x60000df020031f63, 0xb30000ca0400, 0x136070027100003b, 0xb70001ba700046a2, 0x261000031e510, 0x33604000de25003, 0x1f500028a6200010, 0x13210032621, 0x23b30000000000, 0xa3000463200010, 0x6040009724000d10, 0x3000a503002b7250, 0xb1060018b40002, 0x7502000d503002a7, 0x250041330000a105], fw [0x3fa040033e5200, 0x45b200040a500009, 0x2200001b740000b6, 0x4001e2210031e420, 0x146060009000002, 0x9b600034f63003c7, 0x300033f61003ae30, 0x24b70000de0200, 0x1c30400016150036, 0xf6300311010006b7, 0x31f510012b210, 0x2ca03001ea70003, 0x76230034f520033f, 0x500027f040033f52, 0x57030036e1500, 0x30a7000136050031, 0xe54002c703000700, 0x2ca210031e520, 0x1bb30000c100000, 0x36010003b710031e, 0x400034f61001ea40, 0x31f640033f6300, 0x50000004a400000, 0xa700004000003562, 0x3620200422060, 0x12705000ae24000, 0x30000003a700034e, 0x540031f600014604], fw [0x30b30000ca2100, 0xe000000ae500036, 0x1050035725001420, 0x5002d6050005b150, 0x46a70000d500002, 0xf2050036f1500207, 0x50004b620014605, 0x17050033e0400, 0x30b500003b64001b, 0xa62000af300036e0, 0x400012100012a710, 0x306200028102003, 0x6e14003bb04000d4, 0x30034e32002c604, 0x36e12002b60400, 0x33e120002b520041, 0x100002b7050027e0, 0x5003d60300341040, 0xae610036f64000, 0xe605000de030034f, 0x54002e3050033104, 0xc0000030a6000, 0x33f540009330001e, 0xa30002e7050023b4, 0x36f040034e530, 0x23b500029330002, 0x75000036f12000b0, 0x34e520033e51], fw [0x3af62000cb6500, 0x3450400053030010, 0x10000335040020b4, 0x24b40000df600, 0xde12003cb21000, 0xae21002c101001fa, 0x41000bb63003ae54, 0x45a50002d60600, 0x3f205003e6030035, 0xa620005307002a60, 0x30015103003f6050, 0x1bb700009321001, 0x9a400009b6200381, 0x400086040008605, 0x9b21000a40100, 0x18a5000315060004, 0x730001fa400008b7, 0x4002f70300001000, 0x387100001704002, 0xb102002c100002c6, 0x6001fa610031501, 0x32210023a6000, 0x31b30002a102001b, 0xa520033100003410, 0x7b21000ae630, 0x36e420006b63004, 0x4330002e721000de, 0x15000af500008100], fw [0xae200030b7000, 0x121000040b700044, 0x100000af52002660, 0x5003ae53000de450, 0x3ae51003d203000, 0xde050030b2000191, 0x500130000046b70, 0x14a21001d63000, 0x36506000f604000a, 0x350000eb25003af6, 0x3001270400403060, 0x26a700009360000, 0x161600006250009b, 0x320009a50001cb50, 0x1e705003650500, 0x3e6040011000000a, 0xf240005616001ea6, 0xdb63003af510, 0x5627003f607003, 0xf1000029730000df, 0x63001eb400003b30, 0x1bb40004634000, 0xd4050015105000a, 0xe4100345060046b4, 0x29b40000e6070, 0x335060035b70003, 0x6a020003a3000100, 0x47b200046a60], fw [0x4734000863600, 0x37320010705000d, 0xf350014000000a50, 0x50029624003fa060, 0x32a21000af31001, 0xb74000d70300361, 0x2eb300036605, 0x7636003450000, 0x1b710000b620008, 0x6210010707003350, 0x6625002eb050, 0x2fb600018a20003, 0x92040042a0300056, 0x500107060039604, 0x19610000170600, 0x563700186200005, 0x3060029a62000463, 0x5003ae310028a600, 0x447050003635000, 0xae64000570700077, 0x30000d704003c750, 0x42205000171400, 0x972100007240000, 0xb70003a1040035a6, 0x1715002fa320, 0x7210042605003, 0xaf540031f300029b, 0x72000fb640047a20], fw [0x190000006b6200, 0x97350024a51001f, 0x605003a504001800, 0x27e0400302400, 0x2fa050007706000, 0x87340030a400005b, 0x1300422040047b60, 0x2b603000c63100, 0x8735000d5060004, 0xb630013b15003f60, 0x400032300001b200, 0x3b630047320000, 0xdf250024b500016a, 0x70000af230035705, 0x77310012b6100, 0xb61500077350006, 0x7230027e600024a7, 0x1000a62100067240, 0xf7040002a40001, 0x5000000e621002eb, 0x2100407060009631, 0x167300011b6100, 0x3e2030003b700000, 0xb500033602001660, 0x4000573500351020, 0xaf600024706000, 0x4732000573600037, 0x340001a70000de14], fw [0x3e2210008b4100, 0xa405000e731001c, 0x7300044b70000cb6, 0x30040740003c7400, 0xf625002c706001, 0x6a6000123210014b, 0x75000c204002f232, 0x142210045a4000, 0xbb610006b300012, 0x72100061000034e0, 0x3001cb30000ab520, 0x34f04003fa07001, 0xd0000047a6000043, 0x210009b630005304, 0xae23001760400, 0x3fa0300086160004, 0xb21000c735000170, 0x30003100000e6360, 0xc7320045a20000, 0x17130008b7300201, 0x11b21000b713, 0x1f705001bb6000, 0x35b40000b7140014, 0x705003a506000660, 0x5000210100093320, 0x1b100036f02000, 0x7b23000a7240028b, 0x5000097320016b30], fw [0x28100001cb7100, 0x1eb7000126350010, 0x7150026703000c22, 0x10005634000d1020, 0xfb620004631000, 0x620000363100365, 0x36e050000b60, 0x11625001bb6400, 0x18a40001ab630032, 0x6040033e020004a7, 0x1eb60000d4060, 0x18b61002fb62000, 0x1603000fa2000241, 0xeb23000a500, 0x30a500028b3000, 0x1c7500010616000f, 0x724002f603001371, 0x7000f720000b1020, 0x322210013a03001, 0x7b74002e33000413, 0x500040b30001eb30, 0xa103003e60600, 0x32605000de040041, 0xb50000ae600036e0, 0x300182200009b500, 0x16130000623001, 0x6b610045a70000ae, 0x300015b53000e735], fw [0x9b40000c63400, 0x117050042607000a, 0xe51000ae520011b6, 0x2001c3300004a300, 0xb6120001716001, 0x37350017606000a6, 0x230029b500013736, 0x46a50003cb6000, 0x31e5000127310009, 0x634002aa600030a3, 0x2a10000c6060, 0x3e6050043710004, 0x6b50001273200037, 0x400011000010b71, 0xa10001132100, 0x23100003ab30000e, 0x1000008631001172, 0x1000131000117240, 0x4b30002da70003, 0x1b4000163300004b, 0x20001fb62001eb63, 0x1bb21000763400, 0x107040033f020041, 0x7300014621001360, 0x4000662000401000, 0xaf210013637002, 0x7101002e32100346, 0x200107140001604], fw [0xae530044b4000, 0x186250039a700021, 0xb600035b600035a4, 0x1000df130009b100, 0x2e7040047a50001, 0x1b30000d60200147, 0x35000af640008a21, 0x111000033f6000, 0x2d10000176260014, 0x736002f203001370, 0x7000de650007b300, 0xa7300014100004, 0x7a70000e6340027f, 0x20001a710040330, 0x9740000af5300, 0x306400030b400016, 0x635000ab500001b7, 0x6a7000156140, 0xc6210010603001, 0xc3500009b60001fa, 0x700035a610013100, 0x3b7060002a6000, 0x23a610042a06000c, 0xa030003605001360, 0x300076060013b130, 0x127300009b72000, 0x210400146310020b, 0x640012b63001ba60], fw [0x2c6030017b7200, 0x44b60000ca05001b, 0x734001a703001b73, 0x5003af60001f6350, 0xde640029a60000, 0xfb200034f03001e6, 0x2500106130018321, 0xde62000433000, 0x45b500033f030019, 0x7130016b63002a20, 0x30018721002fa700, 0x396030015b51001, 0xd61500187240003a, 0x60000ae43000f605, 0x1c636000df1400, 0x34e020001606000b, 0x105002e7300018a6, 0x177240023b750, 0x311000017725000, 0xa10100263030014b, 0x73000af51000df62, 0x2b605001b63100, 0x2ba60001a6050016, 0x73100157130005b0, 0x500467200031f400, 0x36f600016732000, 0xae54000f62300003, 0x2100196140022b52], fw [0xdb60000a50100, 0x27e25003ae500042, 0x207003aa510047b3, 0x371500303120, 0x13203003cb30001, 0xcb730026b0100206, 0x250039a040045b70, 0x44730001e60500, 0xfa700031f200025, 0xb64000c703003fa0, 0x5000860600217050, 0x11a400013a04003, 0x51000013634002d6, 0x4001f7320012b30, 0x1e723001ba5000, 0x9a30001f7340012, 0x634001bb63001e72, 0x4001ab60001c7060, 0x15102001d713000, 0xa5020004a60000de, 0x420019b51003b705, 0x1d7140000b4000, 0x2ca70001c7310024, 0xb74000e2210018b6, 0x20011623001c7350, 0x29340000d105000, 0x5b21000df6500246, 0x300008706000d100], fw [0x645001ba3000, 0x3af0400396050021, 0x7240034f60002aa0, 0x300332020027f120, 0xeb030023631001, 0x663400156120045b, 0x30000d6050034f50, 0xd5010020b6200, 0x7b700012b600006, 0xb20000af20003ea2, 0x10040b0600346040, 0x82210014b71004, 0x3730000d50500226, 0x400146340026b31, 0x216250027f2400, 0x1d10200291000009, 0xb700040b50002072, 0x4003ab50003aa310, 0x207210031500002, 0x7e45001ea2000106, 0x6000cb70001d500, 0xa506000670500, 0x35b3000073300036, 0xf05003da030027b0, 0x2003cb4000077040, 0x2fa600026b03000, 0x1101001fb630008a, 0x30019102001eb62], fw [0x1c634000c60300, 0x1b100003a1000003, 0x6450008a31002750, 0x1003210000123300, 0x53210001610000, 0xa72001fa600027f, 0x3500021060022b50, 0x3cb70002463600, 0x7100003ea030001, 0x60500156100046a4, 0x3af3000026240, 0x21b620023735001, 0xb6320036a600006a, 0x2000237360016b71, 0x2fa03001961200, 0x42a0500277150026, 0x6030033e50003f20, 0x4002f10000266040, 0x3d6040018623002, 0x6726002c6210000a, 0x600036f030036602, 0x27e64002974000, 0x2363000213200014, 0xa03002ba70002671, 0x6002d603000f3200, 0x17623003ea51002, 0x17200004705001b6, 0x3000056070001646], fw [0x267310042a0400, 0x47b40003b704002a, 0x6040025724002673, 0x50029631000a1000, 0x106070009620002, 0x57250031e600005a, 0x23001f1000012b70, 0x1cb70000910000, 0xc7050004a730003, 0x7050003a73001510, 0x40016b7000086460, 0x1cb21003ab20002, 0x7f23002210100286, 0x2000247340045b60, 0xb100000a2000, 0x23770001fb300014, 0x6070009a70002473, 0x500076160020a300, 0x27625000ca70001, 0x4603000460500066, 0x350007a30001f631, 0x26636001e62100, 0x467400005b100025, 0x6200023b73003c33, 0x24a5000426030, 0x1d6120005657002, 0x3370001c7040004b, 0x6000056040004625], fw [0x274010018b6000, 0x41706002c221000a, 0xf54002d6310020b2, 0x1002b7210005b070, 0x2a724001d105003, 0xb600028b210034a, 0x60000d101002d203, 0x31e30002a72100, 0x2f204001e7200028, 0xb62000aa62001b23, 0x36210033a020, 0x2f6040009a73002, 0x97350027b1200297, 0x32001a7050000b20, 0x26b230002b2000, 0x426060025b620027, 0xe230024b300008a2, 0x30027e02000af410, 0x4b400020b30001, 0x91040034e04000a7, 0x200027e030034e50, 0x28724003ae6000, 0x20623003b7030009, 0x7300007a73002872, 0x50005606001eb200, 0x26331000a106000, 0x6a72003b3040047b, 0x7000277240024b73], fw [0xaf62000df0300, 0x6b600002b500000, 0x220001fb60001360, 0x6002cb01000e6040, 0xeb710014203002, 0x3b600036e6000477, 0x200020a600030a20, 0x8703003ae2000, 0x2e7350017704000d, 0xf64002e731002d73, 0x20000a4000422030, 0x33f040030626002, 0xd73500236340016a, 0x300046b60002f631, 0xc203000df0400, 0x2aa700036e020008, 0x2310022e54002bb6, 0x2001c100000a4040, 0x41750002e706002, 0x8b60001aa60003f6, 0x3003d607002ab62, 0x27103001b32100, 0xe707003c1000013, 0x2040008707000622, 0x5b0300467030, 0x18a700011b70002, 0x9b630019b5000216, 0x23000ca73002e636], fw [0xc605002e30400, 0x27623002b7230022, 0x104001b721000af6, 0x50026634002a7230, 0x1b210022f54001, 0xfa300020b600030b, 0x12003af500025623, 0x73210003a2100, 0x9a52002fb63002c, 0x60500077210045b4, 0x3c350000a7500, 0x1e3200005b06000, 0xfa600031e20001c3, 0x210006a600032603, 0x3cb50000ae4000, 0x97600009a32001c, 0x7210041b700032a6, 0x206050008b710, 0x3f2060024631000, 0xfb7000086030027f, 0x25001bb50002f605, 0x307240047a3000, 0x2f7340003a610030, 0x725002eb73002872, 0x3001d6100029b700, 0x9340000ea21002, 0xf7350028b70002db, 0x63000e703000d404], fw [0x10605004034000, 0x2da03002c2030027, 0xf6400426040040b4, 0x33a60000af610, 0x3f207003f606003, 0x11020031b5000087, 0x4003f2030040730, 0x27f13000250000, 0xe606002b6230027, 0xf030018b30000860, 0x70002102002a6230, 0x45a600031405000, 0x3630000df1600053, 0x50029b61001f715, 0x1f630000de4300, 0x26b7100267060029, 0x6340007b50000570, 0x5003c32100203210, 0x2c7130034e60002, 0xa60500283210004b, 0x700000a500018b70, 0x17210027e1500, 0x161400041000046, 0xb2000137050027e1, 0x20041704000c2050, 0x21030006a40002, 0x86230032a70003d1, 0x3d6050041b30], fw [0x2f632000df4300, 0x3af20003b100000b, 0x1030005100000a40, 0x2000d104003c7210, 0x3e1000039100003, 0x3e0300421000039a, 0x600027f600005721, 0x287210014a0500, 0x570600466030004, 0x7210036401000910, 0x20027e4300082030, 0x5704000de60000, 0xb500000b710000df, 0x150018b200027105, 0x34102000e30300, 0x2fa04000a4060005, 0xb040027f150034f0, 0x20033102002e6340, 0xc7060022504002, 0xd6340003b60003a5, 0x3604000b104, 0x18a300027e1400, 0x9b5200344050027, 0xe130016605000a10, 0x4000df05003ea700, 0x21050033405004, 0x7b50002c61300302, 0x200007a500047a40], fw [0x2e1000, 0x9a72003e621000, 0xe7050009b30000d4, 0x1001f2300016b72, 0x3d6060020b7000, 0x3c3400027f050029, 0xb30000e603001610, 0x11b40001cb040, 0x361020030623000, 0x2b300023b70002fb, 0x61000c604000ae31]]
def PTl8 : List ℕ := [fw [0xf630000f5100, 0xf620000e540000, 0xe5000006010000f0, 0x4000010100004050, 0xb500000e01000, 0x70200007030000f, 0x100006040000505, 0xf140000e6300, 0xf240000f500000, 0xf020000f030000e3, 0x40000e040000b520, 0xf520000404000, 0xe610000e6400000, 0x4020000e03, 0xf21000050100, 0x1050000e620000, 0xe140000400000010, 0x2000050200004060, 0xf320000103000, 0xf640000f650000e, 0x320000e020000f60, 0x4030000f5300, 0xa600000f340000, 0x10600006240000e2, 0x40000f610000e520, 0x4010000e65000, 0xe210000f3100001, 0xe600000503], fw [0x5060, 0x5040000500000, 0xe3100001040000f, 0x540000e530000e51]]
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
theorem h_3_0_2 : span (Z 3) 2 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 2 0 = true := h_3_0_2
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
theorem h_4_60_1 : span (Z 4) 1 60 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_13 : span (Z 4) 13 48 = true := @span_join (Z 4) 12 48 1 h_4_48_12 h_4_60_1
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_0_61 : span (Z 4) 61 0 = true := @span_join (Z 4) 48 0 13 j_4_0_48 j_4_48_13
theorem z_4 : span (Z 4) 61 0 = true := j_4_0_61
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
theorem h_5_696_3 : span (Z 5) 3 696 = true := by decide +kernel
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
theorem j_5_672_27 : span (Z 5) 27 672 = true := @span_join (Z 5) 24 672 3 j_5_672_24 h_5_696_3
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
theorem j_5_576_123 : span (Z 5) 123 576 = true := @span_join (Z 5) 96 576 27 j_5_576_96 j_5_672_27
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_315 : span (Z 5) 315 384 = true := @span_join (Z 5) 192 384 123 j_5_384_192 j_5_576_123
theorem j_5_0_699 : span (Z 5) 699 0 = true := @span_join (Z 5) 384 0 315 j_5_0_384 j_5_384_315
theorem z_5 : span (Z 5) 699 0 = true := j_5_0_699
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
theorem h_6_2244_12 : span (Z 6) 12 2244 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2256_12 : span (Z 6) 12 2256 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2268_12 : span (Z 6) 12 2268 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2280_9 : span (Z 6) 9 2280 = true := by decide +kernel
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
theorem j_6_2232_24 : span (Z 6) 24 2232 = true := @span_join (Z 6) 12 2232 12 h_6_2232_12 h_6_2244_12
theorem j_6_2256_24 : span (Z 6) 24 2256 = true := @span_join (Z 6) 12 2256 12 h_6_2256_12 h_6_2268_12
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
theorem j_6_2208_48 : span (Z 6) 48 2208 = true := @span_join (Z 6) 24 2208 24 j_6_2208_24 j_6_2232_24
theorem j_6_2256_33 : span (Z 6) 33 2256 = true := @span_join (Z 6) 24 2256 9 j_6_2256_24 h_6_2280_9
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
theorem j_6_2208_81 : span (Z 6) 81 2208 = true := @span_join (Z 6) 48 2208 33 j_6_2208_48 j_6_2256_33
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
theorem j_6_2112_177 : span (Z 6) 177 2112 = true := @span_join (Z 6) 96 2112 81 j_6_2112_96 j_6_2208_81
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_1536_384 : span (Z 6) 384 1536 = true := @span_join (Z 6) 192 1536 192 j_6_1536_192 j_6_1728_192
theorem j_6_1920_369 : span (Z 6) 369 1920 = true := @span_join (Z 6) 192 1920 177 j_6_1920_192 j_6_2112_177
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_1536_753 : span (Z 6) 753 1536 = true := @span_join (Z 6) 384 1536 369 j_6_1536_384 j_6_1920_369
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_0_2289 : span (Z 6) 2289 0 = true := @span_join (Z 6) 1536 0 753 j_6_0_1536 j_6_1536_753
theorem z_6 : span (Z 6) 2289 0 = true := j_6_0_2289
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
theorem h_7_1356_12 : span (Z 7) 12 1356 = true := by decide +kernel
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
theorem j_7_1344_24 : span (Z 7) 24 1344 = true := @span_join (Z 7) 12 1344 12 h_7_1344_12 h_7_1356_12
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
theorem j_7_1152_216 : span (Z 7) 216 1152 = true := @span_join (Z 7) 192 1152 24 j_7_1152_192 j_7_1344_24
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_600 : span (Z 7) 600 768 = true := @span_join (Z 7) 384 768 216 j_7_768_384 j_7_1152_216
theorem j_7_0_1368 : span (Z 7) 1368 0 = true := @span_join (Z 7) 768 0 600 j_7_0_768 j_7_768_600
theorem z_7 : span (Z 7) 1368 0 = true := j_7_0_1368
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
    ⟨fun i => (82 : ℕ).testBit i.val, fun i => (83 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_108925__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_108925__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920928792075192601182440783872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920928792075192601182440783872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_108925__k10.upper, PEqualNP.Outside.V_meta_108925__k10.lower⟩
