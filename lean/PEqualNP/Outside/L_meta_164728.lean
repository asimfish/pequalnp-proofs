import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164728_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164728_aux

theorem PEqualNP.Outside.L_meta_164728 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23643898049265749 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_164728_aux.witness, PEqualNP.Outside.L_meta_164728_aux.basis, by decide, ?_⟩
  decide +kernel
