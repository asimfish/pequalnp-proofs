import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170025_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170025_aux

theorem PEqualNP.Outside.L_meta_170025 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699823950527987712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170025_aux.witness, PEqualNP.Outside.L_meta_170025_aux.basis, by decide, ?_⟩
  decide +kernel
