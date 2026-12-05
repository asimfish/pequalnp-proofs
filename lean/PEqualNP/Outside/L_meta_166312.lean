import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166312_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.and, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166312_aux

theorem PEqualNP.Outside.L_meta_166312 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574515612327608320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_166312_aux.witness, PEqualNP.Outside.L_meta_166312_aux.basis, by decide, ?_⟩
  decide +kernel
