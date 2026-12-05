import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166966_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166966_aux

theorem PEqualNP.Outside.L_meta_166966 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47850746057523455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166966_aux.witness, PEqualNP.Outside.L_meta_166966_aux.basis, by decide, ?_⟩
  decide +kernel
