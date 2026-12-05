import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164734_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164734_aux

theorem PEqualNP.Outside.L_meta_164734 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (268242182535159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_164734_aux.witness, PEqualNP.Outside.L_meta_164734_aux.basis, by decide, ?_⟩
  decide +kernel
