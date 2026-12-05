import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167886_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167886_aux

theorem PEqualNP.Outside.L_meta_167886 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727513915740240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_167886_aux.witness, PEqualNP.Outside.L_meta_167886_aux.basis, by decide, ?_⟩
  decide +kernel
