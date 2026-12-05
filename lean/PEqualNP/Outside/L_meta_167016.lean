import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167016_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167016_aux

theorem PEqualNP.Outside.L_meta_167016 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914617935742020 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_167016_aux.witness, PEqualNP.Outside.L_meta_167016_aux.basis, by decide, ?_⟩
  decide +kernel
