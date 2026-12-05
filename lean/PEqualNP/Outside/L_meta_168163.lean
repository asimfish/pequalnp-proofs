import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168163_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [12, 7]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168163_aux

theorem PEqualNP.Outside.L_meta_168163 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14123503935712919552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_168163_aux.witness, PEqualNP.Outside.L_meta_168163_aux.basis, by decide, ?_⟩
  decide +kernel
