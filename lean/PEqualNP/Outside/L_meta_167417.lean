import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167417_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [8, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167417_aux

theorem PEqualNP.Outside.L_meta_167417 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779573202928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_167417_aux.witness, PEqualNP.Outside.L_meta_167417_aux.basis, by decide, ?_⟩
  decide +kernel
