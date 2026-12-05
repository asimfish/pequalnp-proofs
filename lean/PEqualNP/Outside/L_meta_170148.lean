import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170148_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170148_aux

theorem PEqualNP.Outside.L_meta_170148 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757386428380136644 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170148_aux.witness, PEqualNP.Outside.L_meta_170148_aux.basis, by decide, ?_⟩
  decide +kernel
