import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166380_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [11, 5]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166380_aux

theorem PEqualNP.Outside.L_meta_166380 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927518758480642048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166380_aux.witness, PEqualNP.Outside.L_meta_166380_aux.basis, by decide, ?_⟩
  decide +kernel
