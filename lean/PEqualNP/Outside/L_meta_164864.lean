import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164864_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164864_aux

theorem PEqualNP.Outside.L_meta_164864 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723401729812422495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_164864_aux.witness, PEqualNP.Outside.L_meta_164864_aux.basis, by decide, ?_⟩
  decide +kernel
