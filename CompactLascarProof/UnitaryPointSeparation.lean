module

public import CompactLascarProof.PeterWeylSeparation
public import CompactLascarProof.ComplexMatrixRepresentation

@[expose] public section


/-! Finite unitary matrix representations separate points of a
compact Hausdorff group. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

theorem exists_unitary_matrix_detector {g : G} (hg : g ≠ 1) :
    ∃ n : ℕ, ∃ r : G →* unitary (Matrix (Fin n) (Fin n) ℂ),
      r g ≠ 1 ∧ Continuous (fun x => (r x).val) := by
  obtain ⟨E,norm,inner,finite,r,detect,strong,_⟩ := exists_finite_orthogonal_detector hg
  let := norm
  let := inner
  let := finite
  let s := (complexMatrixHom E).comp r
  refine ⟨Module.finrank ℝ E,s,?_,complexMatrixHom_continuous r strong⟩
  intro h
  apply detect
  apply complexMatrixHom_injective
  exact h.trans (map_one (complexMatrixHom E)).symm

end CompactLascar
