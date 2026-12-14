module

public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section


/-! The spectral step in separation by finite-dimensional representations.
A symmetry that moves the image of a compact symmetric operator already
moves a vector in a finite-dimensional nonzero eigenspace. -/
noncomputable section
open scoped Classical InnerProductSpace
open Module End
namespace CompactLascar

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [CompleteSpace E]

theorem finite_eigenspace_separates
    (T R : E →L[𝕜] E) (compact : IsCompactOperator T) (symmetric : T.IsSymmetric)
    (moved : R.comp T ≠ T) :
    ∃ μ : 𝕜, μ ≠ 0 ∧ FiniteDimensional 𝕜 (eigenspace T.toLinearMap μ) ∧
      ∃ x ∈ eigenspace T.toLinearMap μ, R x ≠ x := by
  by_contra no
  let D := R.comp T - T
  let K : Submodule 𝕜 E := ⨆ μ, eigenspace T.toLinearMap μ
  have leKer : K ≤ D.ker := by
    apply iSup_le
    intro μ x hx
    have tx : T x = μ • x := mem_eigenspace_iff.mp hx
    have dx : D x = R (T x) - T x := rfl
    change D x = 0
    rw [dx,tx]
    by_cases zero : μ = 0
    · simp [zero]
    · have fixed : R x = x := by
        by_contra hv
        exact no ⟨μ,zero,ContinuousLinearMap.finite_dimensional_eigenspace compact μ zero,x,hx,hv⟩
      rw [map_smul,fixed,sub_self]
  have orth : Kᗮ = ⊥ := T.orthogonalComplement_iSup_eigenspaces_eq_bot compact symmetric
  have dense : K.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,orth]
    exact (Submodule.orthogonal_eq_top_iff (⊥ : Submodule 𝕜 E)).2 rfl
  have topLe : (⊤ : Submodule 𝕜 E) ≤ D.ker :=
    dense ▸ K.topologicalClosure_minimal leKer D.isClosed_ker
  apply moved
  ext x
  exact sub_eq_zero.mp (topLe (show x ∈ (⊤ : Submodule 𝕜 E) from trivial))

end CompactLascar
