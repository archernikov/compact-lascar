module

public import CompactLascarProof.DetectingHaarKernel
public import CompactLascarProof.SpectralRepresentation
public import CompactLascarProof.FiniteUnitaryRepresentation

@[expose] public section


/-! Every nonidentity element of a compact Hausdorff group is moved
in some continuous finite-dimensional orthogonal representation. -/
noncomputable section
open scoped Classical
open MeasureTheory
namespace CompactLascar

universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

theorem exists_finite_orthogonal_detector {g : G} (hg : g ≠ 1) :
    ∃ (E : Type u) (norm : NormedAddCommGroup E),
      letI := norm
      ∃ inner : InnerProductSpace ℝ E,
        letI := inner
        FiniteDimensional ℝ E ∧
        ∃ r : G →* (E ≃ₗᵢ[ℝ] E), r g ≠ 1 ∧ (∀ y : E, Continuous (fun x => r x y)) ∧
          Continuous (fun x => (isometryUnitHom E (r x) : E →L[ℝ] E)) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := compactHaar
  let : IsProbabilityMeasure μ := compactHaar_probability
  let : Measure.IsHaarMeasure μ := compactHaar_haar
  let : Measure.Regular μ := compactHaar_regular
  obtain ⟨f,inv,h1,h0⟩ := exists_inversion_symmetric_bump hg
  have h : f 1 ≠ f g := by rw [h1,h0]; exact one_ne_zero
  let k := translateKernel f
  let T := hilbertKernel μ k
  let R := haarRegularRepresentation μ
  have comm : ∀ z x, T (R z x) = R z (T x) := hilbertKernel_commutes_regular μ f
  obtain ⟨ell,finite,detected⟩ := eigenspaceRepresentation_detects R T comm g
    (isCompactOperator_hilbertKernel μ k)
    (hilbertKernel_isSymmetric μ k (symmetric_translateKernel f inv))
    (hilbertKernel_regular_moved μ f h)
  let E := Module.End.eigenspace T.toLinearMap ell
  let r : G →* (E ≃ₗᵢ[ℝ] E) := eigenspaceRepresentation R T comm ell
  let := finite
  have strong (x : E) : Continuous (fun g => r g x) :=
    (haarRegularRepresentation_continuous μ x.val).subtype_mk _
  exact ⟨E,inferInstance,inferInstance,finite,r,detected,strong,continuous_unitRepresentation r strong⟩

end CompactLascar
