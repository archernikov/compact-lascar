module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section


/-! A strongly continuous finite-dimensional orthogonal action is
continuous as a homomorphism into the units of the operator algebra. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def isometryUnitHom (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (E ≃ₗᵢ[ℝ] E) →* (E →L[ℝ] E)ˣ where
  toFun e := e.toContinuousLinearEquiv.toUnit
  map_one' := by
    apply Units.ext
    apply ContinuousLinearMap.ext
    intro x
    rfl
  map_mul' e f := by
    apply Units.ext
    apply ContinuousLinearMap.ext
    intro x
    rfl

theorem isometryUnitHom_injective : Function.Injective (isometryUnitHom E) := by
  intro e f h
  ext x
  exact congrArg (fun u : (E →L[ℝ] E)ˣ => (u : E →L[ℝ] E) x) h

variable [FiniteDimensional ℝ E]

theorem continuous_unitRepresentation (r : G →* (E ≃ₗᵢ[ℝ] E))
    (strong : ∀ x : E, Continuous (fun g => r g x)) :
    Continuous (fun g => (isometryUnitHom E (r g) : E →L[ℝ] E)) := by
  let b := Module.finBasis ℝ E
  let P : (Fin (Module.finrank ℝ E) → E) →ₗ[ℝ] (E →L[ℝ] E) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (b.constr ℝ).toLinearMap
  have hp : Continuous P := P.continuous_of_finiteDimensional
  have h : Continuous (fun g : G => fun i => r g (b i)) :=
    continuous_pi fun i => strong (b i)
  convert hp.comp h using 1
  funext g
  apply ContinuousLinearMap.ext
  intro x
  show r g x = _
  have ext : (r g).toLinearEquiv.toLinearMap =
      (b.constr ℝ (fun i => r g (b i))) := by
    apply b.ext
    intro i
    rw [b.constr_basis]
    rfl
  exact congrArg (fun f : E →ₗ[ℝ] E => f x) ext

end CompactLascar
