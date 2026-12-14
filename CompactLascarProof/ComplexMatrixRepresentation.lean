module

public import CompactLascarProof.FiniteUnitaryRepresentation
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Complex.Basic

@[expose] public section


/-! Express a real orthogonal representation in a finite orthonormal
basis and include the resulting matrices into the complex unitaries. -/
noncomputable section
open scoped Classical Matrix InnerProductSpace
open Matrix
namespace CompactLascar

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev orthogonalRepBasis (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] := stdOrthonormalBasis ℝ E

def orthogonalMatrixHom (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    (E ≃ₗᵢ[ℝ] E) →* unitary (Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) where
  toFun e := ⟨LinearMap.toMatrixOrthonormal (orthogonalRepBasis E) e.toLinearEquiv.toLinearMap,
    e.toMatrix_mem_unitaryGroup (orthogonalRepBasis E) (orthogonalRepBasis E)⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (LinearMap.toMatrixOrthonormal (orthogonalRepBasis E))
  map_mul' e f := by
    apply Subtype.ext
    exact map_mul (LinearMap.toMatrixOrthonormal (orthogonalRepBasis E))
      e.toLinearEquiv.toLinearMap f.toLinearEquiv.toLinearMap

theorem orthogonalMatrixHom_injective : Function.Injective (orthogonalMatrixHom E) := by
  intro e f h
  have hinj := (LinearMap.toMatrixOrthonormal (orthogonalRepBasis E)).injective (congrArg Subtype.val h)
  ext x
  exact congrArg (fun z : E →ₗ[ℝ] E => z x) hinj

variable {n : Type*} [Fintype n] [DecidableEq n]

def complexOfRealMatrix : Matrix n n ℝ →⋆* Matrix n n ℂ where
  toFun := fun a => a.map Complex.ofRealHom
  map_one' := Matrix.map_one _ (map_zero _) (map_one _)
  map_mul' := fun _ _ => Matrix.map_mul
  map_star' a := by
    ext i j
    change (↑(a j i) : ℂ) = star (↑(a j i) : ℂ)
    exact (Complex.conj_ofReal (a j i)).symm

theorem complexOfRealMatrix_injective :
    Function.Injective (complexOfRealMatrix : Matrix n n ℝ →⋆* Matrix n n ℂ) := by
  intro a b h
  ext i j
  exact Complex.ofReal_injective (congrArg (fun M : Matrix n n ℂ => M i j) h)

def complexMatrixHom (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    (E ≃ₗᵢ[ℝ] E) →* unitary (Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℂ) :=
  (Unitary.map complexOfRealMatrix).toMonoidHom.comp (orthogonalMatrixHom E)

theorem complexMatrixHom_injective : Function.Injective (complexMatrixHom E) := by
  intro a b eq
  exact orthogonalMatrixHom_injective (Subtype.ext (complexOfRealMatrix_injective (congrArg Subtype.val eq)))

theorem complexMatrixHom_continuous (r : G →* (E ≃ₗᵢ[ℝ] E))
    (strong : ∀ x : E, Continuous (fun g => r g x)) :
    Continuous (fun g => (complexMatrixHom E (r g)).val) := by
  let b := orthogonalRepBasis E
  apply continuous_matrix
  intro i j
  have h : Continuous (fun g : G => inner ℝ (b i) (r g (b j))) :=
    continuous_const.inner (strong (b j))
  apply Complex.continuous_ofReal.comp
  change Continuous (fun g => LinearMap.toMatrixOrthonormal b (r g).toLinearEquiv.toLinearMap i j)
  simp only [LinearMap.toMatrixOrthonormal_apply_apply]
  exact h

end CompactLascar
