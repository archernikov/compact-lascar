module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section


/-! Diagonalization of skew-Hermitian matrices and the determinant
of their exponential. -/
noncomputable section
open scoped Classical Matrix ComplexConjugate Matrix.Norms.Operator
open Matrix
namespace CompactLascar

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem skewHermitian_diagonalization {X : Matrix n n ℂ} (hx : Xᴴ = -X) :
    ∃ (U : unitary (Matrix n n ℂ)) (d : n → ℂ),
      X = (U : Matrix n n ℂ) * diagonal d * (U : Matrix n n ℂ)ᴴ := by
  let Y := Complex.I • X
  have hy : Y.IsHermitian := by
    change (Complex.I • X)ᴴ = Complex.I • X
    rw [conjTranspose_smul,hx,show star Complex.I = -Complex.I from Complex.conj_I,neg_smul,smul_neg,neg_neg]
  let U := hy.eigenvectorUnitary
  let d := fun i => -Complex.I * (hy.eigenvalues i : ℂ)
  refine ⟨U,d,?_⟩
  have h := hy.spectral_theorem
  have eq : Y = (U : Matrix n n ℂ) * diagonal (fun i => (hy.eigenvalues i : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  calc
    X = -Complex.I • Y := by
      rw [show Y = Complex.I • X from rfl,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
    _ = (U : Matrix n n ℂ) * diagonal d * (U : Matrix n n ℂ)ᴴ := by
      rw [eq,← smul_mul_assoc,← mul_smul_comm]
      congr 2
      exact (Matrix.diagonal_smul _ _).symm

theorem det_exp_skewHermitian {X : Matrix n n ℂ} (hx : Xᴴ = -X) :
    (NormedSpace.exp X).det = Complex.exp X.trace := by
  obtain ⟨U,d,rfl⟩ := skewHermitian_diagonalization hx
  have hu : ((U : Matrix n n ℂ)ᴴ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  let u := Unitary.toUnits U
  have he : NormedSpace.exp ((U : Matrix n n ℂ) * diagonal d * (U : Matrix n n ℂ)ᴴ) =
      (U : Matrix n n ℂ) * NormedSpace.exp (diagonal d) * (U : Matrix n n ℂ)ᴴ :=
    NormedSpace.exp_units_conj u _
  have ht (D : Matrix n n ℂ) : Matrix.trace ((U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ) =
      Matrix.trace D := by
    rw [Matrix.trace_mul_comm,← mul_assoc,hu,one_mul]
  have hd (D : Matrix n n ℂ) : Matrix.det ((U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ) =
      D.det := by
    rw [Matrix.det_mul,Matrix.det_mul,mul_comm _ (Matrix.det _),← mul_assoc,
      ← Matrix.det_mul,hu,Matrix.det_one,one_mul]
  rw [he,hd,ht,Matrix.exp_diagonal,Matrix.det_diagonal,Matrix.trace_diagonal]
  rw [Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.coe_exp]
  exact (congrFun Complex.exp_eq_exp_ℂ (d i)).symm

end CompactLascar
