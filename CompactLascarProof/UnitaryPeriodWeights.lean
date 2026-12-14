module

public import CompactLascarProof.SkewExponentialDeterminant
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section


/-! A period in a skew-Hermitian Lie algebra has integral
weights after dividing its eigenvalues by 2πi. -/
noncomputable section
open scoped Classical Matrix Matrix.Norms.Operator
open Matrix
namespace CompactLascar

variable {n : Type*} [Fintype n] [DecidableEq n]

def complexPeriod : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem complexPeriod_ne_zero : complexPeriod ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

theorem skew_period_unitary_weights {X : Matrix n n ℂ} (hx : Xᴴ = -X)
    (period : NormedSpace.exp X = 1) :
    ∃ (U : unitary (Matrix n n ℂ)) (weight : n → ℤ),
      X = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (weight i : ℂ) * complexPeriod) *
        (U : Matrix n n ℂ)ᴴ := by
  obtain ⟨U,d,rfl⟩ := skewHermitian_diagonalization hx
  change NormedSpace.exp ((Unitary.conjStarAlgAut ℂ _ U) (Matrix.diagonal d)) = 1 at period
  have e : (Unitary.conjStarAlgAut ℂ _ U) (NormedSpace.exp (Matrix.diagonal d)) =
      (Unitary.conjStarAlgAut ℂ _ U) 1 := by
    rw [map_one]
    exact (NormedSpace.map_exp (Unitary.conjStarAlgAut ℂ _ U)
      ((Unitary.conjStarAlgAut ℂ _ U).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional) _).trans period
  have expD := (Unitary.conjStarAlgAut ℂ _ U).injective e
  rw [Matrix.exp_diagonal] at expD
  have one (i : n) : Complex.exp (d i) = 1 := by
    have eq := congrArg (fun A : Matrix n n ℂ => A i i) expD
    change (Matrix.diagonal (NormedSpace.exp d)) i i = (1 : Matrix n n ℂ) i i at eq
    rw [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Pi.coe_exp,← Complex.exp_eq_exp_ℂ] at eq
    exact eq
  choose weight weights using fun i => Complex.exp_eq_one_iff.mp (one i)
  exact ⟨U,weight,congrArg (fun d : n → ℂ => (U : Matrix n n ℂ) * Matrix.diagonal d *
    (U : Matrix n n ℂ)ᴴ) (funext weights)⟩

theorem weighted_matrix_period_nonzero {w : n → ℤ}
    (hne : Matrix.diagonal (fun i => (w i : ℂ) * complexPeriod) ≠ 0) :
    ∃ i, w i ≠ 0 := by
  by_contra! h
  apply hne
  ext i j
  simp [h]

end CompactLascar
