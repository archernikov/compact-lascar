module

public import CompactLascarProof.CompactSubgroupLieAlgebra
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Algebra.Star.Unitary

@[expose] public section


/-! Exponential directions of a subgroup of unitary operators are
skew-adjoint. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A]
  [StarRing A] [ContinuousStar A] [StarModule ℝ A]

omit [NormedAlgebra ℚ A] in
theorem star_eq_neg_of_exp_unitary {X : A}
    (hu : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ unitary A) :
    star X = -X := by
  have h := (exp_smul_hasDerivAt_zero_real X).star.mul (exp_smul_hasDerivAt_zero_real X)
  have eq : ((fun t : ℝ => star (NormedSpace.exp (t • X))) * fun t : ℝ => NormedSpace.exp (t • X)) =
      fun _ => (1 : A) := by
    funext t
    exact Unitary.star_mul_self_of_mem (hu t)
  rw [eq,zero_smul,NormedSpace.exp_zero,star_one,mul_one,one_mul] at h
  have zero : star X + X = 0 := h.unique (hasDerivAt_const 0 (1 : A))
  exact eq_neg_of_add_eq_zero_left zero

omit [NormedAlgebra ℚ A] in
theorem exponentialDirections_skew {K : Subgroup Aˣ}
    (hu : unitSubgroupCarrier K ⊆ unitary A) {X : A}
    (hx : X ∈ exponentialDirections K) :
    star X = -X :=
  star_eq_neg_of_exp_unitary (fun t => hu (hx t))

end CompactLascar
