module

public import CompactLascarProof.AlgebraExponentialDerivative
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section


/-! Disjoint subspaces which preserve each other under exponential
conjugation commute. Differentiate conjugation within the two
closed subspaces. -/
noncomputable section
open scoped Topology
open Filter
namespace CompactLascar

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def expConjugate (X Y : A) (t : ℝ) : A :=
  NormedSpace.exp (t • X) * Y * NormedSpace.exp (t • -X)

omit [CompleteSpace A] in
@[simp]
theorem expConjugate_zero (X Y : A) : expConjugate X Y 0 = Y := by simp [expConjugate]

theorem expConjugate_hasDerivAt (X Y : A) :
    HasDerivAt (expConjugate X Y) (X*Y-Y*X) 0 := by
  have h₁ := (exp_smul_hasDerivAt_zero_real X).mul_const Y
  have h₂ := exp_smul_hasDerivAt_zero_real (-X)
  have h := h₁.mul h₂
  rw [show ((fun t : ℝ => NormedSpace.exp (t • X) * Y) *
    (fun t : ℝ => NormedSpace.exp (t • -X))) = expConjugate X Y from rfl] at h
  simpa only [expConjugate,zero_smul,NormedSpace.exp_zero,one_mul,mul_one,mul_neg,sub_eq_add_neg] using h

theorem commutator_mem_subspace_of_conj (P : Submodule ℝ A) (closed : IsClosed (P : Set A))
    {X Y : A} (hy : Y ∈ P) (conj : ∀ t : ℝ, expConjugate X Y t ∈ P) :
    X*Y-Y*X ∈ P := by
  have ht := (expConjugate_hasDerivAt X Y).tendsto_slope_zero_right
  apply closed.mem_of_tendsto ht
  exact Eventually.of_forall (fun t => by
    rw [zero_add,expConjugate_zero]
    exact P.smul_mem _ (P.sub_mem (conj t) hy))

theorem commute_of_exp_conjugates (P Q : Submodule ℝ A)
    (pClosed : IsClosed (P : Set A)) (qClosed : IsClosed (Q : Set A))
    (disj : Disjoint P Q)
    {X Y : A} (hx : X ∈ P) (hy : Y ∈ Q)
    (conjQ : ∀ t : ℝ, expConjugate X Y t ∈ Q)
    (conjP : ∀ t : ℝ, expConjugate Y X t ∈ P) :
    Commute X Y := by
  have hq := commutator_mem_subspace_of_conj Q qClosed hy conjQ
  have hp := commutator_mem_subspace_of_conj P pClosed hx conjP
  have hp' : X*Y-Y*X ∈ P := by
    simpa only [neg_sub] using P.neg_mem hp
  exact sub_eq_zero.mp ((Submodule.disjoint_def.mp disj) _ hp' hq)

end CompactLascar
