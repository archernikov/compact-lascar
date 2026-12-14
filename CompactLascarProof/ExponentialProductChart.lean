module

public import CompactLascarProof.AlgebraExponentialDerivative
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Projection

@[expose] public section


/-! For complementary subspaces of a real finite-dimensional
normed algebra, the product of the two exponentials is a local
coordinate chart at the identity. -/
noncomputable section
open Set
open scoped Topology
namespace CompactLascar

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A]
variable (P Q : Submodule ℝ A)

def expProduct (p : P × Q) : A :=
  NormedSpace.exp p.1.val * NormedSpace.exp p.2.val

omit [CompleteSpace A] [FiniteDimensional ℝ A] in
@[simp]
theorem expProduct_zero : expProduct P Q 0 = 1 := by simp [expProduct]

def expProductLinearEquiv (h : IsCompl P Q) : (P × Q) ≃L[ℝ] A :=
  (Submodule.prodEquivOfIsCompl P Q h).toContinuousLinearEquiv

theorem expProduct_hasStrictFDerivAt (h : IsCompl P Q) :
    HasStrictFDerivAt (expProduct P Q) (expProductLinearEquiv P Q h : (P × Q) →L[ℝ] A) 0 := by
  let l : (P × Q) →L[ℝ] A := P.subtypeL.comp (ContinuousLinearMap.fst ℝ P Q)
  let r : (P × Q) →L[ℝ] A := Q.subtypeL.comp (ContinuousLinearMap.snd ℝ P Q)
  have dl : HasStrictFDerivAt (fun p : P × Q => NormedSpace.exp (l p)) l 0 := by
    have d : HasStrictFDerivAt (NormedSpace.exp : A → A) (ContinuousLinearMap.id ℝ A) (l 0) := by
      rw [map_zero]
      exact exp_hasStrictFDerivAt_zero_real
    simpa only [Function.comp_def,ContinuousLinearMap.id_comp] using d.comp 0 l.hasStrictFDerivAt
  have dr : HasStrictFDerivAt (fun p : P × Q => NormedSpace.exp (r p)) r 0 := by
    have d : HasStrictFDerivAt (NormedSpace.exp : A → A) (ContinuousLinearMap.id ℝ A) (r 0) := by
      rw [map_zero]
      exact exp_hasStrictFDerivAt_zero_real
    simpa only [Function.comp_def,ContinuousLinearMap.id_comp] using d.comp 0 r.hasStrictFDerivAt
  have diff : HasStrictFDerivAt (expProduct P Q)
      (NormedSpace.exp (l 0) • r + MulOpposite.op (NormedSpace.exp (r 0)) • l) 0 :=
    dl.mul' dr
  apply diff.congr_fderiv
  apply ContinuousLinearMap.ext
  intro p
  change NormedSpace.exp (l 0) * r p + l p * NormedSpace.exp (r 0) =
    Submodule.prodEquivOfIsCompl P Q h p
  rw [map_zero,map_zero,NormedSpace.exp_zero,one_mul,mul_one,Submodule.coe_prodEquivOfIsCompl']
  exact add_comm _ _


def expProductChart (h : IsCompl P Q) : OpenPartialHomeomorph (P × Q) A :=
  (expProduct_hasStrictFDerivAt P Q h).toOpenPartialHomeomorph (expProduct P Q)

theorem expProductChart_source (h : IsCompl P Q) :
    (0 : P × Q) ∈ (expProductChart P Q h).source :=
  (expProduct_hasStrictFDerivAt P Q h).mem_toOpenPartialHomeomorph_source

theorem expProductChart_target (h : IsCompl P Q) :
    (1 : A) ∈ (expProductChart P Q h).target := by
  rw [← expProduct_zero P Q]
  exact (expProduct_hasStrictFDerivAt P Q h).image_mem_toOpenPartialHomeomorph_target

end CompactLascar
