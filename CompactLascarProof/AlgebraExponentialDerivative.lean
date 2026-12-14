module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section


/-! The strict derivative of the real Banach-algebra exponential at
zero and the derivative of its one-parameter curves. -/
noncomputable section
open scoped Topology
namespace CompactLascar

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem exp_hasStrictFDerivAt_zero_real :
    HasStrictFDerivAt (NormedSpace.exp : A → A) (ContinuousLinearMap.id ℝ A) 0 := by
  have h := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := A)).hasStrictFDerivAt
  have eq : continuousMultilinearCurryFin1 ℝ A A (NormedSpace.expSeries ℝ A 1) =
      ContinuousLinearMap.id ℝ A := by
    ext a
    rw [continuousMultilinearCurryFin1_apply]
    have hs : Fin.snoc (0 : Fin 0 → A) a = (fun _ => a) := funext (fun i =>
      Fin.lastCases (Fin.snoc_last _ _) (fun j => j.elim0) i)
    rw [hs,NormedSpace.expSeries_apply_eq]
    simp
  rw [eq] at h
  exact h

theorem exp_smul_hasDerivAt_zero_real (X : A) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
  have h := exp_hasStrictFDerivAt_zero_real (A := A)
  have hx : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const X
  have h' : HasFDerivAt (NormedSpace.exp : A → A) (ContinuousLinearMap.id ℝ A) ((0 : ℝ) • X) := by
    rw [zero_smul]; exact h.hasFDerivAt
  simpa [Function.comp_def] using h'.comp_hasDerivAt 0 hx

theorem exp_smul_slope_tendsto (X : A) :
    Filter.Tendsto (fun t : ℝ => t⁻¹ • (NormedSpace.exp (t • X) - 1)) (𝓝[≠] 0) (𝓝 X) := by
  simpa only [zero_add,zero_smul,NormedSpace.exp_zero] using
    (exp_smul_hasDerivAt_zero_real X).tendsto_slope_zero

end CompactLascar
