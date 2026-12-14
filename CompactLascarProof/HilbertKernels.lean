module

public import CompactLascarProof.SeparatedKernels
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section


/-! Continuous kernels act on real L². The operator norm is bounded by
the uniform norm of the kernel for a probability measure. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open MeasureTheory
namespace CompactLascar

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

abbrev RealL2 (μ : Measure X) := Lp ℝ 2 μ

def kernelRow (k : C(X × X, ℝ)) (x : X) : C(X, ℝ) :=
  ⟨fun y => k (x,y), k.continuous.comp (continuous_const.prodMk continuous_id)⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem continuous_kernelRow (k : C(X × X, ℝ)) : Continuous (kernelRow k) :=
  ContinuousMap.continuous_of_continuous_uncurry _ k.continuous

omit [MeasurableSpace X] [BorelSpace X] in
theorem norm_kernelRow_le (k : C(X × X, ℝ)) (x : X) : ‖kernelRow k x‖ ≤ ‖k‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg k)).mpr (fun y => ContinuousMap.norm_coe_le_norm k (x,y))

theorem norm_toLp_le_of_probability (f : C(X,ℝ)) :
    ‖ContinuousMap.toLp 2 μ ℝ f‖ ≤ ‖f‖ := by
  have h : ‖(ContinuousMap.toLp 2 μ ℝ : C(X,ℝ) →L[ℝ] RealL2 μ)‖ ≤ 1 := by
    simpa [measureUnivNNReal,measureReal_def] using
      (ContinuousMap.toLp_norm_le (p := 2) (E := ℝ) (𝕜 := ℝ) μ)
  calc
    ‖ContinuousMap.toLp 2 μ ℝ f‖ ≤ ‖(ContinuousMap.toLp 2 μ ℝ : C(X,ℝ) →L[ℝ] RealL2 μ)‖ * ‖f‖ :=
      (ContinuousMap.toLp 2 μ ℝ).le_opNorm f
    _ ≤ ‖f‖ := by simpa using mul_le_mul_of_nonneg_right h (norm_nonneg f)

def hilbertKernelFunction (k : C(X × X, ℝ)) (f : RealL2 μ) : C(X,ℝ) :=
  ⟨fun x => ⟪ContinuousMap.toLp 2 μ ℝ (kernelRow k x),f⟫,
    ((ContinuousMap.toLp 2 μ ℝ).continuous.comp (continuous_kernelRow k)).inner continuous_const⟩

theorem norm_hilbertKernelFunction_le (k : C(X × X,ℝ)) (f : RealL2 μ) :
    ‖hilbertKernelFunction μ k f‖ ≤ ‖k‖ * ‖f‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (fun x => ?_)
  change ‖⟪ContinuousMap.toLp 2 μ ℝ (kernelRow k x),f⟫‖ ≤ _
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_toLp_le_of_probability μ _).trans (norm_kernelRow_le k x)) (norm_nonneg f))

def hilbertKernel (k : C(X × X,ℝ)) : RealL2 μ →L[ℝ] RealL2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => ContinuousMap.toLp 2 μ ℝ (hilbertKernelFunction μ k f)
      map_add' := by
        intro f g
        rw [← map_add]
        congr 1
        ext x
        change ⟪ContinuousMap.toLp 2 μ ℝ (kernelRow k x), f + g⟫ =
          ⟪ContinuousMap.toLp 2 μ ℝ (kernelRow k x), f⟫ +
          ⟪ContinuousMap.toLp 2 μ ℝ (kernelRow k x), g⟫
        exact inner_add_right _ _ _
      map_smul' := by
        intro c f
        simp only [RingHom.id_apply,← map_smul]
        congr 1
        ext x
        change ⟪ContinuousMap.toLp 2 μ ℝ (kernelRow k x), c • f⟫ =
          c * ⟪ContinuousMap.toLp 2 μ ℝ (kernelRow k x), f⟫
        exact real_inner_smul_right _ _ _ }
    ‖k‖ (fun f => (norm_toLp_le_of_probability μ _).trans
      (norm_hilbertKernelFunction_le μ k f))

theorem norm_hilbertKernel_le (k : C(X × X,ℝ)) : ‖hilbertKernel μ k‖ ≤ ‖k‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun f =>
    (norm_toLp_le_of_probability μ _).trans (norm_hilbertKernelFunction_le μ k f))

theorem hilbertKernel_add (k l : C(X × X,ℝ)) :
    hilbertKernel μ (k+l) = hilbertKernel μ k + hilbertKernel μ l := by
  apply ContinuousLinearMap.ext
  intro f
  change ContinuousMap.toLp 2 μ ℝ (hilbertKernelFunction μ (k+l) f) =
    ContinuousMap.toLp 2 μ ℝ (hilbertKernelFunction μ k f) +
      ContinuousMap.toLp 2 μ ℝ (hilbertKernelFunction μ l f)
  rw [← map_add]
  congr 1
  ext x
  change ⟪ContinuousMap.toLp 2 μ ℝ (kernelRow (k+l) x),f⟫ = _
  rw [show kernelRow (k+l) x = kernelRow k x + kernelRow l x from rfl, map_add, inner_add_left]
  rfl

theorem hilbertKernel_smul (r : ℝ) (k : C(X × X,ℝ)) :
    hilbertKernel μ (r • k) = r • hilbertKernel μ k := by
  apply ContinuousLinearMap.ext
  intro f
  change ContinuousMap.toLp 2 μ ℝ (hilbertKernelFunction μ (r • k) f) =
    r • ContinuousMap.toLp 2 μ ℝ (hilbertKernelFunction μ k f)
  rw [← map_smul]
  congr 1
  ext x
  change ⟪ContinuousMap.toLp 2 μ ℝ (kernelRow (r • k) x),f⟫ = _
  rw [show kernelRow (r • k) x = r • kernelRow k x from rfl, map_smul, real_inner_smul_left]
  rfl

def hilbertKernelMap : C(X × X,ℝ) →L[ℝ] (RealL2 μ →L[ℝ] RealL2 μ) :=
  LinearMap.mkContinuous
    {toFun := hilbertKernel μ, map_add' := hilbertKernel_add μ,
     map_smul' := hilbertKernel_smul μ}
    1 (fun k => by
      change ‖hilbertKernel μ k‖ ≤ 1 * ‖k‖
      rw [one_mul]
      exact norm_hilbertKernel_le μ k)

theorem hilbertKernel_separated (a b : C(X,ℝ)) :
    hilbertKernel μ (separated a b) = (innerSL ℝ (ContinuousMap.toLp 2 μ ℝ b)).smulRight
      (ContinuousMap.toLp 2 μ ℝ a) := by
  apply ContinuousLinearMap.ext
  intro f
  change ContinuousMap.toLp 2 μ ℝ (hilbertKernelFunction μ (separated a b) f) =
    ⟪ContinuousMap.toLp 2 μ ℝ b,f⟫ • ContinuousMap.toLp 2 μ ℝ a
  rw [← map_smul]
  congr 1
  ext x
  change ⟪ContinuousMap.toLp 2 μ ℝ (kernelRow (separated a b) x),f⟫ =
    ⟪ContinuousMap.toLp 2 μ ℝ b,f⟫ * a x
  rw [show kernelRow (separated a b) x = a x • b from rfl, map_smul, real_inner_smul_left, mul_comm]

variable [T2Space X]

theorem isCompactOperator_hilbertKernel (k : C(X × X,ℝ)) :
    IsCompactOperator (hilbertKernel μ k) := by
  have hc : ∀ q ∈ Submodule.span ℝ (separatedKernels X X),
      IsCompactOperator (hilbertKernel μ q) := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q h =>
        obtain ⟨⟨a,b⟩,rfl⟩ := h
        rw [hilbertKernel_separated]
        let r : ℝ →L[ℝ] RealL2 μ :=
          (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousMap.toLp 2 μ ℝ a)
        have hr : IsCompactOperator r := isCompactOperator_id.clm_comp r
        exact hr.comp_clm (innerSL ℝ (ContinuousMap.toLp 2 μ ℝ b))
    | zero =>
        change IsCompactOperator (hilbertKernelMap μ 0)
        rw [map_zero]
        exact isCompactOperator_zero
    | add x y hx hy ihx ihy =>
        rw [hilbertKernel_add]
        exact ihx.add ihy
    | smul r x hx ih =>
        rw [hilbertKernel_smul]
        exact ih.smul r
  let S := {q : C(X × X,ℝ) | IsCompactOperator (hilbertKernel μ q)}
  have closed : IsClosed S :=
    isClosed_setOfPred_isCompactOperator.preimage (hilbertKernelMap μ).continuous
  apply closed.closure_subset_iff.mpr hc
  exact Metric.mem_closure_iff.mpr fun ε pos => by
    obtain ⟨q,hq,near⟩ := approximate_separated_kernel k pos
    exact ⟨q,hq,by simpa [dist_eq_norm, norm_sub_rev] using near⟩

end CompactLascar
