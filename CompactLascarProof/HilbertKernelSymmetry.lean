module

public import CompactLascarProof.HilbertKernels

@[expose] public section


/-! Transposing a continuous kernel gives the adjoint operator.
Prove it for separated kernels and pass to the uniform closure. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open MeasureTheory
namespace CompactLascar

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def kernelTranspose : C(X × X,ℝ) →L[ℝ] C(X × X,ℝ) :=
  ContinuousMap.compCLM ℝ ℝ (⟨Prod.swap, continuous_swap⟩ : C(X × X, X × X))

theorem hilbertKernel_transpose_inner (k : C(X × X,ℝ)) (f h : RealL2 μ) :
    ⟪hilbertKernel μ k f,h⟫ = ⟪f,hilbertKernel μ (kernelTranspose k) h⟫ := by
  let S : Set C(X × X,ℝ) := {k |
    ⟪hilbertKernel μ k f,h⟫ = ⟪f,hilbertKernel μ (kernelTranspose k) h⟫}
  have h1 : Continuous (fun k : C(X × X,ℝ) => hilbertKernel μ k f) :=
    (ContinuousLinearMap.apply ℝ _ f).continuous.comp (hilbertKernelMap μ).continuous
  have h2 : Continuous (fun k : C(X × X,ℝ) => hilbertKernel μ (kernelTranspose k) h) :=
    ((ContinuousLinearMap.apply ℝ _ h).continuous.comp (hilbertKernelMap μ).continuous).comp
      kernelTranspose.continuous
  have closed : IsClosed S := isClosed_eq (h1.inner continuous_const) (continuous_const.inner h2)
  have sub : (Submodule.span ℝ (separatedKernels X X) : Set C(X × X,ℝ)) ⊆ S := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q mem =>
        obtain ⟨⟨a,b⟩,rfl⟩ := mem
        change ⟪hilbertKernel μ (separated a b) f,h⟫ =
          ⟪f,hilbertKernel μ (kernelTranspose (separated a b)) h⟫
        have tr : kernelTranspose (separated a b) = separated b a := by
          ext p
          change a p.2 * b p.1 = b p.1 * a p.2
          exact mul_comm _ _
        rw [tr,hilbertKernel_separated,hilbertKernel_separated]
        simp only [ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
          real_inner_smul_left,real_inner_smul_right]
        rw [real_inner_comm (ContinuousMap.toLp 2 μ ℝ b) f,mul_comm]
    | zero =>
        change ⟪hilbertKernelMap μ 0 f,h⟫ = ⟪f,hilbertKernelMap μ (kernelTranspose 0) h⟫
        simp
    | add a b ha hb ia ib =>
        change ⟪hilbertKernel μ (a+b) f,h⟫ = ⟪f,hilbertKernel μ (kernelTranspose (a+b)) h⟫
        rw [map_add,hilbertKernel_add,hilbertKernel_add,add_apply,
          add_apply,inner_add_left,inner_add_right]
        exact congrArg₂ (· + ·) ia ib
    | smul r a ha ia =>
        change ⟪hilbertKernel μ (r • a) f,h⟫ = ⟪f,hilbertKernel μ (kernelTranspose (r • a)) h⟫
        rw [map_smul,hilbertKernel_smul,hilbertKernel_smul,
          smul_apply,smul_apply,
          real_inner_smul_left,real_inner_smul_right]
        exact congrArg (r * ·) ia
  apply closed.closure_subset_iff.mpr sub
  exact Metric.mem_closure_iff.mpr fun ε pos => by
    obtain ⟨q,hq,near⟩ := approximate_separated_kernel k pos
    exact ⟨q,hq,by simpa [dist_eq_norm,norm_sub_rev] using near⟩

theorem hilbertKernel_isSymmetric (k : C(X × X,ℝ)) (h : ∀ x y, k (y,x) = k (x,y)) :
    (hilbertKernel μ k).IsSymmetric := by
  have eq : kernelTranspose k = k := by
    ext x
    exact h x.1 x.2
  intro f g
  change ⟪hilbertKernel μ k f,g⟫ = ⟪f,hilbertKernel μ k g⟫
  simpa only [eq] using hilbertKernel_transpose_inner μ k f g

end CompactLascar
