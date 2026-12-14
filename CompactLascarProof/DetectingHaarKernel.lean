module

public import CompactLascarProof.HaarRegularRepresentation
public import CompactLascarProof.HilbertKernelSymmetry

@[expose] public section


/-! A symmetric left-invariant continuous kernel whose range is
moved by a specified nonidentity group element. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open MeasureTheory Set
namespace CompactLascar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]

def translateKernel (a : C(G,ℝ)) : C(G × G,ℝ) :=
  ⟨fun p => a (p.1⁻¹ * p.2),a.continuous.comp (continuous_fst.inv.mul continuous_snd)⟩

omit [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem symmetric_translateKernel (a : C(G,ℝ)) (ha : ∀ x, a x⁻¹ = a x) (x y : G) :
    translateKernel a (y,x) = translateKernel a (x,y) := by
  change a (y⁻¹*x) = a (x⁻¹*y)
  simpa only [mul_inv_rev,inv_inv] using ha (x⁻¹*y)

omit [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem translatedKernelRow (a : C(G,ℝ)) (g x : G) :
    (kernelRow (translateKernel a) x).comp (leftTranslateMap g⁻¹) =
      kernelRow (translateKernel a) (g⁻¹*x) := by
  ext y
  change a (x⁻¹*((g⁻¹)⁻¹*y)) = a ((g⁻¹*x)⁻¹*y)
  rw [mul_inv_rev,inv_inv,mul_assoc]

omit [T2Space G] in
theorem hilbertKernel_commutes_regular (a : C(G,ℝ)) (g : G) (f : RealL2 μ) :
    hilbertKernel μ (translateKernel a) (haarRegularRepresentation μ g f) =
      haarRegularRepresentation μ g (hilbertKernel μ (translateKernel a) f) := by
  change ContinuousMap.toLp 2 μ ℝ (hilbertKernelFunction μ _ _) =
    haarRegularRepresentation μ g (ContinuousMap.toLp 2 μ ℝ (hilbertKernelFunction μ _ _))
  rw [haarRegularRepresentation_toLp]
  congr 1
  ext x
  let r := haarRegularRepresentation μ
  let v := ContinuousMap.toLp 2 μ ℝ (kernelRow (translateKernel a) x)
  have h := (r g⁻¹).inner_map_map v (r g f)
  have hg : r g⁻¹ (r g f) = f := by
    change (r g⁻¹ * r g) f = f
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  change ⟪v,r g f⟫ =
    ⟪ContinuousMap.toLp 2 μ ℝ (kernelRow (translateKernel a) (g⁻¹*x)),f⟫
  rw [hg] at h
  rw [show r g⁻¹ v = ContinuousMap.toLp 2 μ ℝ (kernelRow (translateKernel a) (g⁻¹*x)) from by
    rw [show r g⁻¹ v = ContinuousMap.toLp 2 μ ℝ
      ((kernelRow (translateKernel a) x).comp (leftTranslateMap g⁻¹)) from
        haarRegularRepresentation_toLp μ _ _, translatedKernelRow]] at h
  exact h.symm

omit [MeasurableSpace G] [BorelSpace G] in
theorem exists_inversion_symmetric_bump {g : G} (hg : g ≠ 1) :
    ∃ a : C(G,ℝ), (∀ x, a x⁻¹ = a x) ∧ a 1 = 1 ∧ a g = 0 := by
  have hdis : Disjoint ({g} : Set G) ({1} : Set G) := Set.disjoint_singleton.mpr hg
  obtain ⟨p,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := g)) (isClosed_singleton (x := (1 : G))) hdis
  let a : C(G,ℝ) := ⟨fun x => p x * p x⁻¹, p.continuous.mul (p.continuous.comp continuous_inv)⟩
  refine ⟨a,?_,?_,?_⟩
  · intro x
    change p x⁻¹ * p (x⁻¹)⁻¹ = p x * p x⁻¹
    rw [inv_inv,mul_comm]
  · change p 1 * p (1 : G)⁻¹ = 1
    have h : p 1 = (1 : ℝ) := h1 (Set.mem_singleton 1)
    rw [inv_one,h,one_mul]
  · change p g * p g⁻¹ = 0
    have h : p g = (0 : ℝ) := h0 (Set.mem_singleton g)
    rw [h,zero_mul]

omit [T2Space G] in
theorem hilbertKernel_regular_moved [μ.IsOpenPosMeasure]
    (a : C(G,ℝ)) {g : G} (hg : a 1 ≠ a g) :
    (haarRegularRepresentation μ g).toLinearIsometry.toContinuousLinearMap.comp
      (hilbertKernel μ (translateKernel a)) ≠ hilbertKernel μ (translateKernel a) := by
  intro eq
  let k := translateKernel a
  let s : C(G,ℝ) →L[ℝ] RealL2 μ := ContinuousMap.toLp 2 μ ℝ
  let d := s (kernelRow k (g⁻¹)) - s (kernelRow k 1)
  have heq : haarRegularRepresentation μ g (hilbertKernel μ k d) =
      hilbertKernel μ k d :=
    congrArg (fun T : RealL2 μ →L[ℝ] RealL2 μ => T d) eq
  change haarRegularRepresentation μ g (s (hilbertKernelFunction μ k d)) =
    s (hilbertKernelFunction μ k d) at heq
  rw [haarRegularRepresentation_toLp] at heq
  have hf := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μ heq
  have hv := congrArg (fun f : C(G,ℝ) => f 1) hf
  have dv : ⟪s (kernelRow k g⁻¹),d⟫ = ⟪s (kernelRow k 1),d⟫ := by
    simpa [hilbertKernelFunction,leftTranslateMap] using hv
  have zero : ⟪d,d⟫ = 0 := by
    change ⟪s (kernelRow k (g⁻¹)) - s (kernelRow k 1),d⟫ = 0
    rw [inner_sub_left,dv,sub_self]
  have ze : d = 0 := inner_self_eq_zero.mp zero
  have kn : s (kernelRow k (g⁻¹)) = s (kernelRow k 1) := sub_eq_zero.mp ze
  have kn' := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μ kn
  have snd := congrArg (fun f : C(G,ℝ) => f 1) kn'
  apply hg
  change a ((g⁻¹)⁻¹ * 1) = a ((1 : G)⁻¹ * 1) at snd
  simpa only [inv_inv,inv_one,mul_one] using snd.symm

end CompactLascar
