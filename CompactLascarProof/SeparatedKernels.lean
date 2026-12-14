module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section


/-! Continuous kernels on a compact Hausdorff product can be
uniformly approximated by linear combinations of separated functions. -/
noncomputable section
open scoped Classical Pointwise
open Set
namespace CompactLascar

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def separated (f : C(X,ℝ)) (g : C(Y,ℝ)) : C(X × Y,ℝ) :=
  f.comp ContinuousMap.fst * g.comp ContinuousMap.snd

def separatedKernels (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Set C(X × Y,ℝ) :=
  Set.range fun fg : C(X,ℝ) × C(Y,ℝ) => separated fg.1 fg.2

theorem separated_mul (a c : C(X,ℝ)) (b d : C(Y,ℝ)) :
    separated a b * separated c d = separated (a*c) (b*d) := by
  ext x
  change (a x.1 * b x.2) * (c x.1 * d x.2) = (a x.1 * c x.1) * (b x.2 * d x.2)
  ring

def separatedAlgebra (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Subalgebra ℝ C(X × Y,ℝ) where
  carrier := Submodule.span ℝ (separatedKernels X Y)
  zero_mem' := (Submodule.span ℝ (separatedKernels X Y)).zero_mem
  add_mem' := (Submodule.span ℝ (separatedKernels X Y)).add_mem
  one_mem' := Submodule.subset_span (show (1 : C(X × Y,ℝ)) ∈ separatedKernels X Y from
    ⟨(1,1),by ext x; simp [separated]⟩)
  algebraMap_mem' r := Submodule.subset_span (show algebraMap ℝ C(X × Y,ℝ) r ∈ separatedKernels X Y from
    ⟨(ContinuousMap.const X r,1),by ext x; simp [separated]⟩)
  mul_mem' := by
    intro x y hx hy
    let S := separatedKernels X Y
    have h : x*y ∈ Submodule.span ℝ S * Submodule.span ℝ S := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_,⟨⟨a,b⟩,rfl⟩,_,⟨⟨c,d⟩,rfl⟩,rfl⟩
    exact ⟨(a*c,b*d),(separated_mul a c b d).symm⟩

variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

theorem continuous_separates_pair {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {x y : Z} (h : x ≠ y) : ∃ f : C(Z,ℝ), f x ≠ f y := by
  obtain ⟨f,hx,hy,_⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x)) (isClosed_singleton (x := y)) (Set.disjoint_singleton.mpr h)
  have a : f x = 0 := hx (Set.mem_singleton x)
  have b : f y = 1 := hy (Set.mem_singleton y)
  exact ⟨f,by rw [a,b]; norm_num⟩

theorem separatedAlgebra_separates : (separatedAlgebra X Y).SeparatesPoints := by
  intro x y h
  by_cases hx : x.1 = y.1
  · have hy : x.2 ≠ y.2 := fun eq => h (Prod.ext hx eq)
    obtain ⟨f,hf⟩ := continuous_separates_pair hy
    have hm : separated (1 : C(X,ℝ)) f ∈ separatedKernels X Y := ⟨(1,f),rfl⟩
    have ha : separated (1 : C(X,ℝ)) f ∈ separatedAlgebra X Y := Submodule.subset_span hm
    refine ⟨separated 1 f,⟨separated 1 f,ha,rfl⟩,?_⟩
    simpa [separated] using hf
  · obtain ⟨f,hf⟩ := continuous_separates_pair hx
    have hm : separated f (1 : C(Y,ℝ)) ∈ separatedKernels X Y := ⟨(f,1),rfl⟩
    have ha : separated f (1 : C(Y,ℝ)) ∈ separatedAlgebra X Y := Submodule.subset_span hm
    refine ⟨separated f 1,⟨separated f 1,ha,rfl⟩,?_⟩
    simpa [separated] using hf

theorem approximate_separated_kernel (k : C(X × Y,ℝ)) {ε : ℝ} (pos : 0 < ε) :
    ∃ q ∈ Submodule.span ℝ (separatedKernels X Y), ‖q-k‖ < ε := by
  obtain ⟨q,hq⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (separatedAlgebra X Y) separatedAlgebra_separates k ε pos
  exact ⟨q.val,q.property,hq⟩

end CompactLascar
