module

public import Mathlib.GroupTheory.CosetCover
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section


/-! Finite avoidance of forbidden values in infinite orbits. -/
noncomputable section
open scoped Classical Pointwise
open Set
namespace CompactLascar

variable {G X ι : Type*} [Group G] [MulAction G X]

theorem exists_smul_ne_of_infinite_orbit
    (s : Finset ι) (x y : ι → X)
    (unbounded : ∀ i ∈ s, Infinite (MulAction.orbit G (x i))) :
    ∃ g : G, ∀ i ∈ s, g • x i ≠ y i := by
  classical
  let s' := s.filter fun i => ∃ g : G, g • x i = y i
  let r (i : ι) := if h : ∃ g : G, g • x i = y i then h.choose else 1
  let H (i : ι) := MulAction.stabilizer G (x i)
  by_contra! no
  have cover : (⋃ i ∈ s', r i • (H i : Set G)) = univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨i,hi,eq⟩ := no g
    have h : ∃ h : G, h • x i = y i := ⟨g,eq⟩
    refine Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨hi,h⟩,?_⟩⟩
    have hr : r i • x i = y i := by
      change (if h : ∃ g : G, g • x i = y i then h.choose else 1) • x i = y i
      rw [dite_eq_left h]
      exact h.choose_spec
    have stab : (r i)⁻¹ * g ∈ H i := by
      change ((r i)⁻¹ * g) • x i = x i
      rw [mul_smul,eq,← hr,inv_smul_smul]
    exact ⟨(r i)⁻¹ * g,stab,by simp [smul_eq_mul]⟩
  obtain ⟨i,hi,finite⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover cover
  let := finite
  let := unbounded i (Finset.mem_filter.mp hi).1
  have : Finite (MulAction.orbit G (x i)) :=
    Finite.of_injective _ (MulAction.orbitEquivQuotientStabilizer G (x i)).injective
  exact _root_.not_finite (MulAction.orbit G (x i))

end CompactLascar
