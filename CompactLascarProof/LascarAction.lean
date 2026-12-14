module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Maps.Basic

@[expose] public section


/-! The quotient calculation in the Lascar group proof, for an abstract
automorphism action. The hypotheses record the outputs needed from the
model-theoretic construction. -/

namespace CompactLascar

open Function Topology

variable {A G V : Type*} [Group A] [Group G] [MulAction A V]

/-- Preservation of all ordered phase differences gives a translation action. -/
def translation (t : V → G) (a : V)
    (preserves : ∀ σ : A, ∀ x y, (t (σ • x))⁻¹ * t (σ • y) = (t x)⁻¹ * t y) :
    A →* G where
  toFun σ := t (σ • a) * (t a)⁻¹
  map_one' := by simp
  map_mul' σ τ := by
    have h := preserves σ a (τ • a)
    have e := congrArg (fun z => t (σ • a) * z * (t a)⁻¹) h
    simpa [mul_smul, mul_assoc] using e

theorem translation_smul (t : V → G) (a : V)
    (preserves : ∀ σ : A, ∀ x y, (t (σ • x))⁻¹ * t (σ • y) = (t x)⁻¹ * t y)
    (σ : A) (x : V) :
    t (σ • x) = translation t a preserves σ * t x := by
  have h := congrArg (fun z => t (σ • a) * z) (preserves σ a x)
  simpa [translation, mul_assoc] using h

/-- It suffices that the orbit of one point meets every phase. -/
theorem translation_surjective (t : V → G) (a : V)
    (preserves : ∀ σ : A, ∀ x y, (t (σ • x))⁻¹ * t (σ • y) = (t x)⁻¹ * t y)
    (orbit : Surjective fun σ : A => t (σ • a)) :
    Surjective (translation t a preserves) := by
  intro g
  obtain ⟨σ, hσ⟩ := orbit (g * t a)
  change t (σ • a) = g * t a at hσ
  exact ⟨σ, by change t (σ • a) * (t a)⁻¹ = g; rw [hσ]; simp⟩

/-- Pointwise stabilizers of the designated subsets generate the kernel
when each phase-preserving automorphism can be factored into two such
stabilizers. -/
theorem translation_ker (t : V → G) (a : V)
    (preserves : ∀ σ : A, ∀ x y, (t (σ • x))⁻¹ * t (σ • y) = (t x)⁻¹ * t y)
    {I : Type*} (models : I → Set V) (nonempty : ∀ i, (models i).Nonempty)
    (factor : ∀ σ : A, (∀ x, t (σ • x) = t x) →
      ∃ (i j : I) (τ : A), (∀ x ∈ models i, τ • x = x) ∧
        (∀ x ∈ models j, (τ⁻¹ * σ) • x = x)) :
    Subgroup.closure {σ : A | ∃ i, ∀ x ∈ models i, σ • x = x} =
      (translation t a preserves).ker := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro σ ⟨i, fix⟩
    obtain ⟨x, hx⟩ := nonempty i
    have h := translation_smul t a preserves σ x
    rw [fix x hx] at h
    exact MonoidHom.mem_ker.mpr (by
      have e := congrArg (fun z => z * (t x)⁻¹) h
      simpa [mul_assoc] using e.symm)
  · intro σ h
    have hσ := MonoidHom.mem_ker.mp h
    obtain ⟨i, j, τ, hi, hj⟩ := factor σ (fun x => by
      simpa [hσ] using translation_smul t a preserves σ x)
    have h₁ := Subgroup.subset_closure (k := {σ : A | ∃ i, ∀ x ∈ models i, σ • x = x})
      (show ∃ i, ∀ x ∈ models i, τ • x = x from ⟨i, hi⟩)
    have h₂ := Subgroup.subset_closure (k := {σ : A | ∃ i, ∀ x ∈ models i, σ • x = x})
      (show ∃ j, ∀ x ∈ models j, (τ⁻¹ * σ) • x = x from ⟨j, hj⟩)
    simpa [mul_assoc] using Subgroup.mul_mem _ h₁ h₂

/-- The first isomorphism theorem with the compact quotient topology
supplied by a presentation of the quotient as the image of a type space. -/
noncomputable def quotientHomeomorph {B H S : Type*} [Group B] [Group H]
    (ρ : B →* H) (onto : Surjective ρ)
    [TopologicalSpace (B ⧸ ρ.ker)] [CompactSpace (B ⧸ ρ.ker)]
    [TopologicalSpace H] [T2Space H] [TopologicalSpace S]
    (q : S → B ⧸ ρ.ker) (hq : IsQuotientMap q)
    (continuousPresentation : Continuous (QuotientGroup.quotientKerEquivOfSurjective ρ onto ∘ q)) :
    (B ⧸ ρ.ker) ≃ₜ H :=
  (hq.continuous_iff.mpr continuousPresentation).homeoOfEquivCompactToT2

end CompactLascar

#print axioms CompactLascar.translation_ker
#print axioms CompactLascar.quotientHomeomorph
