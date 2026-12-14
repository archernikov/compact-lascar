module

public import CompactLascarProof.CompactLinearIdentityComponent

@[expose] public section


/-! The exponential neighborhood gives openness of the identity
component of a compact linear group. -/
noncomputable section
open scoped Classical Topology
open Filter Set
namespace CompactLascar

variable {A R : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A]
  [CompleteSpace A] [FiniteDimensional ℝ A]
variable [Group R] [TopologicalSpace R] [CompactSpace R] [IsTopologicalGroup R]
variable (ρ : R →* Aˣ) (hρ : Continuous (unitRepresentation ρ))
variable (inj : Function.Injective (unitRepresentation ρ))

omit [IsTopologicalGroup R] in
theorem compactLinear_eventually_exp :
    ∀ᶠ r : R in 𝓝 1, ∃ X : representationLieAlgebra ρ hρ,
      NormedSpace.exp X.val = unitRepresentation ρ r := by
  have h := exp_mem_nhdsWithin_compactUnitSubgroup ρ.range (unitSubgroupCarrier_compact ρ hρ)
  have ht : Tendsto (unitRepresentation ρ) (𝓝 (1 : R)) (𝓝[unitSubgroupCarrier ρ.range] (1 : A)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have eq : unitRepresentation ρ (1 : R) = (1 : A) := congrArg Units.val (map_one ρ)
      rw [← eq]
      exact hρ.continuousAt
    · exact Eventually.of_forall fun r => ⟨ρ r,⟨r,rfl⟩,rfl⟩
  exact ht.eventually h

include hρ inj in
theorem compactLinear_identityComponent_open :
    IsOpen (connectedComponent (1 : R)) := by
  apply (Subgroup.connectedComponentOfOne R).isOpen_of_mem_nhds
  exact (compactLinear_eventually_exp ρ hρ).mono fun r ⟨X,hX⟩ => by
    have eq : exponentialLift ρ hρ X 1 = r := by
      apply inj
      rwa [exponentialLift_value,one_smul]
    exact eq ▸ exponentialLift_mem_identityComponent ρ hρ inj X 1

end CompactLascar
