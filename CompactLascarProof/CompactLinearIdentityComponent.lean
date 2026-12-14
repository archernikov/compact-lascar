module

public import CompactLascarProof.ExponentialTransverse
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section


/-! The identity component of a compact linear group is generated
by its one-parameter exponential subgroups. -/
noncomputable section
open scoped Classical Topology
open Filter Set
namespace CompactLascar

variable {A R : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A]
  [CompleteSpace A]
variable [Group R] [TopologicalSpace R] [CompactSpace R]
variable (ρ : R →* Aˣ)

abbrev unitRepresentation (r : R) : A := (ρ r : A)

omit [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A]
  [TopologicalSpace R] [CompactSpace R] in
theorem unitSubgroupCarrier_range :
    unitSubgroupCarrier ρ.range = Set.range (unitRepresentation ρ) := by
  rw [unitSubgroupCarrier,MonoidHom.coe_range]
  exact (Set.range_comp _ _).symm

omit [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A] in
theorem unitSubgroupCarrier_compact (hρ : Continuous (unitRepresentation ρ)) :
    IsCompact (unitSubgroupCarrier ρ.range) := by
  rw [unitSubgroupCarrier_range]
  exact isCompact_range hρ

variable (hρ : Continuous (unitRepresentation ρ))

def representationLieAlgebra : Submodule ℝ A :=
  compactUnitLieAlgebra ρ.range (unitSubgroupCarrier_compact ρ hρ)

theorem exponentialLift_exists (X : representationLieAlgebra ρ hρ) (t : ℝ) :
    ∃ r : R, unitRepresentation ρ r = NormedSpace.exp (t • X.val) := by
  change NormedSpace.exp (t • X.val) ∈ Set.range (unitRepresentation ρ)
  rw [← unitSubgroupCarrier_range]
  exact X.property t

def exponentialLift (X : representationLieAlgebra ρ hρ) (t : ℝ) : R :=
  (exponentialLift_exists ρ hρ X t).choose

@[simp]
theorem exponentialLift_value (X : representationLieAlgebra ρ hρ) (t : ℝ) :
    unitRepresentation ρ (exponentialLift ρ hρ X t) = NormedSpace.exp (t • X.val) :=
  (exponentialLift_exists ρ hρ X t).choose_spec

variable (inj : Function.Injective (unitRepresentation ρ))

include inj in
theorem exponentialLift_continuous (X : representationLieAlgebra ρ hρ) :
    Continuous (exponentialLift ρ hρ X) := by
  have emb := (hρ.isClosedEmbedding inj).isEmbedding
  refine emb.continuous_iff.mpr ?_
  simpa only [Function.comp_def,exponentialLift_value] using
    (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => NormedSpace.exp (t • X.val)))

include inj in
theorem exponentialLift_zero (X : representationLieAlgebra ρ hρ) :
    exponentialLift ρ hρ X 0 = 1 := by
  apply inj
  rw [exponentialLift_value,zero_smul,NormedSpace.exp_zero]
  exact congrArg Units.val (map_one ρ).symm

variable [IsTopologicalGroup R]

include inj in
theorem exponentialLift_mem_identityComponent (X : representationLieAlgebra ρ hρ) (t : ℝ) :
    exponentialLift ρ hρ X t ∈ Subgroup.connectedComponentOfOne R := by
  change exponentialLift ρ hρ X t ∈ connectedComponent (1 : R)
  rw [← exponentialLift_zero ρ hρ inj X]
  exact (exponentialLift_continuous ρ hρ inj X).image_connectedComponent_subset 0
    ⟨t,by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,rfl⟩

def exponentialGenerators : Set R :=
  Set.range (fun X : representationLieAlgebra ρ hρ => exponentialLift ρ hρ X 1)

variable [FiniteDimensional ℝ A]

include inj in
theorem component_eq_closure_exponential :
    Subgroup.closure (exponentialGenerators ρ hρ) = Subgroup.connectedComponentOfOne R := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨X,rfl⟩
    exact exponentialLift_mem_identityComponent ρ hρ inj X 1
  · let K := Subgroup.closure (exponentialGenerators ρ hρ)
    have h : Set.range (fun X : representationLieAlgebra ρ hρ => NormedSpace.exp X.val) ∈
        𝓝[unitSubgroupCarrier ρ.range] (1 : A) :=
      exp_mem_nhdsWithin_compactUnitSubgroup ρ.range (unitSubgroupCarrier_compact ρ hρ)
    have hj₀ : Tendsto (unitRepresentation ρ) (𝓝 (1 : R)) (𝓝 (1 : A)) := by
      have eq : unitRepresentation ρ (1 : R) = (1 : A) := congrArg Units.val (map_one ρ)
      rw [← eq]
      exact hρ.continuousAt
    have hj : Tendsto (unitRepresentation ρ) (𝓝 (1 : R)) (𝓝[unitSubgroupCarrier ρ.range] (1 : A)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hj₀,Eventually.of_forall fun r => ⟨ρ r,⟨r,rfl⟩,rfl⟩⟩
    have near : (K : Set R) ∈ 𝓝 (1 : R) := (hj.eventually h).mono (fun r hr => by
      obtain ⟨X,hX⟩ := hr
      have eq : exponentialLift ρ hρ X 1 = r := by
        apply inj
        rwa [exponentialLift_value,one_smul]
      exact Subgroup.subset_closure ⟨X,eq⟩)
    let Kopen : OpenSubgroup R := ⟨K,K.isOpen_of_mem_nhds near⟩
    exact isPreconnected_connectedComponent.subset_isClopen
      ⟨Kopen.isClosed,Kopen.isOpen⟩ ⟨1,mem_connectedComponent,K.one_mem⟩

end CompactLascar
