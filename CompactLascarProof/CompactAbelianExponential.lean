module

public import CompactLascarProof.CompactLinearIdentityComponent
public import Mathlib.Topology.Algebra.Group.Neighborhood

@[expose] public section


/-! The exponential of a nontrivial connected compact abelian linear
group has a nonzero period. -/
noncomputable section
open scoped Classical Topology
open Set Filter
namespace CompactLascar

variable {A R : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A]
  [CompleteSpace A] [FiniteDimensional ℝ A]
variable [Group R] [TopologicalSpace R] [CompactSpace R] [IsTopologicalGroup R]
variable (ρ : R →* Aˣ) (hρ : Continuous (unitRepresentation ρ))
variable (inj : Function.Injective (unitRepresentation ρ))

omit [FiniteDimensional ℝ A] [IsTopologicalGroup R] in
theorem commute_of_exp_commutes (X Y : representationLieAlgebra ρ hρ)
    (hR : ∀ a b : R, Commute a b) : Commute X.val Y.val := by
  have closed (Z : A) : IsClosed {x : A | Commute x Z} :=
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  have h (s t : ℝ) : Commute (NormedSpace.exp (s • X.val)) (NormedSpace.exp (t • Y.val)) := by
    rw [← exponentialLift_value ρ hρ X s,← exponentialLift_value ρ hρ Y t]
    exact ((hR _ _).map ρ).map (Units.coeHom A)
  have transfer (q : A) (Z : A) (hc : ∀ t : ℝ, Commute (NormedSpace.exp (t • q)) Z) :
      Commute q Z := by
    apply (closed Z).mem_of_tendsto (exp_smul_slope_tendsto q)
    exact Eventually.of_forall fun t => ((hc t).sub_left (Commute.one_left _)).smul_left _
  have hx (t : ℝ) : Commute (NormedSpace.exp (t • Y.val)) X.val :=
    (transfer X.val _ (fun s => h s t)).symm
  exact (transfer Y.val _ hx).symm

def abelianExpHom (hR : ∀ a b : R, Commute a b) :
    Multiplicative (representationLieAlgebra ρ hρ) →* R where
  toFun X := exponentialLift ρ hρ X.toAdd 1
  map_one' := by
    apply inj
    rw [exponentialLift_value]
    change NormedSpace.exp (1 • (0 : A)) = unitRepresentation ρ 1
    rw [smul_zero,NormedSpace.exp_zero]
    exact congrArg Units.val (map_one ρ).symm
  map_mul' X Y := by
    apply inj
    have hm : unitRepresentation ρ
        (exponentialLift ρ hρ X.toAdd 1 * exponentialLift ρ hρ Y.toAdd 1) =
        unitRepresentation ρ (exponentialLift ρ hρ X.toAdd 1) *
          unitRepresentation ρ (exponentialLift ρ hρ Y.toAdd 1) :=
      congrArg Units.val (map_mul ρ _ _)
    change unitRepresentation ρ (exponentialLift ρ hρ (X.toAdd+Y.toAdd) 1) = _
    rw [hm,exponentialLift_value,exponentialLift_value,exponentialLift_value,one_smul,one_smul,one_smul]
    exact NormedSpace.exp_add_of_commute (commute_of_exp_commutes ρ hρ _ _ hR)

omit [FiniteDimensional ℝ A] [IsTopologicalGroup R] in
theorem abelianExpHom_value (hR : ∀ a b : R, Commute a b)
    (X : Multiplicative (representationLieAlgebra ρ hρ)) :
    unitRepresentation ρ (abelianExpHom ρ hρ inj hR X) = NormedSpace.exp X.toAdd.val := by
  change unitRepresentation ρ (exponentialLift ρ hρ X.toAdd 1) = _
  rw [exponentialLift_value,one_smul]

theorem abelianExpHom_isOpen (hR : ∀ a b : R, Commute a b) :
    IsOpenMap (abelianExpHom ρ hρ inj hR) := by
  let expR := abelianExpHom ρ hρ inj hR
  apply IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr
  intro U hU
  let S : Set (representationLieAlgebra ρ hρ) := Multiplicative.ofAdd ⁻¹' (expR ⁻¹' U)
  have hs : S ∈ 𝓝 0 := hU
  have near := exp_image_mem_nhdsWithin_compactUnitSubgroup ρ.range (unitSubgroupCarrier_compact ρ hρ) hs
  have hq : Tendsto (unitRepresentation ρ) (𝓝 (1 : R)) (𝓝[unitSubgroupCarrier ρ.range] (1 : A)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have eq : unitRepresentation ρ (1 : R) = (1 : A) := congrArg Units.val (map_one ρ)
      rw [← eq]
      exact hρ.continuousAt
    · exact Eventually.of_forall (fun r => ⟨ρ r,⟨r,rfl⟩,rfl⟩)
  exact (hq.eventually near).mono (fun r hr => by
    obtain ⟨x,hx,eq⟩ := hr
    have rr : expR (Multiplicative.ofAdd x) = r := by
      apply inj
      exact (abelianExpHom_value ρ hρ inj hR _).trans eq
    exact rr ▸ hx)

theorem abelianExpHom_surjective [PreconnectedSpace R]
    (hR : ∀ a b : R, Commute a b) :
    Function.Surjective (abelianExpHom ρ hρ inj hR) := by
  let r := abelianExpHom ρ hρ inj hR
  have op : IsOpen (r.range : Set R) := by
    rw [MonoidHom.coe_range,← Set.image_univ]
    exact abelianExpHom_isOpen ρ hρ inj hR _ isOpen_univ
  let O : OpenSubgroup R := ⟨r.range,op⟩
  exact fun x => isPreconnected_univ.subset_isClopen ⟨O.isClosed,O.isOpen⟩
    ⟨1,mem_univ _,r.range.one_mem⟩ (mem_univ x)

omit [FiniteDimensional ℝ A] [IsTopologicalGroup R] in
theorem abelianExpHom_continuous (hR : ∀ a b : R, Commute a b) :
    Continuous (abelianExpHom ρ hρ inj hR) := by
  let e := (hρ.isClosedEmbedding inj).isEmbedding
  apply e.continuous_iff.mpr
  change Continuous (fun X => unitRepresentation ρ (abelianExpHom ρ hρ inj hR X))
  simp_rw [abelianExpHom_value]
  exact NormedSpace.exp_continuous.comp continuous_subtype_val

include inj in
theorem compact_abelian_exponential_period [PreconnectedSpace R] [Nontrivial R]
    (hR : ∀ a b : R, Commute a b) :
    ∃ X : representationLieAlgebra ρ hρ, X.val ≠ 0 ∧ NormedSpace.exp X.val = 1 := by
  let expR := abelianExpHom ρ hρ inj hR
  have surj := abelianExpHom_surjective ρ hρ inj hR
  let : Nontrivial (representationLieAlgebra ρ hρ) :=
    Function.Surjective.nontrivial surj
  by_contra! no
  have expInj : Function.Injective expR := by
    apply (injective_iff_map_eq_one expR).mpr
    intro x hx
    have hexp : NormedSpace.exp x.toAdd.val = 1 := by
      rw [← abelianExpHom_value ρ hρ inj hR x,show abelianExpHom ρ hρ inj hR x = 1 from hx]
      exact congrArg Units.val (map_one ρ)
    have zero : x.toAdd.val = 0 := by
      by_contra nz
      exact no x.toAdd nz hexp
    exact show x.toAdd = 0 from Subtype.ext zero
  let e : Multiplicative (representationLieAlgebra ρ hρ) ≃ R :=
    Equiv.ofBijective expR ⟨expInj,surj⟩
  let E : Multiplicative (representationLieAlgebra ρ hρ) ≃ₜ R :=
    e.toHomeomorphOfContinuousOpen (abelianExpHom_continuous ρ hρ inj hR) (abelianExpHom_isOpen ρ hρ inj hR)
  have compact : CompactSpace (representationLieAlgebra ρ hρ) := E.symm.compactSpace
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace (representationLieAlgebra ρ hρ))) compact

end CompactLascar
