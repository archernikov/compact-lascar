module

public import CompactLascarProof.UnitarySupplement
public import CompactLascarProof.CompactAbelianExponential
public import CompactLascarProof.PeriodCharacterObstruction

@[expose] public section


/-! The closed normal supplement misses a point of the prescribed
connected normal subgroup. In the abelian case a period character
detects a point even after taking the closure of the supplement. -/
noncomputable section
open scoped Classical Matrix Matrix.Norms.Operator Topology
open Set Filter Matrix
namespace CompactLascar

variable {n R : Type*} [Fintype n] [DecidableEq n]
variable [Group R] [TopologicalSpace R] [CompactSpace R] [IsTopologicalGroup R] [T2Space R]
variable (ρ : R →* unitary (ComplexMat n))

local instance : NormedAlgebra ℝ (ComplexMat n) :=
  NormedAlgebra.restrictScalars ℝ ℂ (ComplexMat n)
local instance : NormedAlgebra ℚ (ComplexMat n) :=
  NormedAlgebra.restrictScalars ℚ ℂ (ComplexMat n)
local instance : FiniteDimensional ℝ (ComplexMat n) :=
  inferInstanceAs (FiniteDimensional ℝ (n → n → ℂ))

omit [Fintype n] [DecidableEq n] in
private theorem matrixContinuousStar : ContinuousStar (ComplexMat n) := by
  constructor
  change Continuous (fun A : n → n → ℂ => fun i j => star (A j i))
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have row : Continuous (fun A : n → n → ℂ => A j) := continuous_apply j
  have entry : Continuous (fun h : n → ℂ => h i) := continuous_apply i
  exact (entry.comp row).star

variable (hρ : Continuous (unitRepresentation (unitaryAsUnits ρ)))
variable (P : Subgroup R) [P.Normal] (hP : IsClosed (P : Set R))
variable (inj : Function.Injective (unitaryValue ρ))

omit [T2Space R] [IsTopologicalGroup R] in
theorem unitaryLieAlgebra_skew {X : ComplexMat n} (hx : X ∈ unitaryLieAlgebra ρ hρ) :
    Xᴴ = -X := by
  exact @exponentialDirections_skew (ComplexMat n) inferInstance inferInstance inferInstance
    inferInstance matrixContinuousStar inferInstance (unitaryAsUnits ρ).range (by
      rintro _ ⟨_,⟨r,rfl⟩,rfl⟩
      exact (ρ r).property) X hx

include hρ hP inj in
theorem abelian_unitarySubgroup_central (conn : IsConnected (P : Set R))
    (abelian : ∀ a b : P, Commute a b) :
    P ≤ Subgroup.centralizer (Subgroup.connectedComponentOfOne R : Set R) := by
  let B := unitarySupplement ρ hρ P hP
  have pr := unitarySupplement_sup_identityComponent ρ hρ P hP inj conn
  have cent := unitarySupplement_centralizes ρ hρ P hP inj conn
  intro x hx
  apply Subgroup.mem_centralizer_iff.mpr
  intro r hr
  have hr' : r ∈ P ⊔ B := pr.symm ▸ hr
  let : B.Normal := unitarySupplement_normal ρ hρ P hP inj
  obtain ⟨p,hp,b,hb,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hr'
  have pcomm : Commute p x := congrArg Subtype.val (abelian ⟨p,hp⟩ ⟨x,hx⟩).eq
  have bcomm : Commute b x := ((Subgroup.mem_centralizer_iff.mp (cent hb)) x hx).symm
  exact (pcomm.mul_left bcomm).eq

set_option maxHeartbeats 1500000 in
include inj in
theorem unitarySupplement_proper (conn : IsConnected (P : Set R)) (nt : ∃ p ∈ P, p ≠ 1) :
    ∃ p ∈ P, p ∉ unitarySupplement ρ hρ P hP := by
  let B := unitarySupplement ρ hρ P hP
  have cent := unitarySupplement_centralizes ρ hρ P hP inj conn
  by_cases abelian : ∀ a b : P, Commute a b
  · let : CompactSpace P := isCompact_iff_compactSpace.mp hP.isCompact
    let : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.mp conn.2
    let : Nontrivial P := by
      obtain ⟨p,hp,ne⟩ := nt
      exact ⟨⟨⟨p,hp⟩,1,fun h => ne (congrArg Subtype.val h)⟩⟩
    let s := (unitaryAsUnits ρ).comp P.subtype
    have cs : Continuous (unitRepresentation s) := hρ.comp continuous_subtype_val
    have js : Function.Injective (unitRepresentation s) := inj.comp Subtype.val_injective
    obtain ⟨X,nX,per⟩ := compact_abelian_exponential_period s cs js abelian
    have algebraX : X.val ∈ normalUnitaryLieAlgebra ρ hρ P hP := by
      intro t
      obtain ⟨_,⟨q,rfl⟩,val⟩ := X.property t
      exact ⟨_,⟨q.val,q.property,rfl⟩,val⟩
    have skX := unitaryLieAlgebra_skew ρ hρ (normalUnitaryLieAlgebra_le ρ hρ P hP algebraX)
    let D := Subgroup.connectedComponentOfOne R
    let r := ρ.comp D.subtype
    have cR := abelian_unitarySubgroup_central ρ hρ P hP inj conn abelian
    have central (z : D) : Commute X.val (r z).val := by
      have closed : IsClosed {Y : ComplexMat n | Commute Y (r z).val} :=
        isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
      apply closed.mem_of_tendsto (exp_smul_slope_tendsto X.val)
      exact Eventually.of_forall fun t => by
        let p := exponentialLift s cs X t
        have hZ : Commute p.val z.val := ((Subgroup.mem_centralizer_iff.mp
          (cR p.property)) z.val z.property).symm
        have hM : Commute (unitaryValue ρ p.val) (r z).val :=
          (hZ.map ρ).map (Submonoid.subtype _)
        rw [show unitaryValue ρ p.val = NormedSpace.exp (t • X.val) from
          exponentialLift_value s cs X t] at hM
        exact (hM.sub_left (Commute.one_left _)).smul_left _
    obtain ⟨ψ,t,cψ,orth,detect⟩ := exists_period_character r (hρ.comp continuous_subtype_val)
      skX nX per central
    let S := ψ.ker.map D.subtype
    have closed : IsClosed (S : Set R) := by
      have k : IsClosed (ψ.ker : Set D) := by
        convert isClosed_eq cψ (continuous_const : Continuous (fun _ : D => (1 : ℂ))) using 1
        ext z
        change ψ z = 1 ↔ (ψ z : ℂ) = 1
        refine ⟨fun eq => congrArg Units.val eq,fun eq => Units.ext ?_⟩
        exact eq
      exact isClosed_connectedComponent.isClosedEmbedding_subtypeVal.isClosedMap _ k
    have bS : B ≤ S := by
      refine Subgroup.topologicalClosure_minimal _ ?_ closed
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨Y,rfl⟩
      let y := unitaryComplementExp ρ hρ P hP Y
      have yB : y ∈ B := Subgroup.le_topologicalClosure _
        (Subgroup.subset_closure ⟨Y,rfl⟩)
      let yD : D := ⟨y,unitarySupplement_le_identityComponent ρ hρ P hP inj yB⟩
      have orthY : unitaryTraceForm X.val Y.val = 0 := Y.property.2 _ algebraX
      exact ⟨yD,orth yD Y.val (unitaryComplementExp_value ρ hρ P hP Y)
        (unitaryLieAlgebra_skew ρ hρ Y.property.1)
        (normalUnitaryComplement_commutes ρ hρ P hP algebraX Y.property) orthY,rfl⟩
    let p := exponentialLift s cs X t
    have hpD : p.val ∈ D := conn.2.subset_connectedComponent P.one_mem p.property
    let pD : D := ⟨p.val,hpD⟩
    have valP : (r pD).val = NormedSpace.exp (t • X.val) := exponentialLift_value s cs X t
    refine ⟨p.val,p.property,?_⟩
    intro pb
    obtain ⟨pD',mem,e⟩ := bS pb
    have e' : pD' = pD := Subtype.ext e
    exact detect pD valP (e' ▸ mem)
  · push Not at abelian
    obtain ⟨a,b,h⟩ := abelian
    refine ⟨a.val,a.property,?_⟩
    intro hB
    apply h
    apply Subtype.ext
    exact ((Subgroup.mem_centralizer_iff.mp (cent hB)) b.val b.property).symm

end CompactLascar
