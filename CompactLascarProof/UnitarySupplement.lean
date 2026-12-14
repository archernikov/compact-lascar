module

public import CompactLascarProof.UnitaryLieComplement
public import Mathlib.GroupTheory.Subgroup.Centralizer

@[expose] public section


/-! Exponentiating the invariant Lie algebra complement gives a
closed normal supplement of the connected normal subgroup. -/
noncomputable section
open scoped Classical Matrix Matrix.Norms.Operator Topology
open Set Filter Matrix
namespace CompactLascar

variable {n R : Type*} [Fintype n] [DecidableEq n]
variable [Group R] [TopologicalSpace R] [CompactSpace R] [IsTopologicalGroup R]

local instance : NormedAlgebra ℝ (ComplexMat n) :=
  NormedAlgebra.restrictScalars ℝ ℂ (ComplexMat n)
local instance : NormedAlgebra ℚ (ComplexMat n) :=
  NormedAlgebra.restrictScalars ℚ ℂ (ComplexMat n)
local instance : FiniteDimensional ℝ (ComplexMat n) :=
  inferInstanceAs (FiniteDimensional ℝ (n → n → ℂ))

variable (ρ : R →* unitary (ComplexMat n))
variable (hρ : Continuous (unitRepresentation (unitaryAsUnits ρ)))
variable (P : Subgroup R) [P.Normal] (hP : IsClosed (P : Set R))

def unitaryComplementExp (Y : normalUnitaryComplement ρ hρ P hP) : R :=
  exponentialLift (unitaryAsUnits ρ) hρ ⟨Y.val,Y.property.1⟩ 1

omit [IsTopologicalGroup R] [P.Normal] in
@[simp]
theorem unitaryComplementExp_value (Y : normalUnitaryComplement ρ hρ P hP) :
    unitaryValue ρ (unitaryComplementExp ρ hρ P hP Y) = NormedSpace.exp Y.val := by
  unfold unitaryComplementExp
  change unitRepresentation (unitaryAsUnits ρ)
    (exponentialLift (unitaryAsUnits ρ) hρ ⟨Y.val,Y.property.1⟩ 1) = _
  exact (exponentialLift_value (unitaryAsUnits ρ) hρ ⟨Y.val,Y.property.1⟩ 1).trans
    (by rw [one_smul]; rfl)

def unitarySupplement : Subgroup R :=
  (Subgroup.closure (Set.range (unitaryComplementExp ρ hρ P hP))).topologicalClosure

omit [P.Normal] in
theorem unitarySupplement_closed : IsClosed (unitarySupplement ρ hρ P hP : Set R) :=
  Subgroup.isClosed_topologicalClosure _

variable (inj : Function.Injective (unitaryValue ρ))

include inj in
theorem unitarySupplement_normal : (unitarySupplement ρ hρ P hP).Normal := by
  let A := Subgroup.closure (Set.range (unitaryComplementExp ρ hρ P hP))
  have h : A.Normal := by
    constructor
    intro x hx r
    have sub : A ≤ A.comap (MulAut.conj r).toMonoidHom := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨Y,rfl⟩
      let Z : normalUnitaryComplement ρ hρ P hP :=
        ⟨unitaryConjugate ρ r Y.val,normalUnitaryComplement_conj ρ hρ P hP r Y.property⟩
      have eq : r * unitaryComplementExp ρ hρ P hP Y * r⁻¹ =
          unitaryComplementExp ρ hρ P hP Z := by
        apply inj
        have sub := unitaryComplementExp_value ρ hρ P hP Y
        have eZ := unitaryComplementExp_value ρ hρ P hP Z
        change (ρ (r * unitaryComplementExp ρ hρ P hP Y * r⁻¹)).val = _
        rw [map_mul,map_mul,map_inv,eZ]
        change unitaryValue ρ r * unitaryValue ρ (unitaryComplementExp ρ hρ P hP Y) *
          (unitaryValue ρ r)ᴴ = NormedSpace.exp (unitaryConjugate ρ r Y.val)
        rw [sub]
        exact (NormedSpace.exp_units_conj (unitaryAsUnits ρ r) Y.val).symm
      exact show r * unitaryComplementExp ρ hρ P hP Y * r⁻¹ ∈ A from
        eq ▸ Subgroup.subset_closure ⟨Z,rfl⟩
    exact sub hx
  let := h
  exact Subgroup.is_normal_topologicalClosure A

omit [P.Normal] in
include inj in
theorem unitarySupplement_le_identityComponent :
    unitarySupplement ρ hρ P hP ≤ Subgroup.connectedComponentOfOne R := by
  refine Subgroup.topologicalClosure_minimal _ ?_ isClosed_connectedComponent
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨Y,rfl⟩
  exact exponentialLift_mem_identityComponent (unitaryAsUnits ρ) hρ inj ⟨Y.val,Y.property.1⟩ 1

variable [T2Space R]

include inj in
theorem unitarySupplement_centralizes (conn : IsConnected (P : Set R)) :
    unitarySupplement ρ hρ P hP ≤ Subgroup.centralizer (P : Set R) := by
  let : CompactSpace P := isCompact_iff_compactSpace.mp hP.isCompact
  have gp (Y : normalUnitaryComplement ρ hρ P hP) :
      unitaryComplementExp ρ hρ P hP Y ∈ Subgroup.centralizer (P : Set R) := by
    let y := unitaryComplementExp ρ hρ P hP Y
    let C := (Subgroup.centralizer ({y} : Set R)).comap P.subtype
    let K := P.map (unitaryAsUnits ρ)
    have hq : Tendsto (fun x : P => unitaryValue ρ x.val) (𝓝 1)
        (𝓝[unitSubgroupCarrier K] (1 : ComplexMat n)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have h := (hρ.comp continuous_subtype_val).continuousAt (x := (1 : P))
        have e : unitaryValue ρ (1 : P).val = 1 := congrArg Subtype.val (map_one ρ)
        change Tendsto (fun x : P => unitaryValue ρ x.val) (𝓝 1) (𝓝 (unitaryValue ρ (1 : P).val)) at h
        rwa [← e]
      · exact Eventually.of_forall (fun p => ⟨unitaryAsUnits ρ p.val,⟨p.val,p.property,rfl⟩,rfl⟩)
    have near := hq.eventually
      (exp_mem_nhdsWithin_compactUnitSubgroup K (normalUnitaryImage_compact ρ hρ P hP))
    have cnear : (C : Set P) ∈ 𝓝 (1 : P) := near.mono (fun x hx => by
      obtain ⟨X,eq⟩ := hx
      have comm := normalUnitaryComplement_commutes ρ hρ P hP X.property Y.property
      change x.val ∈ Subgroup.centralizer ({y} : Set R)
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      apply inj
      simp only [unitaryValue, map_mul, Submonoid.coe_mul]
      change unitaryValue ρ x.val * unitaryValue ρ y = unitaryValue ρ y * unitaryValue ρ x.val
      rw [← eq,unitaryComplementExp_value]
      exact comm.exp.eq)
    let O : OpenSubgroup P := ⟨C,C.isOpen_of_mem_nhds cnear⟩
    let : ConnectedSpace P := isConnected_iff_connectedSpace.mp conn
    have all : ∀ x : P, x ∈ C := fun x =>
      isPreconnected_univ.subset_isClopen ⟨O.isClosed,O.isOpen⟩
        ⟨1,mem_univ _,C.one_mem⟩ (mem_univ x)
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    exact Subgroup.mem_centralizer_singleton_iff.mp (all ⟨x,hx⟩)
  refine Subgroup.topologicalClosure_minimal _ ?_ (Set.isClosed_centralizer _)
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨Y,rfl⟩
  exact gp Y

omit [T2Space R] in
include inj in
theorem unitarySupplement_sup_identityComponent (conn : IsConnected (P : Set R)) :
    P ⊔ unitarySupplement ρ hρ P hP = Subgroup.connectedComponentOfOne R := by
  let B := unitarySupplement ρ hρ P hP
  let J := P ⊔ B
  have near := exp_mem_nhdsWithin_compactUnitSubgroup (unitaryAsUnits ρ).range
    (unitSubgroupCarrier_compact (unitaryAsUnits ρ) hρ)
  have hh : Tendsto (unitaryValue ρ) (𝓝 (1 : R))
      (𝓝[unitSubgroupCarrier (unitaryAsUnits ρ).range] (1 : ComplexMat n)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := hρ.continuousAt (x := (1 : R))
      have e : unitaryValue ρ 1 = 1 := congrArg Subtype.val (map_one ρ)
      rw [← e]
      exact h
    · exact Eventually.of_forall (fun x => ⟨unitaryAsUnits ρ x,⟨x,rfl⟩,rfl⟩)
  have jnear : (J : Set R) ∈ 𝓝 (1 : R) := (hh.eventually near).mono (fun x hx => by
    obtain ⟨Z,hZ⟩ := hx
    obtain ⟨X,Y,z⟩ := normalUnitaryComplement_decomposition ρ hρ P hP Z
    have comm := normalUnitaryComplement_commutes ρ hρ P hP X.property Y.property
    obtain ⟨_,⟨p,hp,rfl⟩,eq⟩ := X.property (1 : ℝ)
    rw [one_smul] at eq
    have hx' : x = p * unitaryComplementExp ρ hρ P hP Y := by
      apply inj
      change _ = (ρ (p * unitaryComplementExp ρ hρ P hP Y)).val
      rw [map_mul]
      change unitaryValue ρ x = unitaryValue ρ p * unitaryValue ρ (unitaryComplementExp ρ hρ P hP Y)
      change NormedSpace.exp Z.val = unitaryValue ρ x at hZ
      change unitaryValue ρ p = NormedSpace.exp X.val at eq
      have exp_eq : NormedSpace.exp Z.val = NormedSpace.exp X.val * NormedSpace.exp Y.val :=
        (congrArg NormedSpace.exp z).trans (NormedSpace.exp_add_of_commute comm)
      exact hZ.symm.trans (exp_eq.trans (congrArg₂ (· * ·) eq.symm
        (unitaryComplementExp_value ρ hρ P hP Y).symm))
    rw [hx']
    have left : P ≤ J := le_sup_left
    have right : B ≤ J := le_sup_right
    have hy : unitaryComplementExp ρ hρ P hP Y ∈ B :=
      Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
        (Set.mem_range_self Y))
    exact J.mul_mem (left hp) (right hy))
  let O : OpenSubgroup R := ⟨J,J.isOpen_of_mem_nhds jnear⟩
  apply le_antisymm
  · apply sup_le _ (unitarySupplement_le_identityComponent ρ hρ P hP inj)
    exact conn.2.subset_connectedComponent P.one_mem
  · exact isPreconnected_connectedComponent.subset_isClopen ⟨O.isClosed,O.isOpen⟩
      ⟨1,mem_connectedComponent,J.one_mem⟩

end CompactLascar
