module

public import CompactLascarProof.CompactLinearIdentityComponent
public import CompactLascarProof.UnitaryTraceForm
public import CompactLascarProof.InfinitesimalCommutation
public import CompactLascarProof.UnitaryTangent
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section


/-! A closed normal subgroup of a compact unitary group has a
conjugation-invariant complementary Lie algebra in the ambient
group. The two subspaces commute. -/
noncomputable section
open scoped Classical Matrix Matrix.Norms.Operator
open Set Matrix
namespace CompactLascar

variable {n R : Type*} [Fintype n] [DecidableEq n]
variable [Group R] [TopologicalSpace R] [CompactSpace R]

abbrev ComplexMat (n : Type*) := Matrix n n ℂ

local instance : NormedAlgebra ℝ (ComplexMat n) :=
  NormedAlgebra.restrictScalars ℝ ℂ (ComplexMat n)

local instance : NormedAlgebra ℚ (ComplexMat n) :=
  NormedAlgebra.restrictScalars ℚ ℂ (ComplexMat n)

local instance : FiniteDimensional ℝ (ComplexMat n) :=
  inferInstanceAs (FiniteDimensional ℝ (n → n → ℂ))

variable (ρ : R →* unitary (ComplexMat n))

abbrev unitaryValue (r : R) : ComplexMat n := (ρ r).val

abbrev unitaryAsUnits : R →* (ComplexMat n)ˣ := Unitary.toUnits.comp ρ

variable (hρ : Continuous (unitaryValue ρ))

abbrev unitaryLieAlgebra := representationLieAlgebra (unitaryAsUnits ρ) hρ

include hρ in
theorem normalUnitaryImage_compact (P : Subgroup R) (hP : IsClosed (P : Set R)) :
    IsCompact (unitSubgroupCarrier (P.map (unitaryAsUnits ρ))) := by
  have eq : unitSubgroupCarrier (P.map (unitaryAsUnits ρ)) = unitaryValue ρ '' (P : Set R) := by
    rw [unitSubgroupCarrier,Subgroup.coe_map,Set.image_image]
    rfl
  rw [eq]
  exact hP.isCompact.image hρ

def normalUnitaryLieAlgebra (P : Subgroup R) (hP : IsClosed (P : Set R)) : Submodule ℝ (ComplexMat n) :=
  compactUnitLieAlgebra (P.map (unitaryAsUnits ρ)) (normalUnitaryImage_compact ρ hρ P hP)

theorem normalUnitaryLieAlgebra_le (P : Subgroup R) (hP : IsClosed (P : Set R)) :
    normalUnitaryLieAlgebra ρ hρ P hP ≤ unitaryLieAlgebra ρ hρ := by
  intro X hX t
  obtain ⟨_,⟨r,_,rfl⟩,eq⟩ := hX t
  exact ⟨_,⟨r,rfl⟩,eq⟩

def normalUnitaryComplement (P : Subgroup R) (hP : IsClosed (P : Set R)) :
    Submodule ℝ (ComplexMat n) :=
  unitaryLieAlgebra ρ hρ ⊓ unitaryTraceForm.orthogonal (normalUnitaryLieAlgebra ρ hρ P hP)

theorem normalUnitaryComplement_disjoint (P : Subgroup R) (hP : IsClosed (P : Set R)) :
    Disjoint (normalUnitaryLieAlgebra ρ hρ P hP) (normalUnitaryComplement ρ hρ P hP) :=
  (unitaryTraceForm_isCompl _).disjoint.mono_right inf_le_right

theorem normalUnitaryComplement_decomposition (P : Subgroup R) (hP : IsClosed (P : Set R))
    (Z : unitaryLieAlgebra ρ hρ) :
    ∃ X : normalUnitaryLieAlgebra ρ hρ P hP,
      ∃ Y : normalUnitaryComplement ρ hρ P hP, Z.val = X.val + Y.val := by
  let A := normalUnitaryLieAlgebra ρ hρ P hP
  let Q := unitaryTraceForm.orthogonal A
  have ht := (unitaryTraceForm_isCompl A).sup_eq_top
  have mem : Z.val ∈ A ⊔ Q := by rw [ht]; trivial
  obtain ⟨X,hX,Y,hY,eq⟩ := Submodule.mem_sup.mp mem
  have hYr : Y ∈ unitaryLieAlgebra ρ hρ := by
    have e : Y = Z.val-X := by rw [← eq,add_sub_cancel_left]
    rw [e]
    exact (unitaryLieAlgebra ρ hρ).sub_mem Z.property (normalUnitaryLieAlgebra_le ρ hρ P hP hX)
  exact ⟨⟨X,hX⟩,⟨Y,hYr,hY⟩,eq.symm⟩

def unitaryConjugate (r : R) (X : ComplexMat n) : ComplexMat n :=
  unitaryValue ρ r * X * (unitaryValue ρ r)ᴴ

omit [TopologicalSpace R] [CompactSpace R] in
theorem unitaryConjugate_inverse (r : R) (X : ComplexMat n) :
    unitaryConjugate ρ r (unitaryConjugate ρ r⁻¹ X) = X := by
  have eq : unitaryValue ρ r⁻¹ = (unitaryValue ρ r)ᴴ := by
    change (ρ r⁻¹).val = _
    rw [map_inv,← Unitary.star_eq_inv]
    rfl
  have a : unitaryValue ρ r * (unitaryValue ρ r)ᴴ = 1 :=
    Unitary.coe_mul_star_self (ρ r)
  unfold unitaryConjugate
  rw [eq,conjTranspose_conjTranspose,← mul_assoc,← mul_assoc,a,one_mul,
    mul_assoc,a,mul_one]

theorem normalUnitaryLieAlgebra_conj (P : Subgroup R) [P.Normal] (hP : IsClosed (P : Set R))
    (r : R) {X : ComplexMat n} (hx : X ∈ normalUnitaryLieAlgebra ρ hρ P hP) :
    unitaryConjugate ρ r X ∈ normalUnitaryLieAlgebra ρ hρ P hP := by
  apply exponentialDirection_conj (P.map (unitaryAsUnits ρ))
    (u := unitaryAsUnits ρ r) _ hx
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨r*x*r⁻¹,Subgroup.Normal.conj_mem ‹P.Normal› x hx r,by simp only [map_mul,map_inv]⟩

theorem unitaryLieAlgebra_conj (r : R) {X : ComplexMat n} (hx : X ∈ unitaryLieAlgebra ρ hρ) :
    unitaryConjugate ρ r X ∈ unitaryLieAlgebra ρ hρ := by
  apply exponentialDirection_conj (unitaryAsUnits ρ).range
    (u := unitaryAsUnits ρ r) _ hx
  rintro _ ⟨x,rfl⟩
  exact ⟨r*x*r⁻¹,by simp only [map_mul,map_inv]⟩

theorem normalUnitaryComplement_conj (P : Subgroup R) [P.Normal] (hP : IsClosed (P : Set R))
    (r : R) {X : ComplexMat n} (hx : X ∈ normalUnitaryComplement ρ hρ P hP) :
    unitaryConjugate ρ r X ∈ normalUnitaryComplement ρ hρ P hP := by
  refine ⟨unitaryLieAlgebra_conj ρ hρ r hx.1,?_⟩
  intro Y hy
  have pre := normalUnitaryLieAlgebra_conj ρ hρ P hP r⁻¹ hy
  have value := hx.2 _ pre
  have eq := unitaryTraceForm_conj (ρ r).property (unitaryConjugate ρ r⁻¹ Y) X
  change unitaryTraceForm (unitaryConjugate ρ r (unitaryConjugate ρ r⁻¹ Y))
      (unitaryConjugate ρ r X) = _ at eq
  rw [unitaryConjugate_inverse] at eq
  exact eq.trans value

theorem expConjugate_eq_unitaryConjugate (Z : unitaryLieAlgebra ρ hρ) (t : ℝ) (Y : ComplexMat n) :
    expConjugate Z.val Y t = unitaryConjugate ρ (exponentialLift (unitaryAsUnits ρ) hρ Z t) Y := by
  let z := exponentialLift (unitaryAsUnits ρ) hρ Z t
  have eq : unitaryValue ρ z = NormedSpace.exp (t • Z.val) :=
    exponentialLift_value (unitaryAsUnits ρ) hρ Z t
  have inv : (unitaryValue ρ z)ᴴ = NormedSpace.exp (t • -Z.val) := by
    calc
      _ = (unitaryValue ρ z)ᴴ * (unitaryValue ρ z * NormedSpace.exp (t • -Z.val)) := by
        have c : Commute (t • Z.val) (t • -Z.val) :=
          ((Commute.refl Z.val).neg_right.smul_left t).smul_right t
        have e : NormedSpace.exp (t • Z.val) * NormedSpace.exp (t • -Z.val) = 1 := by
          calc
            _ = NormedSpace.exp (t • Z.val + t • -Z.val) :=
              (NormedSpace.exp_add_of_commute c).symm
            _ = 1 := by rw [smul_neg,add_neg_cancel,NormedSpace.exp_zero]
        rw [eq,e,mul_one]
      _ = _ := by rw [← mul_assoc,show (unitaryValue ρ z)ᴴ * unitaryValue ρ z = 1 from
        Unitary.coe_star_mul_self (ρ z),one_mul]
  change NormedSpace.exp (t • Z.val) * Y * NormedSpace.exp (t • -Z.val) =
    unitaryValue ρ z * Y * (unitaryValue ρ z)ᴴ
  rw [inv,eq]

theorem normalUnitaryComplement_commutes (P : Subgroup R) [P.Normal] (hP : IsClosed (P : Set R))
    {X Y : ComplexMat n} (hx : X ∈ normalUnitaryLieAlgebra ρ hρ P hP)
    (hy : Y ∈ normalUnitaryComplement ρ hρ P hP) : Commute X Y := by
  let V := normalUnitaryLieAlgebra ρ hρ P hP
  let W := normalUnitaryComplement ρ hρ P hP
  apply commute_of_exp_conjugates V W V.closed_of_finiteDimensional W.closed_of_finiteDimensional
    (normalUnitaryComplement_disjoint ρ hρ P hP) hx hy
  · intro t
    let x : unitaryLieAlgebra ρ hρ := ⟨X,normalUnitaryLieAlgebra_le ρ hρ P hP hx⟩
    rw [show expConjugate X Y t = unitaryConjugate ρ
      (exponentialLift (unitaryAsUnits ρ) hρ x t) Y from expConjugate_eq_unitaryConjugate ρ hρ x t Y]
    exact normalUnitaryComplement_conj ρ hρ P hP _ hy
  · intro t
    let y : unitaryLieAlgebra ρ hρ := ⟨Y,hy.1⟩
    rw [show expConjugate Y X t = unitaryConjugate ρ
      (exponentialLift (unitaryAsUnits ρ) hρ y t) X from expConjugate_eq_unitaryConjugate ρ hρ y t X]
    exact normalUnitaryLieAlgebra_conj ρ hρ P hP _ hx

end CompactLascar
