module

public import CompactLascarProof.MatrixLabelBlocks
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section


/-! A weighted product of block determinants is a character. On
exponentials of skew-Hermitian matrices its value is the exponential
of the corresponding weighted block trace. -/
noncomputable section
open scoped Classical Matrix Matrix.Norms.Operator
open Set Matrix
namespace CompactLascar

variable {n : Type*} [Fintype n] [DecidableEq n]
variable (label : n → ℤ)

abbrev labelWeights : Finset ℤ := Finset.univ.image label

def blockDetUnit (j : ℤ) : (labelBlockSubalgebra label)ˣ →* ℂˣ :=
  Units.map (Matrix.detMonoidHom.comp (restrictLabelBlock label j).toMonoidHom)

def weightedBlockCharacter : (labelBlockSubalgebra label)ˣ →* ℂˣ :=
  ∏ j ∈ labelWeights label, blockDetUnit label j ^ j

theorem weightedBlockCharacter_apply (U : (labelBlockSubalgebra label)ˣ) :
    (weightedBlockCharacter label U : ℂ) =
      ∏ j ∈ labelWeights label, ((restrictLabelBlock label j U.val).det) ^ j := by
  change Units.coeHom ℂ (weightedBlockCharacter label U) = _
  rw [weightedBlockCharacter,MonoidHom.finsetProd_apply,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [MonoidHom.zpow_apply,map_zpow (Units.coeHom ℂ)]
  rfl

theorem continuous_weightedBlockCharacter {R : Type*} [TopologicalSpace R]
    (a : R → (labelBlockSubalgebra label)ˣ) (cont : Continuous (fun x => (a x).val)) :
    Continuous (fun x => (weightedBlockCharacter label (a x) : ℂ)) := by
  simp_rw [weightedBlockCharacter_apply]
  apply continuous_finsetProd
  intro j _
  apply Continuous.zpow₀ (Continuous.matrix_det ((restrictLabelBlock_continuous label j).comp cont))
  intro x
  exact .inl (blockDetUnit label j (a x)).ne_zero

def unrestrictedBlock (j : ℤ) :
    Matrix n n ℂ →L[ℂ] Matrix (LabelBlock label j) (LabelBlock label j) ℂ :=
  { toFun := fun X => X.toBlock (fun i => label i = j) (fun i => label i = j)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := by
      apply continuous_matrix
      intro i k
      exact (continuous_apply k.val).comp (continuous_apply i.val) }

theorem restrictLabelBlock_map_exp (j : ℤ) (X : labelBlockSubalgebra label)
    (U : (labelBlockSubalgebra label)ˣ)
    (hU : U.val.val = NormedSpace.exp X.val) :
    restrictLabelBlock label j U.val = NormedSpace.exp (restrictLabelBlock label j X) := by
  change unrestrictedBlock label j U.val.val = NormedSpace.exp (unrestrictedBlock label j X.val)
  rw [hU,NormedSpace.exp_eq_tsum ℂ,NormedSpace.exp_eq_tsum ℂ,
    (unrestrictedBlock label j).map_tsum (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X.val).of_norm]
  apply tsum_congr
  intro k
  rw [map_smul]
  have hp : unrestrictedBlock label j (X.val ^ k) = (unrestrictedBlock label j X.val)^k :=
    map_pow (restrictLabelBlock label j) X k
  rw [hp]

theorem weightedBlockCharacter_exp (X : labelBlockSubalgebra label) (hX : X.valᴴ = -X.val)
    (U : (labelBlockSubalgebra label)ˣ) (hU : U.val.val = NormedSpace.exp X.val) :
    (weightedBlockCharacter label U : ℂ) =
      Complex.exp (∑ j ∈ labelWeights label, (j : ℂ) * (restrictLabelBlock label j X).trace) := by
  rw [weightedBlockCharacter_apply,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [restrictLabelBlock_map_exp label j X U hU,
    det_exp_skewHermitian (restrictLabelBlock_skew label j hX)]
  exact (Complex.exp_int_mul _ _).symm

theorem weightedBlockTrace_eq_diagonal (X : labelBlockSubalgebra label) :
    (∑ j ∈ labelWeights label, (j : ℂ) * (restrictLabelBlock label j X).trace) =
      Matrix.trace (Matrix.diagonal (fun i => (label i : ℂ)) * X.val) := by
  simp only [Matrix.trace,Matrix.diag,Matrix.diagonal_mul,Finset.mul_sum]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (fun i (_ : i ∈ Finset.univ) =>
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩ : label i ∈ labelWeights label))]
  apply Finset.sum_congr rfl
  intro j _
  let F (i : n) := (label i : ℂ) * X.val i i
  have e :
      (∑ i ∈ Finset.univ.filter (fun i => label i = j), F i) =
        ∑ i : LabelBlock label j, F i.val :=
    Finset.sum_subtype (p := fun i => label i = j) (Finset.univ.filter (fun i => label i = j))
      (fun i => by simp) F
  rw [show (∑ i with label i = j, (label i : ℂ) * X.val i i) =
      ∑ i ∈ Finset.univ.filter (fun i => label i = j), F i from rfl,e]
  apply Finset.sum_congr rfl
  intro i _
  change (label i.val : ℂ) * X.val i.val i.val = (j : ℂ) * X.val i.val i.val
  rw [i.property]

end CompactLascar
