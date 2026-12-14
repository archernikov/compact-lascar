module

public import CompactLascarProof.SkewExponentialDeterminant
public import Mathlib.Data.Matrix.Block

@[expose] public section


/-! Matrices supported on the blocks of a partition and their
restrictions to individual blocks. -/
noncomputable section
open scoped Classical Matrix Matrix.Norms.Operator
open Set Matrix
namespace CompactLascar

variable {n J : Type*} [Fintype n] [DecidableEq n]
variable (label : n → J)

def labelBlockSubalgebra : Subalgebra ℂ (Matrix n n ℂ) where
  carrier := {X | ∀ i j, label i ≠ label j → X i j = 0}
  mul_mem' := by
    intro X Y hX hY i j hij
    rw [mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : label i = label k
    · rw [hY k j (fun e => hij (h.trans e)),mul_zero]
    · rw [hX i k h,zero_mul]
  add_mem' := by
    intro X Y hX hY i j hij
    change X i j + Y i j = 0
    rw [hX i j hij,hY i j hij,add_zero]
  algebraMap_mem' := by
    intro c i j hij
    have ne : i ≠ j := fun h => hij (congrArg label h)
    simp [Matrix.algebraMap_eq_diagonal,ne]

theorem labelBlockSubalgebra_isClosed : IsClosed (labelBlockSubalgebra label : Set (Matrix n n ℂ)) := by
  have eq : (labelBlockSubalgebra label : Set (Matrix n n ℂ)) =
      ⋂ i, ⋂ j, ⋂ _ : label i ≠ label j, {X | X i j = 0} := by
    ext X
    simp only [labelBlockSubalgebra,Set.mem_ofPred_eq,Set.mem_iInter]
    rfl
  rw [eq]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const

abbrev LabelBlock (j : J) := {i : n // label i = j}

instance (priority := 1500) labelBlockFintype (j : J) : Fintype (LabelBlock label j) :=
  @Subtype.fintype n (fun i => label i = j) (Classical.decPred _) ‹Fintype n›


def restrictLabelBlock (j : J) :
    labelBlockSubalgebra label →ₐ[ℂ] Matrix (LabelBlock label j) (LabelBlock label j) ℂ where
  toFun X := X.val.toBlock (fun i => label i = j) (fun i => label i = j)
  map_one' := Matrix.toBlock_one_self _
  map_mul' X Y := by
    change (X.val*Y.val).toBlock _ _ = _
    rw [Matrix.toBlock_mul_eq_add _ (fun i => label i = j)]
    have z : X.val.toBlock (fun i => label i = j) (fun i => ¬label i = j) = 0 := by
      ext a b
      exact X.property a.val b.val (fun h => b.property (h.symm.trans a.property))
    rw [z,Matrix.zero_mul,add_zero]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    ext a b
    change (algebraMap ℂ (Matrix n n ℂ) c) a.val b.val =
      (algebraMap ℂ (Matrix (LabelBlock label j) (LabelBlock label j) ℂ) c) a b
    by_cases e : a = b
    · subst b; simp [Matrix.algebraMap_eq_diagonal,Pi.algebraMap_apply]
    · have e' : a.val ≠ b.val := fun h => e (Subtype.ext h)
      simp [Matrix.algebraMap_eq_diagonal,e,e']

theorem restrictLabelBlock_continuous (j : J) : Continuous (restrictLabelBlock label j) := by
  apply continuous_matrix
  intro i k
  exact (continuous_apply k.val).comp ((continuous_apply i.val).comp continuous_subtype_val)

theorem labelBlock_of_commute_diagonal {D : n → ℂ} {X : Matrix n n ℂ}
    (h : Commute (diagonal D) X)
    (split : ∀ i j, label i ≠ label j → D i ≠ D j) :
    X ∈ labelBlockSubalgebra label := by
  intro i j hij
  have eq := congrArg (fun A : Matrix n n ℂ => A i j) h.eq
  rw [diagonal_mul,mul_diagonal,mul_comm (X i j)] at eq
  by_contra nz
  exact split i j hij (mul_right_cancel₀ nz eq)

theorem restrictLabelBlock_skew (j : J) {X : labelBlockSubalgebra label} (hx : X.valᴴ = -X.val) :
    (restrictLabelBlock label j X)ᴴ = -(restrictLabelBlock label j X) := by
  ext i k
  exact congrArg (fun A : Matrix n n ℂ => A i.val k.val) hx

end CompactLascar
