module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Algebra.Star.Unitary

@[expose] public section


/-! The real trace form on complex matrices is positive definite and
is invariant under simultaneous unitary conjugation. -/
noncomputable section
open scoped Classical Matrix
open Matrix
namespace CompactLascar

variable {n : Type*} [Fintype n] [DecidableEq n]

def unitaryTraceForm : LinearMap.BilinForm ℝ (Matrix n n ℂ) :=
  LinearMap.mk₂ ℝ (fun X Y => (Matrix.trace (Xᴴ * Y)).re)
    (by intro X Z Y; rw [conjTranspose_add,add_mul,trace_add,Complex.add_re])
    (by intro c X Y; rw [conjTranspose_smul,star_trivial,smul_mul_assoc,trace_smul]; simp)
    (by intro X Y Z; rw [mul_add,trace_add,Complex.add_re])
    (by intro c X Y; rw [mul_smul_comm,trace_smul]; simp)

@[simp]
theorem unitaryTraceForm_apply (X Y : Matrix n n ℂ) :
    unitaryTraceForm X Y = (Matrix.trace (Xᴴ * Y)).re := rfl

theorem unitaryTraceForm_diag (X : Matrix n n ℂ) :
    unitaryTraceForm X X = ∑ i, ∑ j, Complex.normSq (X j i) := by
  simp only [unitaryTraceForm_apply,trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm,show star (X j i) = (starRingEnd ℂ) (X j i) from rfl,Complex.mul_conj]
  rfl

theorem unitaryTraceForm_diag_eq_zero (X : Matrix n n ℂ)
    (h : unitaryTraceForm X X = 0) : X = 0 := by
  rw [unitaryTraceForm_diag] at h
  ext i j
  have hj : ∑ k, Complex.normSq (X k j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
      fun j _ => Complex.normSq_nonneg _)).mp h j (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp hj i (Finset.mem_univ _))

theorem unitaryTraceForm_symm (X Y : Matrix n n ℂ) :
    unitaryTraceForm X Y = unitaryTraceForm Y X := by
  have h := Matrix.trace_conjTranspose (Xᴴ * Y)
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at h
  exact (congrArg Complex.re h).symm

theorem unitaryTraceForm_conj {U : Matrix n n ℂ} (hu : U ∈ unitary (Matrix n n ℂ))
    (X Y : Matrix n n ℂ) :
    unitaryTraceForm (U * X * Uᴴ) (U * Y * Uᴴ) = unitaryTraceForm X Y := by
  have hU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hu
  rw [unitaryTraceForm_apply,unitaryTraceForm_apply,conjTranspose_mul,
    conjTranspose_conjTranspose,conjTranspose_mul]
  congr 1
  have h : U * (Xᴴ * Uᴴ) * (U * Y * Uᴴ) = U * (Xᴴ * Y) * Uᴴ := by
    calc
      _ = U * (Xᴴ * ((Uᴴ * U) * (Y * Uᴴ))) := by simp only [mul_assoc]
      _ = _ := by rw [hU,one_mul]; simp only [mul_assoc]
  rw [h,Matrix.trace_mul_comm,← mul_assoc,hU,one_mul]

theorem unitaryTraceForm_isCompl (P : Submodule ℝ (Matrix n n ℂ)) :
    IsCompl P (unitaryTraceForm.orthogonal P) := by
  have refl : (unitaryTraceForm : LinearMap.BilinForm ℝ (Matrix n n ℂ)).IsRefl :=
    fun x y h => (unitaryTraceForm_symm y x).trans h
  let : FiniteDimensional ℝ (Matrix n n ℂ) := inferInstanceAs (FiniteDimensional ℝ (n → n → ℂ))
  apply (unitaryTraceForm.isCompl_orthogonal_iff_disjoint refl).mpr
  rw [Submodule.disjoint_def]
  intro X hX ho
  exact unitaryTraceForm_diag_eq_zero X (ho X hX)

end CompactLascar
