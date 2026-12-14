module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Ring.Lemmas

@[expose] public section


/-! A telescoping power bound for contractions, used to identify
tangent directions of closed orthogonal subgroups. -/
noncomputable section
namespace CompactLascar

variable {A : Type*} [NormedRing A]

theorem pow_sub_pow_noncomm (x y : A) (n : ℕ) :
    x^n - y^n = ∑ i ∈ Finset.range n, x^i * (x-y) * y^(n-1-i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have sum_eq : (∑ i ∈ Finset.range n, x^i * (x-y) * y^(n+1-1-i)) =
          (∑ i ∈ Finset.range n, x^i * (x-y) * y^(n-1-i))*y := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [show n+1-1-i = n-1-i+1 by have := Finset.mem_range.mp hi; omega,
          pow_succ]
        simp only [mul_assoc]
      rw [sum_eq,← ih,show n+1-1-n = 0 by omega,pow_zero,mul_one,pow_succ,pow_succ]
      simp only [sub_mul,mul_sub]
      abel

theorem norm_pow_sub_pow_of_bounded_powers (x y : A) (n : ℕ) (B C : ℝ)
    (hx : ∀ i ≤ n, ‖x^i‖ ≤ B) (hy : ∀ i ≤ n, ‖y^i‖ ≤ C) :
    ‖x^n - y^n‖ ≤ n * (B * ‖x-y‖ * C) := by
  have hb : 0 ≤ B := (norm_nonneg _).trans (hx 0 (Nat.zero_le _))
  rw [pow_sub_pow_noncomm]
  calc
    ‖∑ i ∈ Finset.range n, x^i * (x-y) * y^(n-1-i)‖ ≤
        ∑ i ∈ Finset.range n, ‖x^i * (x-y) * y^(n-1-i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range n, B * ‖x-y‖ * C := by
      apply Finset.sum_le_sum
      intro i hi
      have il := (Finset.mem_range.mp hi).le
      have iy : n-1-i ≤ n := by omega
      have m := (norm_mul_le (x^i) (x-y)).trans
        (mul_le_mul_of_nonneg_right (hx i il) (norm_nonneg _))
      exact (norm_mul_le _ _).trans
        (mul_le_mul m (hy _ iy) (norm_nonneg _) (mul_nonneg hb (norm_nonneg _)))
    _ = _ := by simp [nsmul_eq_mul]

end CompactLascar
