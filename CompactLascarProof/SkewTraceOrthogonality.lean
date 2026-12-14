module

public import CompactLascarProof.UnitaryTraceForm

@[expose] public section


/-! Trace orthogonality of skew-Hermitian matrices implies vanishing
of the complex trace of their product. -/
noncomputable section
open scoped Classical Matrix
open Matrix
namespace CompactLascar

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {X Y : Matrix n n ℂ}

omit [DecidableEq n] in
theorem trace_mul_real_of_skew (hx : Xᴴ = -X) (hy : Yᴴ = -Y) :
    star (Matrix.trace (X*Y)) = Matrix.trace (X*Y) := by
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hx,hy,neg_mul,mul_neg,neg_neg,
    Matrix.trace_mul_comm]

theorem trace_mul_eq_zero_of_skew_orthogonal (hx : Xᴴ = -X) (hy : Yᴴ = -Y)
    (h : unitaryTraceForm X Y = 0) :
    Matrix.trace (X*Y) = 0 := by
  have re0 : (Matrix.trace (X*Y)).re = 0 := by
    rw [unitaryTraceForm_apply,hx,neg_mul,Matrix.trace_neg,Complex.neg_re] at h
    exact neg_eq_zero.mp h
  have hs := trace_mul_real_of_skew hx hy
  have he := congrArg Complex.im hs
  have im0 : (Matrix.trace (X*Y)).im = 0 := by
    change -(Matrix.trace (X*Y)).im = (Matrix.trace (X*Y)).im at he
    linarith
  exact Complex.ext re0 im0

end CompactLascar
