module

public import CompactLascarProof.MatrixPowerApproximation

@[expose] public section


/-! Stability of the exponential limit under a first-order error
in a family of elements with uniformly bounded powers. -/
noncomputable section
open Filter
open scoped Topology
namespace CompactLascar

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A]

theorem tendsto_powers_of_exp_approximation
    {ι : Type*} {l : Filter ι} (a : ι → A) (m : ι → ℕ) (s : ι → ℝ) (X : A)
    (t : ℝ) (B C : ℝ)
    (scale : Tendsto (fun i => (m i : ℝ) * s i) l (𝓝 t))
    (err : Tendsto (fun i => (m i : ℝ) * ‖a i - NormedSpace.exp (s i • X)‖) l (𝓝 0))
    (powA : ∀ᶠ i in l, ∀ j ≤ m i, ‖a i ^ j‖ ≤ B)
    (powExp : ∀ᶠ i in l, ∀ j ≤ m i, ‖NormedSpace.exp (s i • X) ^ j‖ ≤ C) :
    Tendsto (fun i => a i ^ m i) l (𝓝 (NormedSpace.exp (t • X))) := by
  have exp_limit : Tendsto (fun i => NormedSpace.exp (s i • X)^m i) l
      (𝓝 (NormedSpace.exp (t • X))) := by
    have hh := scale.smul (tendsto_const_nhds (x := X) (f := l))
    have h := (NormedSpace.exp_continuous (𝔸 := A).tendsto (t • X)).comp hh
    convert h using 1
    funext i
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    rfl
  have zero : Tendsto (fun i => a i ^ m i - NormedSpace.exp (s i • X)^m i) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hz : Tendsto (fun i => B * ((m i : ℝ) * ‖a i - NormedSpace.exp (s i • X)‖) * C) l (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul err).mul (tendsto_const_nhds (x := C))
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hz
    filter_upwards [powA,powExp] with i pa pe
    convert norm_pow_sub_pow_of_bounded_powers (a i) (NormedSpace.exp (s i • X)) (m i) B C pa pe using 1
    ring
  simpa only [zero_add,sub_add_cancel] using zero.add exp_limit

end CompactLascar
