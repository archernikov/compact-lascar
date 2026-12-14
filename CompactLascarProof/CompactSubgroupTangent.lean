module

public import CompactLascarProof.ExponentialPowerLimit
public import CompactLascarProof.AlgebraExponentialDerivative
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section


/-! Limits of normalized secants at the identity exponentiate
inside a compact subgroup of the units of a real Banach algebra. -/
noncomputable section
open Filter Set
open scoped Topology Classical
namespace CompactLascar

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A]
variable (K : Subgroup Aˣ)

def unitSubgroupCarrier : Set A := (fun u : Aˣ => (u : A)) '' (K : Set Aˣ)

omit [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A] in
theorem unitSubgroupCarrier_one : (1 : A) ∈ unitSubgroupCarrier K :=
  ⟨1,K.one_mem,rfl⟩

omit [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A] in
theorem unitSubgroupCarrier_pow {a : A} (h : a ∈ unitSubgroupCarrier K) (n : ℕ) :
    a^n ∈ unitSubgroupCarrier K := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨u^n,K.pow_mem hu n,Units.val_pow_eq_pow_val _ _⟩

def exponentialDirections : Set A :=
  {X | ∀ t : ℝ, NormedSpace.exp (t • X) ∈ unitSubgroupCarrier K}

theorem tendsto_floor_mul_zero {ι : Type*} {l : Filter ι} (s : ι → ℝ)
    (hpos : ∀ᶠ i in l, 0 < s i) (hs : Tendsto s l (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun i => (⌊t / s i⌋₊ : ℝ) * s i) l (𝓝 t) := by
  have hdiff : Tendsto (fun i => t - (⌊t / s i⌋₊ : ℝ) * s i) l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hs
    · filter_upwards [hpos] with i hi
      exact sub_nonneg.mpr ((le_div_iff₀ hi).mp (Nat.floor_le (div_nonneg ht hi.le)))
    · filter_upwards [hpos] with i hi
      have hh := (div_lt_iff₀ hi).mp (Nat.lt_floor_add_one (t / s i))
      rw [add_mul,one_mul] at hh
      exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using hh.le)
  simpa only [sub_zero,sub_sub_cancel] using (tendsto_const_nhds (x := t)).sub hdiff

set_option maxHeartbeats 1000000 in
theorem exponentialDirection_of_secants (compact : IsCompact (unitSubgroupCarrier K))
    {ι : Type*} {l : Filter ι} [NeBot l] (a : ι → A) (s : ι → ℝ) (X : A)
    (mem : ∀ᶠ i in l, a i ∈ unitSubgroupCarrier K)
    (pos : ∀ᶠ i in l, 0 < s i) (small : Tendsto s l (𝓝 0))
    (direction : Tendsto (fun i => (s i)⁻¹ • (a i - 1)) l (𝓝 X)) :
    X ∈ exponentialDirections K := by
  have nonneg (t : ℝ) (ht : 0 ≤ t) :
      NormedSpace.exp (t • X) ∈ unitSubgroupCarrier K := by
    obtain ⟨B,hB⟩ := (compact.image continuous_norm).bddAbove
    obtain ⟨C,hC⟩ := (isCompact_Icc.image (f := fun r : ℝ => ‖NormedSpace.exp (r • X)‖)
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).norm).bddAbove
    let m (i : ι) := ⌊t / s i⌋₊
    have scale := tendsto_floor_mul_zero s pos small ht
    have within : Tendsto s l (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨small,pos.mono (fun i hi => hi.ne')⟩
    have diff := direction.sub ((exp_smul_slope_tendsto X).comp within)
    have ndiff : Tendsto (fun i => ‖(s i)⁻¹ • (a i - NormedSpace.exp (s i • X))‖) l (𝓝 0) := by
      simpa only [Function.comp_apply,← smul_sub,sub_sub_sub_cancel_right,sub_self,norm_zero] using diff.norm
    have err : Tendsto (fun i => (m i : ℝ) * ‖a i - NormedSpace.exp (s i • X)‖) l (𝓝 0) := by
      apply (show Tendsto (fun i => ((m i : ℝ) * s i) *
        ‖(s i)⁻¹ • (a i - NormedSpace.exp (s i • X))‖) l (𝓝 0) from by
          simpa only [mul_zero] using scale.mul ndiff).congr'
      filter_upwards [pos] with i hi
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hi]
      field_simp
    have powA : ∀ᶠ i in l, ∀ j ≤ m i, ‖a i ^ j‖ ≤ B :=
      mem.mono fun i ha j _ => hB ⟨_,unitSubgroupCarrier_pow K ha j,rfl⟩
    have powE : ∀ᶠ i in l, ∀ j ≤ m i, ‖NormedSpace.exp (s i • X)^j‖ ≤ C := by
      filter_upwards [pos] with i hi j hj
      rw [← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
      have top : (j : ℝ) * s i ≤ t :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hi.le).trans
          ((le_div_iff₀ hi).mp (Nat.floor_le (div_nonneg ht hi.le)))
      exact hC ⟨_,⟨mul_nonneg (Nat.cast_nonneg _) hi.le,top⟩,rfl⟩
    exact compact.isClosed.mem_of_tendsto
      (tendsto_powers_of_exp_approximation a m s X t B C scale err powA powE)
      (mem.mono fun i hi => unitSubgroupCarrier_pow K hi (m i))
  intro t
  by_cases ht : 0 ≤ t
  · exact nonneg t ht
  · obtain ⟨u,hu,he⟩ := nonneg (-t) (by linarith)
    refine ⟨u⁻¹,K.inv_mem hu,?_⟩
    change (u : A) = NormedSpace.exp (-t • X) at he
    have eq : (u : A) * NormedSpace.exp (t • X) = 1 := by
      rw [he,← NormedSpace.exp_add_of_commute (((Commute.refl X).smul_left (-t)).smul_right t),
        ← add_smul,neg_add_cancel,zero_smul,NormedSpace.exp_zero]
    calc
      (↑(u⁻¹) : A) = (↑(u⁻¹) : A) * ((u : A) * NormedSpace.exp (t • X)) := by rw [eq,mul_one]
      _ = NormedSpace.exp (t • X) := by rw [← mul_assoc,Units.inv_mul,one_mul]

end CompactLascar
