module

public import CompactLascarProof.CompactSubgroupLieAlgebra
public import CompactLascarProof.ExponentialProductChart
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


/-! Near zero, a transverse direction whose exponential lies in
a compact subgroup must vanish. This gives a local exponential
description of the subgroup without assuming a Lie-group structure. -/
noncomputable section
open scoped Classical Topology Asymptotics
open Filter Set Asymptotics
namespace CompactLascar

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A]
  [CompleteSpace A] [FiniteDimensional ℝ A]
variable (K : Subgroup Aˣ) (hc : IsCompact (unitSubgroupCarrier K))

theorem exp_transverse_eq_zero (Q : Submodule ℝ A)
    (hd : Disjoint (compactUnitLieAlgebra K hc) Q) :
    ∀ᶠ v : A in 𝓝 0, v ∈ Q → NormedSpace.exp v ∈ unitSubgroupCarrier K → v = 0 := by
  by_contra no
  have existsBad (n : ℕ) :
      ∃ v : A, ‖v‖ < 1 / ((n : ℝ)+1) ∧ v ∈ Q ∧
        NormedSpace.exp v ∈ unitSubgroupCarrier K ∧ v ≠ 0 := by
    by_contra! all
    apply no
    apply Metric.eventually_nhds_iff.mpr
    exact ⟨1 / ((n : ℝ)+1),by positivity,fun v dv hq he => all v (by simpa using dv) hq he⟩
  choose v hsmall hv hm hn using existsBad
  have vz : Tendsto v atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun i => (hsmall i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  let u (n : ℕ) := ‖v n‖⁻¹ • v n
  have hn' (n : ℕ) : 0 < ‖v n‖ := norm_pos_iff.mpr (hn n)
  have us (n : ℕ) : u n ∈ Metric.sphere (0 : A) 1 := by
    change dist (‖v n‖⁻¹ • v n) 0 = 1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (hn' n),
      inv_mul_cancel₀ (hn' n).ne']
  obtain ⟨X,hX,j,hj,ut⟩ := (isCompact_sphere (0 : A) 1).tendsto_subseq us
  have XQ : X ∈ Q := Q.closed_of_finiteDimensional.mem_of_tendsto ut
    (Eventually.of_forall fun n => Q.smul_mem _ (hv (j n)))
  let s (n : ℕ) := ‖v (j n)‖
  let a (n : ℕ) := NormedSpace.exp (v (j n))
  have vj := vz.comp hj.tendsto_atTop
  have sj : Tendsto s atTop (𝓝 0) := by simpa only [s,Function.comp_apply,norm_zero] using vj.norm
  have small : (fun v : A => NormedSpace.exp v - 1 - v) =o[𝓝 0] (fun v : A => v) := by
    simpa only [sub_zero,ContinuousLinearMap.id_apply,NormedSpace.exp_zero] using
      (hasFDerivAt_iff_isLittleO.mp (exp_hasStrictFDerivAt_zero_real (A := A)).hasFDerivAt)
  have small' := small.comp_tendsto vj
  have den (n : ℕ) : s n ≠ 0 := (hn' (j n)).ne'
  have ratio : Tendsto (fun n => ‖a n - 1 - v (j n)‖ / s n) atTop (𝓝 0) :=
    (isLittleO_iff_tendsto (fun n h => (den n h).elim)).mp small'.norm_norm
  have err : Tendsto (fun n => (s n)⁻¹ • (a n - 1 - v (j n))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [norm_smul,Real.norm_eq_abs,abs_inv,show ∀ n, |s n| = s n from
      fun n => abs_of_pos (hn' (j n))]
    simpa only [div_eq_inv_mul] using ratio
  have dt : Tendsto (fun n => (s n)⁻¹ • (a n - 1)) atTop (𝓝 X) := by
    have eq (n : ℕ) :
        (s n)⁻¹ • (a n - 1 - v (j n)) + u (j n) = (s n)⁻¹ • (a n - 1) := by
      change (s n)⁻¹ • (a n - 1 - v (j n)) + (s n)⁻¹ • v (j n) = _
      rw [← smul_add,sub_add_cancel]
    simpa only [zero_add] using (err.add ut).congr' (Eventually.of_forall eq)
  have XK := exponentialDirection_of_secants K hc a s X
    (Eventually.of_forall fun n => hm (j n))
    (Eventually.of_forall fun n => hn' (j n)) sj dt
  have zero : X = 0 := (Submodule.disjoint_def.mp hd) X XK XQ
  rw [zero] at hX
  simp at hX

theorem exp_image_mem_nhdsWithin_compactUnitSubgroup
    {U : Set (compactUnitLieAlgebra K hc)} (hu : U ∈ 𝓝 0) :
    (fun X : compactUnitLieAlgebra K hc => NormedSpace.exp (X : A)) '' U ∈
      𝓝[unitSubgroupCarrier K] (1 : A) := by
  let P := compactUnitLieAlgebra K hc
  obtain ⟨Q,hPQ⟩ := P.exists_isCompl
  let chart := expProductChart P Q hPQ
  have h₀ : (0 : P × Q) ∈ chart.source := expProductChart_source P Q hPQ
  have h₁ : (1 : A) ∈ chart.target := expProductChart_target P Q hPQ
  have left0 : chart.symm 1 = 0 := by
    rw [← expProduct_zero P Q]
    exact chart.left_inv h₀
  have inv0 : Tendsto chart.symm (𝓝 1) (𝓝 0) := by
    rw [← left0]
    exact chart.symm.continuousAt h₁
  have second : Tendsto (fun x => ((chart.symm x).2 : A)) (𝓝[unitSubgroupCarrier K] 1) (𝓝 0) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp
      (inv0.mono_left nhdsWithin_le_nhds)
  have transverse := second.eventually (exp_transverse_eq_zero K hc Q hPQ.disjoint)
  have nearTarget : ∀ᶠ x in 𝓝[unitSubgroupCarrier K] (1 : A), x ∈ chart.target :=
    nhdsWithin_le_nhds (chart.open_target.mem_nhds h₁)
  have first : Tendsto (fun x => (chart.symm x).1) (𝓝[unitSubgroupCarrier K] 1) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto.comp (inv0.mono_left nhdsWithin_le_nhds)
  have inU := first.eventually hu
  filter_upwards [nearTarget,transverse,self_mem_nhdsWithin,inU] with x xt hq hx xu
  let p := chart.symm x
  have eq : NormedSpace.exp (p.1 : A) * NormedSpace.exp (p.2 : A) = x :=
    chart.right_inv xt
  have minus : NormedSpace.exp (-(p.1 : A)) ∈ unitSubgroupCarrier K := by
    simpa only [neg_one_smul] using p.1.property (-1 : ℝ)
  have ex : NormedSpace.exp (p.2 : A) ∈ unitSubgroupCarrier K := by
    have prod := unitSubgroupCarrier_mul K minus hx
    rwa [← eq,← mul_assoc,← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
      neg_add_cancel,NormedSpace.exp_zero,one_mul] at prod
  have z : (p.2 : A) = 0 := hq p.2.property ex
  refine ⟨p.1,xu,?_⟩
  simpa only [z,NormedSpace.exp_zero,mul_one] using eq

theorem exp_mem_nhdsWithin_compactUnitSubgroup :
    Set.range (fun X : compactUnitLieAlgebra K hc => NormedSpace.exp (X : A)) ∈
      𝓝[unitSubgroupCarrier K] (1 : A) := by
  rw [← Set.image_univ]
  exact exp_image_mem_nhdsWithin_compactUnitSubgroup K hc Filter.univ_mem

end CompactLascar
