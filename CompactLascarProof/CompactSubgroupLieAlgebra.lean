module

public import CompactLascarProof.CompactSubgroupTangent

@[expose] public section


/-! The exponential directions of a compact group of units form
a closed real subspace. Conjugation preserves that subspace for
each closed normal subgroup. -/
noncomputable section
open scoped Classical Topology
open Filter Set
namespace CompactLascar

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A]
variable (K : Subgroup Aˣ)

omit [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A] in
theorem unitSubgroupCarrier_mul {a b : A}
    (ha : a ∈ unitSubgroupCarrier K) (hb : b ∈ unitSubgroupCarrier K) :
    a*b ∈ unitSubgroupCarrier K := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  exact ⟨u*v,K.mul_mem hu hv,rfl⟩

theorem exponentialDirection_of_curve (hc : IsCompact (unitSubgroupCarrier K))
    {a : ℝ → A} {X : A} (ha : HasDerivAt a X 0) (one : a 0 = 1)
    (mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), a t ∈ unitSubgroupCarrier K) :
    X ∈ exponentialDirections K := by
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have h := ha.tendsto_slope_zero_right
  exact exponentialDirection_of_secants K hc a id X mem pos nhdsWithin_le_nhds
    (by simpa only [id_eq,zero_add,one] using h)

def compactUnitLieAlgebra (hc : IsCompact (unitSubgroupCarrier K)) : Submodule ℝ A where
  carrier := exponentialDirections K
  zero_mem' t := by rw [smul_zero,NormedSpace.exp_zero]; exact unitSubgroupCarrier_one K
  add_mem' {X Y} hX hY := by
    apply exponentialDirection_of_curve K hc
      (a := fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y))
    · have h := (exp_smul_hasDerivAt_zero_real X).mul (exp_smul_hasDerivAt_zero_real Y)
      rw [show ((fun t : ℝ => NormedSpace.exp (t • X)) * (fun t : ℝ => NormedSpace.exp (t • Y))) =
        (fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y)) from rfl] at h
      simpa only [zero_smul,NormedSpace.exp_zero,mul_one,one_mul] using h
    · simp
    · exact Eventually.of_forall (fun t => unitSubgroupCarrier_mul K (hX t) (hY t))
  smul_mem' c X hx := fun t => by rw [smul_smul]; exact hx (t*c)

theorem compactUnitLieAlgebra_isClosed (hc : IsCompact (unitSubgroupCarrier K)) :
    IsClosed (compactUnitLieAlgebra K hc : Set A) := by
  have eq : (compactUnitLieAlgebra K hc : Set A) =
      ⋂ t : ℝ, (fun X : A => NormedSpace.exp (t • X)) ⁻¹' unitSubgroupCarrier K := by
    ext X
    change (∀ t : ℝ, NormedSpace.exp (t • X) ∈ unitSubgroupCarrier K) ↔
      X ∈ ⋂ t : ℝ, (fun Y : A => NormedSpace.exp (t • Y)) ⁻¹' unitSubgroupCarrier K
    simp only [Set.mem_iInter,Set.mem_preimage]
  rw [eq]
  exact isClosed_iInter fun t =>
    hc.isClosed.preimage (NormedSpace.exp_continuous.comp (continuous_const.smul continuous_id))

theorem exponentialDirection_conj {u : Aˣ}
    (normalizes : ∀ v ∈ K, u * v * u⁻¹ ∈ K)
    {X : A} (hX : X ∈ exponentialDirections K) :
    (u : A) * X * (↑(u⁻¹) : A) ∈ exponentialDirections K := by
  intro t
  obtain ⟨v,hv,hv'⟩ := hX t
  refine ⟨u*v*u⁻¹,normalizes _ hv,?_⟩
  change (u : A) * (v : A) * (↑(u⁻¹) : A) = _
  change (v : A) = NormedSpace.exp (t • X) at hv'
  rw [hv',← NormedSpace.exp_units_conj]
  congr 1
  rw [mul_smul_comm,smul_mul_assoc]

end CompactLascar
