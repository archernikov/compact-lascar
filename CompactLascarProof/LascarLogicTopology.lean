module

public import CompactLascarProof.Statement
public import CompactLascarProof.SaturatedLascarTopology

@[expose] public section


/-! The logic topology on the Lascar quotient, presented directly
using types of automorphic copies of a small elementary submodel. -/
noncomputable section
open scoped Classical FirstOrder Topology
open FirstOrder Language Set
namespace CompactLascar

universe w
variable {L : Language} {V : Type w} [L.Structure V] [Nonempty V]

theorem orbitQuotient_from_kernel
    {G : Type*} [Group G] (q : languageAutomorphisms L V →* G)
    {S : Set V}
    (respect : ∀ σ τ : languageAutomorphisms L V,
      automorphismOrbitType S σ = automorphismOrbitType S τ → q σ = q τ) :
    orbitQuotientWellDefined S q.ker := by
  intro σ
  let p : automorphismOrbitTypeSpace (L := L) S :=
    ⟨automorphismOrbitType S σ,Set.mem_range_self σ⟩
  have h := respect p.property.choose σ p.property.choose_spec
  apply QuotientGroup.eq.mpr
  change q (p.property.choose⁻¹ * σ) = 1
  rw [map_mul,map_inv,h,inv_mul_cancel]

end CompactLascar
