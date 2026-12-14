module

public import CompactLascarProof.Statement
public import CompactLascarProof.CoordinateLascarRealization
public import CompactLascarProof.LascarLogicTopology
public import CompactLascarProof.LanguageSize
public import CompactLascarProof.OneBasedRealWitnesses

@[expose] public section


/-! State the realization as a property of a first-order language
and its theory, using the actual Lascar stabilizer subgroup. -/
noncomputable section
open scoped Classical FirstOrder Topology
open FirstOrder Language
namespace CompactLascar

universe u
variable (G : Type u) [Group G] [TopologicalSpace G]

variable {G}
variable [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
variable {I : Type u} {H : I → Type u} {M : Mesh}
variable [∀ j, Group (H j)] [∀ j, MetricSpace (H j)]
variable [∀ j, IsIsometricSMul (H j) (H j)] [∀ j, IsIsometricSMul (H j)ᵐᵒᵖ (H j)]
variable {g : FamilyNets M H} {π : Maps G H}

set_option maxHeartbeats 1500000 in
theorem simpleLascarRealization_of_coordinates
    (reg : M.Rapid) (hc : ∀ i, Continuous (π i))
    (ker : IsTotallyDisconnected {x | ∀ i, π i x = 1}) (op : OpenProjections π)
    (bound : Cardinal.{u}) (infinite : Cardinal.aleph0 ≤ bound)
    (indices : Cardinal.mk I ≤ bound) (markers : Cardinal.mk (Marker g π) ≤ bound) :
    SimpleLascarRealization.{u} G bound := by
  let L := diagramLanguage g π
  have size : L.card ≤ bound := diagramLanguage_card_bound infinite indices markers
  obtain ⟨complete,qe,simple,V,hV,ord,f,U,t,model,sat,hom,card,m,S,a,kernel,iso⟩ :=
    coordinate_lascar_realization.{u,u,u,u} (g := g) (π := π) reg hc ker op
  let := hV
  let := ord
  let := diagramStructure g π f U t
  let : CompactSpace (Y g π) := isCompact_iff_compactSpace.mp (compact_Y g hc)
  let : TotallyDisconnectedSpace (Y g π) :=
    totallyDisconnectedSpace_subtype_iff.mpr (disconnected_Y g ker)
  let T := admissibleCompanionIn.{u,u,u,u+1} g π
  let κ := requestCardinal.{u}
  let q := diagramTranslation m a.val
  have well : orbitQuotientWellDefined (L := L) (S.val : Set V) q.ker := by
    apply orbitQuotient_from_kernel q
    intro σ τ same
    have eq := congrArg Prod.snd (orbitType_same_code m (S.val : Set V) a σ τ same)
    change (t a.val)⁻¹ * t (σ • a.val) = (t a.val)⁻¹ * t (τ • a.val) at eq
    change t (σ • a.val) * (t a.val)⁻¹ = t (τ • a.val) * (t a.val)⁻¹
    rw [mul_left_cancel eq]
  have oneBased : HasOneBasedRealWitnesses L T V := by
    intro P Q
    exact diagram_hasOneBasedRealWitnesses reg hc ker op m model sat card (P := P) (Q := Q)
  have unary (n : ℕ) (hne : n ≠ 1) : IsEmpty (L.Functions n) := by
    cases n with
    | zero => exact inferInstanceAs (IsEmpty Empty)
    | succ n =>
      cases n with
      | zero => exact (hne rfl).elim
      | succ n => exact inferInstanceAs (IsEmpty Empty)
  have binary (n : ℕ) (hne : n ≠ 2) : IsEmpty (L.Relations n) := by
    cases n with
    | zero => exact inferInstanceAs (IsEmpty PEmpty)
    | succ n =>
      cases n with
      | zero => exact inferInstanceAs (IsEmpty PEmpty)
      | succ n =>
        cases n with
        | zero => exact (hne rfl).elim
        | succ n => exact inferInstanceAs (IsEmpty PEmpty)
  refine ⟨L,T,size,unary,binary,complete,qe,simple,V,inferInstance,hV,model,oneBased,card,sat,hom,S,?_,?_⟩
  · exact kernel.symm ▸ well
  · have transfer (K : Subgroup (languageAutomorphisms L V)) (e : K = q.ker) :
        ∃ normal : K.Normal,
          letI := normal
          letI := logicTopologyFromOrbit (S.val : Set V) K
          Nonempty ((languageAutomorphisms L V ⧸ K) ≃ₜ* G) := by
      subst K
      exact ⟨inferInstance,iso⟩
    exact transfer _ kernel

end CompactLascar
