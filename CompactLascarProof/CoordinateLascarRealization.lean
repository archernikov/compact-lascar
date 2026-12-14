module

public import CompactLascarProof.InfiniteCompanion
public import CompactLascarProof.RequestLimitCardinal
public import CompactLascarProof.RequestHomogeneity
public import CompactLascarProof.SimpleAdmissibleCompanion
public import CompactLascarProof.SaturatedLascarTopology

@[expose] public section


/-! Realization of the phase group from a family of suitable metric
coordinates. The model satisfying the saturation and homogeneity
hypotheses is built by the ordinal request iteration. -/
noncomputable section
open scoped Classical FirstOrder Topology
open FirstOrder Language
namespace CompactLascar

universe uG uI uH w
variable {G : Type uG} {I : Type uI} {H : I → Type uH} {M : Mesh}
variable [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
variable [∀ j, Group (H j)] [∀ j, MetricSpace (H j)]
variable [∀ j, IsIsometricSMul (H j) (H j)] [∀ j, IsIsometricSMul (H j)ᵐᵒᵖ (H j)]
variable {g : FamilyNets M H} {π : Maps G H}

set_option maxHeartbeats 2000000 in
theorem coordinate_lascar_realization
    (reg : M.Rapid) (hc : ∀ i, Continuous (π i))
    (ker : IsTotallyDisconnected {x | ∀ i, π i x = 1}) (op : OpenProjections π) :
    let L := diagramLanguage g π
    let T := admissibleCompanionIn.{uG,uI,uH,max uG uI uH w+1} g π
    T.IsComplete ∧
    QuantifierElimination.{0,max uG uI uH,max uG uI uH w+1,0} T ∧
    CountableLocalDividingCharacter.{max uG uI uH w+1,0,max uG uI uH} T ∧
    ∃ (V : Type (max uG uI uH w+1)) (hv : Nonempty V) (ord : LinearOrder V)
      (f : Functions V) (U : Many V H) (t : V → G),
      letI := hv
      letI := ord
      letI := diagramStructure g π f U t
      letI : CompactSpace (Y g π) := isCompact_iff_compactSpace.mp (compact_Y g hc)
      letI : TotallyDisconnectedSpace (Y g π) :=
        totallyDisconnectedSpace_subtype_iff.mpr (disconnected_Y g ker)
      let κ := requestCardinal.{max uG uI uH w}
      (V ⊨ T) ∧ TupleSaturated L V κ ∧ SmallEmbeddingHomogeneous L V κ ∧ Cardinal.mk V = κ ∧
      ∃ (m : Diagram g π whole f U t) (S₀ : SmallElementary L V κ) (a : S₀.val),
        lascarStabilizers L V κ = (diagramTranslation m a.val).ker ∧
        letI := orbitQuotientTopology m (S₀.val : Set V) a
        Nonempty ((diagramAutos (g := g) (π := π) f U t ⧸
          (diagramTranslation m a.val).ker) ≃ₜ* G) := by
  let L := diagramLanguage g π
  let T := admissibleCompanionIn.{uG,uI,uH,max uG uI uH w+1} g π
  have complete := admissibleCompanionIn_complete.{uG,uI,uH,max uG uI uH w+1}
    (g := g) reg hc ker op
  have qe := admissibleCompanionIn_qe.{uG,uI,uH,max uG uI uH w+1} (g := g) reg hc ker op
  have simple := admissibleCompanion_localDividingCharacter.{uG,uI,uH,max uG uI uH w+1}
    (g := g) reg hc ker op
  change T.IsComplete ∧ _
  refine ⟨complete,qe,simple,?_⟩
  obtain ⟨⟨X,small⟩,inf⟩ := admissibleCompanion_small_start.{uG,uI,uH,w}
    (g := g) hc complete
  let N := requestLimit.{0,max uG uI uH,w} X
  let V := N.Carrier
  let sv : L.Structure V := inferInstance
  let hv : Nonempty V := N.nonempty'
  have vm : V ⊨ T := N.is_model
  let κ := requestCardinal.{max uG uI uH w}
  have sat : TupleSaturated L V κ := requestLimit_tupleSaturated.{0,max uG uI uH,w} X inf
  have card : Cardinal.mk V = κ := requestLimit_card.{0,max uG uI uH,w} X inf small
  let := vm
  have hom := smallEmbeddingHomogeneous_of_requestCardinal.{0,max uG uI uH,w} qe sat card
  have ht : V ⊨ admissibleTheory.{uG,uI,uH,max uG uI uH w+1} g π :=
    Theory.Model.mono vm Set.subset_union_left
  obtain ⟨ord,f,U,t,m,eq⟩ :=
    (admissibleTheory_iff.{uG,uI,uH,max uG uI uH w+1} g π hc V).mp ht
  let := ord
  let : CompactSpace (Y g π) := isCompact_iff_compactSpace.mp (compact_Y g hc)
  let : TotallyDisconnectedSpace (Y g π) :=
    totallyDisconnectedSpace_subtype_iff.mpr (disconnected_Y g ker)
  have vm' : @Theory.Model L V (diagramStructure g π f U t) T :=
    eq ▸ (show @Theory.Model L V sv T from vm)
  have sat' : @TupleSaturated L V (diagramStructure g π f U t) κ :=
    eq ▸ (show @TupleSaturated L V sv κ from sat)
  have hom' : @SmallEmbeddingHomogeneous L V (diagramStructure g π f U t) κ :=
    eq ▸ (show @SmallEmbeddingHomogeneous L V sv κ from hom)
  let := diagramStructure g π f U t
  have langSmall : Cardinal.lift.{max uG uI uH w+1,max uG uI uH} L.card < κ := by
    have hl := Cardinal.lift_lt_univ (Cardinal.lift.{max uG uI uH w,max uG uI uH} L.card)
    simpa only [Cardinal.lift_lift] using hl
  have large : Cardinal.aleph0 < κ := Cardinal.aleph0_lt_univ
  obtain ⟨S₀⟩ := smallElementary_exists.{0,max uG uI uH,max uG uI uH w+1}
    (L := L) (V := V) (max_lt_iff.mpr ⟨large,langSmall⟩)
  obtain ⟨a,k,iso⟩ := saturated_lascar_topological.{uG,uI,uH,max uG uI uH w+1} hc qe m large.le vm' sat' hom' S₀
  exact ⟨V,hv,ord,f,U,t,vm',sat',hom',card,m,S₀,a,k,iso⟩

end CompactLascar
