module

public import CompactLascarProof.SaturatedLascarGroup
public import CompactLascarProof.ClosedPhaseOrbit

@[expose] public section


/-! For a saturated homogeneous companion, the quotient by small
elementary stabilizers identifies with the compact phase group
in the topology induced by orbit types. -/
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
variable {V : Type (max uG uI uH w)} [LinearOrder V] [Nonempty V]
variable {f : Functions V} {U : Many V H} {t : V → G}
variable [CompactSpace (Y g π)] [TotallyDisconnectedSpace (Y g π)]

omit [CompactSpace G] [IsTopologicalGroup G] [∀ i, IsIsometricSMul (H i) (H i)]
  [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)] [Nonempty V] in
theorem diagramTranslation_anchor (m : Diagram g π whole f U t) (a b : V) :
    diagramTranslation m a = diagramTranslation m b := by
  apply MonoidHom.ext
  intro σ
  have eq := translation_smul t a (diagramAutomorphism_preservesRatio m) σ b
  change diagramTranslation m a σ = t (σ • b) * (t b)⁻¹
  rw [eq]
  simp [diagramTranslation,mul_assoc]

theorem saturated_lascar_topological
    (hc : ∀ j, Continuous (π j))
    (qe : QuantifierElimination.{0,max uG uI uH,max uG uI uH w,0}
      (admissibleCompanionIn.{uG,uI,uH,w} g π))
    (m : Diagram g π whole f U t)
    {κ : Cardinal.{max uG uI uH w}} (large : Cardinal.aleph0 ≤ κ)
    (model : @Theory.Model _ V (diagramStructure g π f U t)
      (admissibleCompanionIn.{uG,uI,uH,w} g π))
    (sat : @TupleSaturated (diagramLanguage g π) V (diagramStructure g π f U t) κ)
    (hom : @SmallEmbeddingHomogeneous (diagramLanguage g π) V (diagramStructure g π f U t) κ)
    (S₀ : @SmallElementary (diagramLanguage g π) V (diagramStructure g π f U t) κ) :
    letI := diagramStructure g π f U t
    ∃ a : S₀.val,
      lascarStabilizers (diagramLanguage g π) V κ = (diagramTranslation m a.val).ker ∧
      letI := orbitQuotientTopology m (S₀.val : Set V) a
      Nonempty ((diagramAutos (g := g) (π := π) f U t ⧸
        (diagramTranslation m a.val).ker) ≃ₜ* G) := by
  let := diagramStructure g π f U t
  let a : S₀.val := Classical.choice inferInstance
  obtain ⟨b,onto⟩ := saturated_phase_onto hc qe m large model sat hom
  rw [diagramTranslation_anchor m b a.val] at onto
  have closed := phaseOrbit_isClosed sat hom S₀.val.toSubstructure S₀.property
  exact ⟨a,saturated_lascar_kernel hc qe m large model sat hom S₀ a.val,
    ⟨orbitQuotientContinuousMulEquiv m _ a onto closed⟩⟩

end CompactLascar
