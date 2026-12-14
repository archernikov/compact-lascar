module

public import CompactLascarProof.PhaseKernelFactor
public import CompactLascarProof.SmallElementaryExistence

@[expose] public section


/-! Identify the abstract quotient by small elementary stabilizers
with the group of phases. -/
noncomputable section
open scoped Classical FirstOrder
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

theorem saturated_lascar_kernel
    (hc : ∀ j, Continuous (π j))
    (qe : QuantifierElimination.{0,max uG uI uH,max uG uI uH w,0}
      (admissibleCompanionIn.{uG,uI,uH,w} g π))
    (m : Diagram g π whole f U t)
    {κ : Cardinal.{max uG uI uH w}} (large : Cardinal.aleph0 ≤ κ)
    (model : @Theory.Model _ V (diagramStructure g π f U t)
      (admissibleCompanionIn.{uG,uI,uH,w} g π))
    (sat : @TupleSaturated (diagramLanguage g π) V (diagramStructure g π f U t) κ)
    (hom : @SmallEmbeddingHomogeneous (diagramLanguage g π) V (diagramStructure g π f U t) κ)
    (S₀ : @SmallElementary (diagramLanguage g π) V (diagramStructure g π f U t) κ)
    (a : V) :
    @lascarStabilizers (diagramLanguage g π) V (diagramStructure g π f U t) κ =
      (diagramTranslation m a).ker := by
  let L := diagramLanguage g π
  let := diagramStructure g π f U t
  let models (S : SmallElementary L V κ) : Set V := S.val
  have nonempty (S : SmallElementary L V κ) : (models S).Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty S.val)
    exact ⟨x.val,x.property⟩
  have factor (σ : diagramAutos (g := g) (π := π) f U t) (fixed : ∀ x, t (σ • x) = t x) :
      ∃ (i j : SmallElementary L V κ) (τ : diagramAutos (g := g) (π := π) f U t),
        (∀ x ∈ models i, τ • x = x) ∧ (∀ x ∈ models j, (τ⁻¹ * σ) • x = x) := by
    obtain ⟨i,τ,hi,hj⟩ := saturated_phase_factor hc qe m large model sat hom S₀ σ fixed
    exact ⟨i,S₀,τ,hi,hj⟩
  exact translation_ker t a (diagramAutomorphism_preservesRatio m) models nonempty factor

theorem saturated_lascar_algebraic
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
    ∃ _h : (lascarStabilizers (diagramLanguage g π) V κ).Normal,
      Nonempty ((diagramAutos (g := g) (π := π) f U t ⧸
        lascarStabilizers (diagramLanguage g π) V κ) ≃* G) := by
  let := diagramStructure g π f U t
  obtain ⟨a,onto⟩ := saturated_phase_onto hc qe m large model sat hom
  have ker := saturated_lascar_kernel hc qe m large model sat hom S₀ a
  have normal : (lascarStabilizers (diagramLanguage g π) V κ).Normal :=
    ker.symm ▸ (inferInstance : (diagramTranslation m a).ker.Normal)
  exact ⟨normal,⟨(QuotientGroup.quotientMulEquivOfEq ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective (diagramTranslation m a) onto)⟩⟩

end CompactLascar
