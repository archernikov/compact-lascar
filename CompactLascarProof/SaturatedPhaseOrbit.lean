module

public import CompactLascarProof.Statement
public import CompactLascarProof.SingletonSaturation
public import CompactLascarProof.TwoPointSaturation

@[expose] public section


/-! In a saturated companion with the small-embedding homogeneity
property, the automorphism phase homomorphism is onto. -/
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

theorem saturated_phase_onto (hc : ∀ j, Continuous (π j))
    (qe : QuantifierElimination.{0,max uG uI uH,max uG uI uH w,0}
      (admissibleCompanionIn.{uG,uI,uH,w} g π))
    (m : Diagram g π whole f U t)
    {κ : Cardinal.{max uG uI uH w}} (large : Cardinal.aleph0 ≤ κ)
    (model : @Theory.Model _ V (diagramStructure g π f U t)
      (admissibleCompanionIn.{uG,uI,uH,w} g π))
    (sat : @TupleSaturated (diagramLanguage g π) V (diagramStructure g π f U t) κ)
    (hom : @SmallEmbeddingHomogeneous (diagramLanguage g π) V (diagramStructure g π f U t) κ) :
    ∃ a : V, Function.Surjective (diagramTranslation m a) := by
  obtain ⟨a,ha⟩ := saturated_hasSingleton hc qe large model sat
  refine ⟨a,diagramTranslation_surjective m a ?_ ?_⟩
  · intro u A _ diagram
    exact saturated_twoPoint hc qe m a ha large model sat u A diagram
  · intro b hb
    let P := PUnit.{max uG uI uH w + 1}
    let F : Functions P := fun _ _ x => x
    let C : Many P H := fun _ _ _ _ => 1
    let q : P → G := fun _ => 1
    let := diagramStructure g π F C q
    let := diagramStructure g π f U t
    have small : Cardinal.mk P < κ := (Cardinal.lt_aleph0_of_finite P).trans_le large
    let emb (x : V) (hx : singletonClosed f x) : P ↪[diagramLanguage g π] V :=
      diagramEmbedding (g := g) (π := π) (f := F) (U := C) (t := q)
        ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩ f U t
        (fun n k _ => (hx n k).symm)
        (fun _ _ => by
          apply Prod.ext
          · funext i n
            exact ((m.valid i).norm n).1 x trivial
          · change (t x)⁻¹ * t x = (1 : G)⁻¹ * 1
            simp)
    obtain ⟨σ,hσ⟩ := hom P small (emb a ha) (emb b hb)
    exact ⟨σ,hσ PUnit.unit⟩

end CompactLascar
