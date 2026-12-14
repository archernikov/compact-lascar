module

public import CompactLascarProof.AdmissibleTheory
public import CompactLascarProof.ExtendAnywhere
public import CompactLascarProof.ExistentialAxioms

@[expose] public section


/-! The finite extension lemma supplies the local sufficient conditions
for the existential closure axioms. -/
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

theorem admissible_local_condition
    (reg : M.Rapid) (hc : ∀ j, Continuous (π j))
    (ker : IsTotallyDisconnected {u | ∀ j, π j u = 1}) (op : OpenProjections π)
    (V : Type (max uG uI uH w)) [Nonempty V] [(diagramLanguage g π).Structure V]
    {k n : ℕ} {φ : (diagramLanguage g π).BoundedFormula (Fin k) n} (hq : QuantifierFree φ)
    (a : Fin k → V) (ext : canRealizeInExtension (admissibleTheory.{uG,uI,uH,w} g π) φ a) :
    ∃ θ, sufficientCondition.{0,max uG uI uH,w} (admissibleTheory.{uG,uI,uH,w} g π) θ φ ∧ θ.Realize a := by
  obtain ⟨W,s,inh,models,e,b,hb⟩ := ext
  let := s
  let := inh
  let := models
  obtain ⟨ord,f,U,t,adm,eq⟩ := (admissibleTheory_iff.{uG,uI,uH,w} g π hc W).mp models
  change s = diagramStructure g π f U t at eq
  subst s
  let := diagramStructure g π f U t
  let := ord
  have hb' : realizes f U t φ (e.toEmbedding ∘ a) b := hb
  obtain ⟨θ,hθ,yes,extend⟩ := extend_anywhere.{max uG uI uH w,max uG uI uH w} reg hc ker op adm hq (e.toEmbedding ∘ a) b hb'
  refine ⟨θ,⟨hθ,?_⟩,?_⟩
  · intro N struc hn model aN hN
    obtain ⟨ordN,d,A,o,admN,eqN⟩ := (admissibleTheory_iff.{uG,uI,uH,w} g π hc N).mp model
    change struc = diagramStructure g π d A o at eqN
    subst struc
    let := diagramStructure g π d A o
    let := ordN
    obtain ⟨P,ordP,F,C,q,ok,emb,bP,real⟩ := extend N d A o aN admN hN
    let := diagramStructure g π F C q
    let : Nonempty P := ⟨emb.toEmbedding (Classical.choice hn)⟩
    have modelP := (admissibleTheory_iff.{uG,uI,uH,w} g π hc P).mpr ⟨ordP,F,C,q,ok,rfl⟩
    exact ⟨P,diagramStructure g π F C q,inferInstance,modelP,emb,bP,real⟩
  · have h := embedding_realize_qf e hθ a (default : Fin 0 → V)
    rw [show (⇑e ∘ (default : Fin 0 → V)) = (default : Fin 0 → W) from Subsingleton.elim _ _] at h
    exact h.mp yes

end CompactLascar
