module

public import CompactLascarProof.Statement
public import CompactLascarProof.AdmissibleCompletionIn
public import CompactLascarProof.IndiscernibleAmalgam
public import CompactLascarProof.IndiscernibleShared
public import CompactLascarProof.FiniteRowRealization

@[expose] public section


/-! The generated intersection criterion implies real nondividing. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe uG uI uH w u v
variable {L : Language.{u,v}}

variable {G : Type uG} {I : Type uI} {H : I → Type uH} {M : Mesh}
variable [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
variable [∀ j, Group (H j)] [∀ j, MetricSpace (H j)]
variable [∀ j, IsIsometricSMul (H j) (H j)] [∀ j, IsIsometricSMul (H j)ᵐᵒᵖ (H j)]
variable {g : FamilyNets M H} {π : Maps G H}

set_option maxHeartbeats 1500000 in
theorem admissibleCompanion_nondividing_of_generated
    (reg : M.Rapid) (hc : ∀ i, Continuous (π i))
    (ker : IsTotallyDisconnected {x | ∀ i, π i x = 1}) (op : OpenProjections π) :
    let A := admissibleCompanionIn.{uG,uI,uH,w} g π
    ∀ (V : Type (max uG uI uH w)) [s : (diagramLanguage g π).Structure V]
      [Nonempty V] [V ⊨ A] (α : Type) [Finite α] (a : α → V) (B C : Set V),
      (∀ (ord : LinearOrder V) (f : Functions V) (U : Many V H) (t : V → G),
        @Diagram V G I H M _ _ _ ord g π whole f U t →
        s = diagramStructure g π f U t →
        ∀ x, GeneratedBy f a x → GeneratedBy f (Subtype.val : B → V) x →
          GeneratedBy f (Subtype.val : C → V) x) →
      RealTupleNondividing A a B C := by
  let L := diagramLanguage g π
  let T := admissibleTheory.{uG,uI,uH,w} g π
  have qe := admissibleCompanionIn_qe.{uG,uI,uH,w} (g := g) reg hc ker op
  let : CompactSpace (Y g π) := isCompact_iff_compactSpace.mp (compact_Y g hc)
  let : TotallyDisconnectedSpace (Y g π) :=
    totallyDisconnectedSpace_subtype_iff.mpr (disconnected_Y g ker)
  intro _A V sv hv vm α _ a B C independent
  have hvT : V ⊨ T := Theory.Model.mono vm Set.subset_union_left
  obtain ⟨ordV,f,U,t,mV,ve⟩ := (admissibleTheory_iff.{uG,uI,uH,w} g π hc V).mp hvT
  change sv = diagramStructure g π f U t at ve
  subst sv
  let := ordV
  let := diagramStructure g π f U t
  have small : ∀ x : V, GeneratedBy f a x → GeneratedBy f (Subtype.val : B → V) x →
      GeneratedBy f (Subtype.val : C → V) x := independent ordV f U t mV rfl
  intro W sw hw wm e β _ c hcB b b0 row φ ht k
  have hwT : W ⊨ T := Theory.Model.mono wm Set.subset_union_left
  obtain ⟨ordW,d,A,o,mW,we⟩ := (admissibleTheory_iff.{uG,uI,uH,w} g π hc W).mp hwT
  change sw = diagramStructure g π d A o at we
  subst sw
  let := ordW
  let := diagramStructure g π d A o
  have base := indisc_shared_over_base e.toEmbedding small hcB b0
  obtain ⟨N,ordN,F,P,z,good,l,a',agree⟩ := indisc_row_amalgam mW row base
  let := ordN
  let := diagramStructure g π F P z
  let : Nonempty N := ⟨l (Classical.choice hw)⟩
  have hm : N ⊨ T := (admissibleTheory_iff.{uG,uI,uH,w} g π hc N).mpr
    ⟨ordN,F,P,z,good,rfl⟩
  let N₀ : T.ModelType.{0,max uG uI uH,max uG uI uH w} :=
    {Carrier := N,is_model := hm}
  obtain ⟨R,⟨r⟩⟩ := model_embeds_ec_axioms.{0,max uG uI uH,w} N₀
  let el : W ↪ₑ[L] R := elementary_of_quantifierElimination qe (r.comp l)
  have init : φ.Realize (Sum.elim (e ∘ a) (b 0)) := by
    have eq : e ∘ Sum.elim a c = Sum.elim (e ∘ a) (b 0) := by rw [b0,Sum.comp_elim]
    have h := (e.map_formula φ (Sum.elim a c)).mpr ht
    rwa [eq] at h
  obtain ⟨θ,hθ,hiff⟩ := qe (α ⊕ β) 0 φ
  have initθ : BoundedFormula.Realize θ (Sum.elim (e ∘ a) (b 0)) default :=
    (hiff W (Sum.elim (e ∘ a) (b 0)) default).mpr init
  have finiteRow (i : ℕ) (_ : i < k) :
      φ.Realize (Sum.elim (r ∘ a') (el ∘ b i)) := by
    have nθ := (agree i θ hθ).mp initθ
    have rq := (embedding_realize_qf r hθ (Sum.elim a' (l ∘ b i)) (default : Fin 0 → N)).mpr nθ
    rw [show ⇑r ∘ (default : Fin 0 → N) = (default : Fin 0 → R) from Subsingleton.elim _ _,
      Sum.comp_elim] at rq
    exact (hiff R (Sum.elim (r ∘ a') (el ∘ b i)) default).mp rq
  exact elementary_reflect_finiteRow el φ b k (r ∘ a') finiteRow


end CompactLascar
