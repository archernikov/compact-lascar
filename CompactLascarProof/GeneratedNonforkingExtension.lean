module

public import CompactLascarProof.RealNondividing
public import CompactLascarProof.ReplicaIndiscernibility
public import CompactLascarProof.GeneratedEmbedding

@[expose] public section


/-! The generated intersection condition extends from a parameter
set to all parameters of the model, preserving the original type. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language Set
namespace CompactLascar

universe uG uI uH w
variable {G : Type uG} {I : Type uI} {H : I → Type uH} {M : Mesh}
variable [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
variable [∀ j, Group (H j)] [∀ j, MetricSpace (H j)]
variable [∀ j, IsIsometricSMul (H j) (H j)] [∀ j, IsIsometricSMul (H j)ᵐᵒᵖ (H j)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {V : Type (max uG uI uH w)} [LinearOrder V] [Nonempty V]
variable {f : Functions V} {U : Many V H} {t : V → G}

set_option maxHeartbeats 1500000 in
theorem generated_nondividing_extension
    (reg : M.Rapid) (hc : ∀ i, Continuous (π i))
    (ker : IsTotallyDisconnected {x | ∀ i, π i x = 1}) (op : OpenProjections π)
    (model : @Theory.Model _ V (diagramStructure g π f U t)
      (admissibleCompanionIn.{uG,uI,uH,w} g π))
    (m : Diagram g π whole f U t)
    {α : Type} [Finite α] (a : α → V) (B C : Set V)
    (indep : ∀ x, GeneratedBy f a x → GeneratedBy f (Subtype.val : B → V) x →
      GeneratedBy f (Subtype.val : C → V) x) :
    let L := diagramLanguage g π
    let T := admissibleCompanionIn.{uG,uI,uH,w} g π
    letI := diagramStructure g π f U t
    ∃ (W : Type (max uG uI uH w)) (s : L.Structure W) (nonempty : Nonempty W),
      letI := s
      letI := nonempty
      (W ⊨ T) ∧
      ∃ (e j : V ↪ₑ[L] W), (∀ x ∈ B ∪ C, j x = e x) ∧
        RealTupleNondividing T (j ∘ a) (Set.range e) (e '' C) := by
  let L := diagramLanguage g π
  let T := admissibleTheory.{uG,uI,uH,w} g π
  let T' := admissibleCompanionIn.{uG,uI,uH,w} g π
  let := diagramStructure g π f U t
  let := model
  let D : Set V := {z | GeneratedBy f (Subtype.val : (B ∪ C : Set V) → V) z}
  have closed : ∀ n k (z : D), f n k z.val ∈ D := fun n k z => .apply z.property n k
  let N := Replicas (J := ℕ) D
  let ord := replicaOrder (J := ℕ) D
  let F := replicaFunctions (J := ℕ) D f
  let P := replicaLabels (J := ℕ) (g := g) (π := π) D U t
  let p := t ∘ replicaOriginal (J := ℕ) D
  let sn := replicaDiagramStructure (g := g) (π := π) (f := f) (U := U) (t := t) D
  let := sn
  let r (i : ℕ) := replicaDiagramEmbedding (g := g) (π := π) (U := U) (t := t) D i closed
  let : Nonempty N := ⟨r 0 (Classical.choice ‹Nonempty V›)⟩
  have ngood : @Diagram N G I H M _ _ _ ord g π whole F P p := diagram_replicas D m closed
  have mn : N ⊨ T := (admissibleTheory_iff.{uG,uI,uH,w} g π hc N).mpr
    ⟨ord,F,P,p,ngood,rfl⟩
  let N₀ : T.ModelType.{0,max uG uI uH,max uG uI uH w} := {Carrier := N,is_model := mn}
  obtain ⟨W,⟨l⟩⟩ := model_embeds_ec_axioms.{0,max uG uI uH,w} N₀
  have qe := admissibleCompanionIn_qe.{uG,uI,uH,w} (g := g) reg hc ker op
  let e : V ↪ₑ[L] W := elementary_of_quantifierElimination qe (l.comp (r 0))
  let j : V ↪ₑ[L] W := elementary_of_quantifierElimination qe (l.comp (r 1))
  have agree (x : V) (hx : x ∈ B ∪ C) : j x = e x := by
    have hx' : x ∈ D := show GeneratedBy f (Subtype.val : (B ∪ C : Set V) → V) x from
      GeneratedBy.parameter (⟨x,hx⟩ : (B ∪ C : Set V))
    exact congrArg l (replicaPoint_base D 1 0 hx')
  exact ⟨W,inferInstance,inferInstance,W.is_model,e,j,agree,by
    apply admissibleCompanion_nondividing_of_generated.{uG,uI,uH,w}
      (g := g) (π := π) reg hc ker op W α (j ∘ a) (Set.range e) (e '' C)
    intro ordW d U' t' diagram eq z za zb
    let ee : @Language.Embedding L V W (diagramStructure g π f U t) (diagramStructure g π d U' t') :=
      eq ▸ e.toEmbedding
    let jj : @Language.Embedding L V W (diagramStructure g π f U t) (diagramStructure g π d U' t') :=
      eq ▸ j.toEmbedding
    have ee_apply (x : V) : ee x = e x := embedding_cast_target_apply eq e.toEmbedding x
    have jj_apply (x : V) : jj x = j x := embedding_cast_target_apply eq j.toEmbedding x
    let eRange (z : Set.range e) : V := z.property.choose
    have eqRange (z : Set.range e) : ee (eRange z) = z.val :=
      (ee_apply _).trans z.property.choose_spec
    obtain ⟨x,xa,xz⟩ := (generatedBy_embedding_iff a z jj).mp
      (by rw [show ⇑jj ∘ a = ⇑j ∘ a from funext (fun i => jj_apply (a i))]; exact za)
    obtain ⟨y,_,yz⟩ := (generatedBy_embedding_iff eRange z ee).mp
      (by rw [show ⇑ee ∘ eRange = (Subtype.val : Set.range e → W) from funext eqRange]; exact zb)
    have pair : replicaPoint D 1 x = replicaPoint D 0 y :=
      l.injective ((jj_apply x).symm.trans (xz.trans (yz.symm.trans (ee_apply y))))
    have xy := congrArg (replicaOriginal D) pair
    simp only [replicaOriginal_point] at xy
    subst y
    have xd : x ∈ D := by
      by_contra out
      exact replicaPoint_ne D 1 0 (by decide) out pair
    have xc : GeneratedBy f (Subtype.val : C → V) x :=
      (generatedBy_union.mp xd).elim (indep x xa) id
    have imageGen : GeneratedBy d (ee ∘ (Subtype.val : C → V)) z :=
      (generatedBy_embedding_iff Subtype.val z ee).mpr ⟨x,xc,yz⟩
    apply imageGen.map_parameters
    intro i
    exact ⟨⟨e i.val,⟨i.val,i.property,rfl⟩⟩,(ee_apply i.val).symm⟩⟩

end CompactLascar
