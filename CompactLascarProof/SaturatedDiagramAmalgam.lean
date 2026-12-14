module

public import CompactLascarProof.AdmissibleCompletionIn
public import CompactLascarProof.SaturatedUniversalExtension
public import CompactLascarProof.ClosedAmalgam

@[expose] public section


/-! Absorb a small diagram across an explicitly prescribed closed
overlap in a saturated model of the admissible companion. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe uG uI uH w
variable {G : Type uG} {I : Type uI} {H : I → Type uH} {M : Mesh}
variable [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
variable [∀ j, Group (H j)] [∀ j, MetricSpace (H j)]
variable [∀ j, IsIsometricSMul (H j) (H j)] [∀ j, IsIsometricSMul (H j)ᵐᵒᵖ (H j)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {V P : Type (max uG uI uH w)} [LinearOrder V] [Nonempty V] [LinearOrder P]
variable {f : Functions V} {U : Many V H} {t : V → G}
variable {d : Functions P} {A : Many P H} {o : P → G}

theorem saturated_diagram_amalgam
    (hc : ∀ j, Continuous (π j))
    (qe : QuantifierElimination.{0,max uG uI uH,max uG uI uH w,0}
      (admissibleCompanionIn.{uG,uI,uH,w} g π))
    (m : Diagram g π whole f U t) (p : Diagram g π whole d A o)
    {κ : Cardinal.{max uG uI uH w}} (small : Cardinal.mk P < κ)
    (model : @Theory.Model _ V (diagramStructure g π f U t)
      (admissibleCompanionIn.{uG,uI,uH,w} g π))
    (sat : @TupleSaturated (diagramLanguage g π) V (diagramStructure g π f U t) κ)
    {X : P → Prop} (e : {x // old X x} ↪ V) (closed : Keeps X d)
    (funcs : ∀ n k (x : {x // old X x}),
      f n k (e x) = e ⟨d n k x.val,closed n k x.val x.property⟩)
    (pairs : ∀ (x y : {x // old X x}), code A o x.val y.val = code U t (e x) (e y)) :
    ∃ j : @Language.Embedding (diagramLanguage g π) P V
      (diagramStructure g π d A o) (diagramStructure g π f U t),
      ∀ (x : P) (hx : old X x), j x = e ⟨x,hx⟩ := by
  let N := Adjoined (W := V) X
  let ordN : LinearOrder N := WellOrderingRel.isWellOrder.linearOrder
  let := ordN
  obtain ⟨F,C,z,good,fl,fr,cl,cr,overlap⟩ := closed_amalgam m p e closed funcs pairs
  let l : V ↪ N := targetInclusion X
  let r : P ↪ N := witnessInclusion X e
  let sV := diagramStructure g π f U t
  let sP := diagramStructure g π d A o
  let sN := diagramStructure g π F C z
  let := sV
  let := sP
  let := sN
  let := model
  let : Nonempty N := ⟨l (Classical.choice ‹Nonempty V›)⟩
  have hm := (admissibleTheory_iff.{uG,uI,uH,w} g π hc N).mpr ⟨ordN,F,C,z,good,rfl⟩
  let bundle : (admissibleTheory.{uG,uI,uH,w} g π).ModelType.{0,max uG uI uH,max uG uI uH w} :=
    {Carrier := N,struc := sN,is_model := hm}
  let j : P ↪[diagramLanguage g π] bundle :=
    diagramEmbedding r F C z (fun n k x => (fr n k x).symm) cr
  let i : V ↪[diagramLanguage g π] bundle :=
    diagramEmbedding l F C z (fun n k x => (fl n k x).symm) cl
  let S : Set V := Set.range e
  have smallS : Cardinal.mk S < κ := ((Cardinal.mk_range_le (f := e)).trans
    (Cardinal.mk_le_of_injective (f := Subtype.val) Subtype.val_injective)).trans_lt small
  obtain ⟨j',align⟩ := saturated_universal_extension qe sat bundle i j S smallS small
  refine ⟨j',fun x hx => ?_⟩
  exact align x ⟨e ⟨x,hx⟩,Set.mem_range_self _⟩ (witnessMap_old X e x hx)

end CompactLascar
