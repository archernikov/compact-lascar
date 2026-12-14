module

public import CompactLascarProof.AdmissibleTheory
public import CompactLascarProof.AdjoinDiagram

@[expose] public section


/-! Disjointly join two admissible models over the empty substructure. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe uG uI uH w
variable {G : Type uG} {I : Type uI} {H : I → Type uH} {M : Mesh}
variable [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]
variable {g : FamilyNets M H} {π : Maps G H}

theorem admissible_joint_embedding (hc : ∀ i, Continuous (π i))
    (V W : (admissibleTheory.{uG,uI,uH,w} g π).ModelType.{0,max uG uI uH,max uG uI uH w}) :
    ∃ N : (admissibleTheory.{uG,uI,uH,w} g π).ModelType.{0,max uG uI uH,max uG uI uH w},
      Nonempty (V ↪[diagramLanguage g π] N) ∧ Nonempty (W ↪[diagramLanguage g π] N) := by
  let L := diagramLanguage g π
  obtain ⟨vo,f,U,t,v,ve⟩ := (admissibleTheory_iff.{uG,uI,uH,w} g π hc V).mp V.is_model
  obtain ⟨wo,d,A,o,w,we⟩ := (admissibleTheory_iff.{uG,uI,uH,w} g π hc W).mp W.is_model
  let := vo
  let := wo
  let X : W → Prop := fun _ => True
  let J := Adjoined (W := V.Carrier) X
  let jo : LinearOrder J := WellOrderingRel.isWellOrder.linearOrder
  let := jo
  let e : {x // old X x} ↪ V := ⟨fun x => (x.property trivial).elim,
    fun x _ _ => (x.property trivial).elim⟩
  obtain ⟨F,C,q,m,hf,hl,hr,tl,tr,_,hfr⟩ := adjoinDiagram v w e
    (fun _ _ _ h => (h trivial).elim)
    (fun _ _ _ _ h _ => (h trivial).elim)
    (fun _ h => (h trivial).elim)
  let l : V.Carrier ↪ J := targetInclusion X
  let r : W.Carrier ↪ J := witnessInclusion X e
  let js := diagramStructure g π F C q
  let := js
  let : Nonempty J := ⟨l (Classical.choice V.nonempty')⟩
  have jm : J ⊨ admissibleTheory.{uG,uI,uH,w} g π :=
    (admissibleTheory_iff.{uG,uI,uH,w} g π hc J).mpr ⟨jo,F,C,q,m,rfl⟩
  let N : (admissibleTheory.{uG,uI,uH,w} g π).ModelType.{0,max uG uI uH,max uG uI uH w} :=
    { Carrier := J, struc := js, is_model := jm }
  refine ⟨N,?_,?_⟩
  · have he := diagramEmbedding (g := g) (π := π) (f := f) (U := U) (t := t)
      l F C q (fun n k x => (hf n k x).symm)
      (fun x y => Prod.ext (funext fun i => funext fun n => hl i n x y)
        (congrArg₂ (fun a b => a⁻¹ * b) (tl x) (tl y)))
    refine ⟨?_⟩
    change @Language.Embedding L V J V.struc js
    have eq : V.struc = diagramStructure g π f U t := ve
    exact Eq.mpr (congrArg (fun s => @Language.Embedding L V J s js) eq) he
  · have he := diagramEmbedding (g := g) (π := π) (f := d) (U := A) (t := o)
      r F C q (fun n k x => (hfr n k x trivial).symm)
      (fun x y => Prod.ext (funext fun i => funext fun n => hr i n x y)
        (congrArg₂ (fun a b => a⁻¹ * b) (tr x) (tr y)))
    refine ⟨?_⟩
    change @Language.Embedding L W J W.struc js
    have eq : W.struc = diagramStructure g π d A o := we
    exact Eq.mpr (congrArg (fun s => @Language.Embedding L W J s js) eq) he

end CompactLascar
