module

public import CompactLascarProof.AdmissibleCompletionIn
public import CompactLascarProof.SaturatedUniversalExtension
public import CompactLascarProof.TranslationSurjective

@[expose] public section


/-! Every sufficiently saturated admissible companion has singleton
substructures, obtained by absorbing a singleton diagram. -/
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
variable {V : Type (max uG uI uH w)} [Nonempty V]
variable {f : Functions V} {U : Many V H} {t : V → G}

theorem saturated_hasSingleton (hc : ∀ j, Continuous (π j))
    (qe : QuantifierElimination.{0,max uG uI uH,max uG uI uH w,0}
      (admissibleCompanionIn.{uG,uI,uH,w} g π))
    {κ : Cardinal.{max uG uI uH w}} (large : Cardinal.aleph0 ≤ κ)
    (model : @Theory.Model _ V (diagramStructure g π f U t)
      (admissibleCompanionIn.{uG,uI,uH,w} g π))
    (sat : @TupleSaturated (diagramLanguage g π) V (diagramStructure g π f U t) κ) :
    ∃ a : V, singletonClosed f a := by
  let P := PUnit.{max uG uI uH w + 1}
  let ordP : LinearOrder P := WellOrderingRel.isWellOrder.linearOrder
  let := ordP
  let pS := diagramStructure g π (fun _ _ (x : P) => x) (fun _ _ _ _ => 1) (fun _ => 1)
  let := pS
  let := diagramStructure g π f U t
  let := model
  let T := admissibleTheory.{uG,uI,uH,w} g π
  have hmP : P ⊨ T := (admissibleTheory_iff.{uG,uI,uH,w} g π hc P).mpr
    ⟨ordP,_,_,_,constant_diagram (g := g) (π := π) P,rfl⟩
  have hmV : V ⊨ T := Theory.Model.mono model Set.subset_union_left
  let P₀ : T.ModelType.{0,max uG uI uH,max uG uI uH w} :=
    {Carrier := P,struc := pS,is_model := hmP}
  let V₀ : T.ModelType.{0,max uG uI uH,max uG uI uH w} :=
    {Carrier := V,is_model := hmV}
  obtain ⟨N,⟨i⟩,⟨j⟩⟩ := admissible_joint_embedding.{uG,uI,uH,w} hc V₀ P₀
  have emptySmall : Cardinal.mk (∅ : Set V) < κ :=
    (Cardinal.lt_aleph0_iff_set_finite.mpr Set.finite_empty).trans_le large
  have oneSmall : Cardinal.mk P < κ := (Cardinal.lt_aleph0_of_finite P).trans_le large
  obtain ⟨e,_⟩ := saturated_universal_extension qe sat N i j ∅ emptySmall oneSmall
  refine ⟨e PUnit.unit,?_⟩
  intro n k
  exact (e.map_fun' (n := 1) (show (diagramLanguage g π).Functions 1 from ⟨n,k⟩)
    (fun _ => PUnit.unit)).symm

end CompactLascar
