module

public import CompactLascarProof.ECChain
public import CompactLascarProof.QuantifierElimination

@[expose] public section


/-! Completeness of the existential closure theory follows from
joint embedding and quantifier elimination. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe u v w
variable {L : Language.{u,v}} {T : L.Theory}

theorem subset_ecAxioms : T ⊆ ECAxioms.{u,v,0} T := Set.subset_union_left

theorem complete_ecAxioms [T.IsUniversal] (sat : T.IsSatisfiable)
    (joint : ∀ V W : T.ModelType.{u,v,max u v},
      ∃ N : T.ModelType.{u,v,max u v}, Nonempty (V ↪[L] N) ∧ Nonempty (W ↪[L] N))
    (qe : QuantifierElimination.{u,v,max u v,0} (ECAxioms.{u,v,0} T)) :
    (ECAxioms.{u,v,0} T).IsComplete := by
  apply Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr
  constructor
  · obtain ⟨W,_⟩ := model_embeds_ec_axioms.{u,v,0} sat.some
    exact ⟨W⟩
  · intro V W
    let vT := Theory.Model.mono V.is_model (subset_ecAxioms (T := T))
    let wT := Theory.Model.mono W.is_model (subset_ecAxioms (T := T))
    let V' : T.ModelType.{u,v,max u v} := { Carrier := V, is_model := vT }
    let W' : T.ModelType.{u,v,max u v} := { Carrier := W, is_model := wT }
    obtain ⟨N,⟨f⟩,⟨g⟩⟩ := joint V' W'
    obtain ⟨P,⟨e⟩⟩ := model_embeds_ec_axioms.{u,v,0} N
    have vf : V ↪[L] P := e.comp f
    have wg : W ↪[L] P := e.comp g
    exact (elementary_of_quantifierElimination qe vf).elementarilyEquivalent.trans
      (elementary_of_quantifierElimination qe wg).elementarilyEquivalent.symm

theorem complete_ecAxioms_in [T.IsUniversal] (sat : T.IsSatisfiable)
    (joint : ∀ V W : T.ModelType.{u,v,max u v w},
      ∃ N : T.ModelType.{u,v,max u v w}, Nonempty (V ↪[L] N) ∧ Nonempty (W ↪[L] N))
    (qe : QuantifierElimination.{u,v,max u v w,0} (ECAxioms.{u,v,w} T)) :
    (ECAxioms.{u,v,w} T).IsComplete := by
  apply Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr
  constructor
  · obtain ⟨W,_⟩ := model_embeds_ec_axioms.{u,v,w} (sat.some.ulift)
    let := W.is_model
    exact Theory.Model.isSatisfiable W
  · intro V₀ W₀
    let V := V₀.ulift
    let W := W₀.ulift
    let vT := Theory.Model.mono V.is_model Set.subset_union_left
    let wT := Theory.Model.mono W.is_model Set.subset_union_left
    let V' : T.ModelType.{u,v,max u v w} := { Carrier := V, is_model := vT }
    let W' : T.ModelType.{u,v,max u v w} := { Carrier := W, is_model := wT }
    obtain ⟨N,⟨f⟩,⟨g⟩⟩ := joint V' W'
    obtain ⟨P,⟨e⟩⟩ := model_embeds_ec_axioms.{u,v,w} N
    have vf : V ↪[L] P := e.comp f
    have wg : W ↪[L] P := e.comp g
    let ve : V₀ ≃[L] V := Equiv.ulift.symm.inducedStructureEquiv
    let we : W₀ ≃[L] W := Equiv.ulift.symm.inducedStructureEquiv
    exact ve.toElementaryEmbedding.elementarilyEquivalent.trans
      ((elementary_of_quantifierElimination qe vf).elementarilyEquivalent.trans
        ((elementary_of_quantifierElimination qe wg).elementarilyEquivalent.symm.trans
          we.toElementaryEmbedding.elementarilyEquivalent.symm))

end CompactLascar
