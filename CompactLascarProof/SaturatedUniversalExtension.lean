module

public import CompactLascarProof.SaturatedEmbedding
public import CompactLascarProof.ModelCompletionCore

@[expose] public section


/-! A saturated model with quantifier elimination absorbs small pieces
of universal-theory extensions over small parameter sets. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe u v w
variable {L : Language.{u,v}} {T : L.Theory} [T.IsUniversal]
variable {V : Type (max u v w)} [L.Structure V] [Nonempty V] [V ⊨ ECAxioms.{u,v,w} T]

theorem saturated_universal_extension
    (qe : QuantifierElimination.{u,v,max u v w,0} (ECAxioms.{u,v,w} T))
    {κ : Cardinal.{max u v w}} (sat : TupleSaturated L V κ)
    (N : T.ModelType.{u,v,max u v w}) (e : V ↪[L] N)
    {P : Type (max u v w)} [L.Structure P] (j : P ↪[L] N)
    (A : Set V) (smallA : Cardinal.mk A < κ) (smallP : Cardinal.mk P < κ) :
    ∃ f : P ↪[L] V, ∀ x : P, ∀ y : A, j x = e y.val → f x = y.val := by
  obtain ⟨W,⟨emb⟩⟩ := model_embeds_ec_axioms.{u,v,w} N
  let em : V ↪ₑ[L] W := elementary_of_quantifierElimination qe (emb.comp e)
  obtain ⟨h,agrees⟩ := embedding_from_tupleSaturated sat em (emb.comp j) A smallA smallP
  exact ⟨h,fun x y he => agrees x y (congrArg emb he)⟩

end CompactLascar
