module

public import CompactLascarProof.UniversalForbid

@[expose] public section


/-! Axioms for existential closure from local sufficient conditions. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe u v w
variable {L : Language.{u,v}} {α : Type*}

def universalClosure (φ : L.Formula α) : L.Sentence := forbidCondition φ.not

theorem universalClosure_realize (φ : L.Formula α) (V : Type*) [L.Structure V] [Nonempty V] :
    V ⊨ universalClosure φ ↔ ∀ a : α → V, φ.Realize a := by
  simp [universalClosure,forbidCondition_realize,Language.Formula.realize_not]

def canRealizeInExtension (T : L.Theory) {V : Type (max u v w)} [L.Structure V]
    {k n : ℕ} (φ : L.BoundedFormula (Fin k) n) (a : Fin k → V) : Prop :=
  ∃ (W : Type (max u v w)) (s : L.Structure W) (_ : Nonempty W)
    (_ : @Language.Theory.Model L W s T)
    (e : @Language.Embedding L V W inferInstance s) (b : Fin n → W),
    letI := s
    φ.Realize (e.toEmbedding ∘ a) b

def sufficientCondition (T : L.Theory) {k n : ℕ} (θ : L.Formula (Fin k))
    (φ : L.BoundedFormula (Fin k) n) : Prop :=
  QuantifierFree θ ∧ ∀ (V : Type (max u v w)) [L.Structure V] [Nonempty V] [V ⊨ T]
    (a : Fin k → V), θ.Realize a → canRealizeInExtension T φ a

def ECAxioms (T : L.Theory) : L.Theory :=
  T ∪ {σ | ∃ (k n : ℕ) (θ : L.Formula (Fin k)) (φ : L.BoundedFormula (Fin k) n),
    QuantifierFree φ ∧ sufficientCondition.{u,v,w} T θ φ ∧
      σ = universalClosure (θ.imp φ.exs)}

def existentiallyClosed (T : L.Theory) (V : Type (max u v w)) [L.Structure V] : Prop :=
  ∀ (k n : ℕ) (φ : L.BoundedFormula (Fin k) n), QuantifierFree φ →
    ∀ a : Fin k → V, canRealizeInExtension T φ a → ∃ b, φ.Realize a b

theorem ec_models_axioms {T : L.Theory} {V : Type (max u v w)}
    [L.Structure V] [Nonempty V] [V ⊨ T] (ec : existentiallyClosed T V) :
    V ⊨ ECAxioms.{u,v,w} T := by
  apply (ECAxioms.{u,v,w} T).model_iff.mpr
  intro σ hσ
  rcases hσ with h | h
  · exact T.realize_sentence_of_mem h
  · obtain ⟨k,n,θ,φ,hq,hs,rfl⟩ := h
    apply (universalClosure_realize _ V).mpr
    intro a
    rw [Formula.realize_imp,BoundedFormula.realize_exs]
    exact fun h => ec k n φ hq a (hs.2 V a h)

theorem axioms_ec {T : L.Theory} {V : Type (max u v w)} [L.Structure V] [Nonempty V]
    [V ⊨ ECAxioms.{u,v,w} T]
    (hasCondition : ∀ (k n : ℕ) (φ : L.BoundedFormula (Fin k) n), QuantifierFree φ →
      ∀ a : Fin k → V, canRealizeInExtension T φ a →
        ∃ θ, sufficientCondition.{u,v,w} T θ φ ∧ θ.Realize a) :
    existentiallyClosed T V := by
  intro k n φ hq a he
  obtain ⟨θ,hθ,yes⟩ := hasCondition k n φ hq a he
  have hσ : universalClosure (θ.imp φ.exs) ∈ ECAxioms.{u,v,w} T :=
    .inr ⟨k,n,θ,φ,hq,hθ,rfl⟩
  have all := (universalClosure_realize _ V).mp ((ECAxioms.{u,v,w} T).realize_sentence_of_mem hσ) a
  exact BoundedFormula.realize_exs.mp (Formula.realize_imp.mp all yes)

end CompactLascar
