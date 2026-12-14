module

public import CompactLascarProof.ExistentialAxioms
public import CompactLascarProof.CompactFormulaCover

@[expose] public section


/-! Sufficient conditions give elimination of existential blocks
in models of the existential closure axioms. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe u v w
variable {L : Language.{u,v}}

theorem ec_eliminate_block (T : L.Theory)
    {k n : ℕ} (φ : L.BoundedFormula (Fin k) n) (hq : QuantifierFree φ)
    (localCover : ∀ (V : Type (max u v)) [L.Structure V] [Nonempty V]
      [V ⊨ ECAxioms.{u,v,w} T] (a : Fin k → V),
        (∃ b, φ.Realize a b) → ∃ θ, sufficientCondition.{u,v,w} T θ φ ∧ θ.Realize a) :
    ∃ θ : L.Formula (Fin k), QuantifierFree θ ∧
      ∀ (V : Type (max u v w)) [L.Structure V] [Nonempty V] [V ⊨ ECAxioms.{u,v,w} T]
        (a : Fin k → V), θ.Realize a ↔ ∃ b, φ.Realize a b := by
  let S : Set (L.Formula (Fin k)) := {θ | sufficientCondition.{u,v,w} T θ φ}
  obtain ⟨θ,hθ,eq⟩ := quantifierFree_of_local_conditions (ECAxioms.{u,v,w} T) φ.exs S
    (fun _ h => h.1)
    (fun V _ _ _ a h => localCover V a (BoundedFormula.realize_exs.mp h))
    (by
      intro V struc hn model a ψ hψ yes
      have hσ : universalClosure (ψ.imp φ.exs) ∈ ECAxioms.{u,v,w} T :=
        .inr ⟨k,n,ψ,φ,hq,hψ,rfl⟩
      exact Formula.realize_imp.mp ((universalClosure_realize _ V).mp
        ((ECAxioms.{u,v,w} T).realize_sentence_of_mem hσ) a) yes)
  refine ⟨θ,hθ,?_⟩
  intro V struc hn models a
  exact (eq V a).trans BoundedFormula.realize_exs

end CompactLascar
