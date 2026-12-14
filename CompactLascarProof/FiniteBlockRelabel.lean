module

public import CompactLascarProof.QuantifierElimination

@[expose] public section


/-! The finite block-elimination theorem may be stated with arities
Fin k and used for any finite set of free variables. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe u v w a b
variable {L : Language.{u,v}} {T : L.Theory}

theorem QuantifierFree.relabelEquiv {α : Type a} {β : Type b} {n : ℕ}
    {φ : L.BoundedFormula α n} (h : QuantifierFree φ) (e : α ≃ β) :
    QuantifierFree (BoundedFormula.relabelEquiv e φ) := by
  induction φ with
  | falsum => exact trivial
  | equal => exact trivial
  | rel => exact trivial
  | imp p q ihp ihq => exact ⟨ihp h.1,ihq h.2⟩
  | all => exact False.elim h

theorem blockElim_of_fin (h : ∀ (k n : ℕ) (φ : L.BoundedFormula (Fin k) n),
    QuantifierFree φ → ∃ θ : L.Formula (Fin k), QuantifierFree θ ∧
      ∀ (V : Type w) [L.Structure V] [Nonempty V] [V ⊨ T] (a : Fin k → V),
        θ.Realize a ↔ ∃ b, φ.Realize a b) :
    FiniteBlockElimination.{u,v,w,a} T := by
  intro α finite n φ hφ
  obtain ⟨k,⟨e⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨θ,hθ,eq⟩ := h k n (BoundedFormula.relabelEquiv e φ) (hφ.relabelEquiv e)
  refine ⟨BoundedFormula.relabelEquiv e.symm θ,hθ.relabelEquiv e.symm,?_⟩
  intro V struct nonempty model a
  change (BoundedFormula.relabelEquiv e.symm θ).Realize a (default : Fin 0 → V) ↔ _
  rw [BoundedFormula.realize_relabelEquiv]
  exact (eq V (a ∘ e.symm)).trans (exists_congr fun b => by
    rw [BoundedFormula.realize_relabelEquiv]
    have he : (a ∘ e.symm) ∘ e = a := funext fun x => congrArg a (e.symm_apply_apply x)
    rw [he])

end CompactLascar
