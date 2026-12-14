module

public import CompactLascarProof.ECElimination

@[expose] public section


/-! Conditions found in a larger model universe can be used in the
compactness argument for elimination. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe u v w
variable {L : Language.{u,v}}

theorem ec_eliminate_block_large_cover (T : L.Theory)
    {k n : ℕ} (φ : L.BoundedFormula (Fin k) n) (hq : QuantifierFree φ)
    (localCover : ∀ (V : Type (max u v w)) [L.Structure V] [Nonempty V]
      [V ⊨ ECAxioms.{u,v,w} T] (a : Fin k → V),
        (∃ b, φ.Realize a b) → ∃ θ, sufficientCondition.{u,v,w} T θ φ ∧ θ.Realize a) :
    ∃ θ : L.Formula (Fin k), QuantifierFree θ ∧
      ∀ (V : Type (max u v w)) [L.Structure V] [Nonempty V] [V ⊨ ECAxioms.{u,v,w} T]
        (a : Fin k → V), θ.Realize a ↔ ∃ b, φ.Realize a b := by
  apply ec_eliminate_block T φ hq
  intro V s hn model a yes
  let e : V ≃ ULift.{w} V := Equiv.ulift.symm
  let := e.inducedStructure (L := L)
  let : Nonempty (ULift.{w} V) := e.symm.nonempty
  let f : V ≃[L] ULift.{w} V := e.inducedStructureEquiv
  let : ULift.{w} V ⊨ ECAxioms.{u,v,w} T :=
    StrongHomClass.theory_model f
  obtain ⟨b,hb⟩ := yes
  have hy : φ.Realize (f ∘ a) (f ∘ b) := (StrongHomClass.realize_boundedFormula f φ).mpr hb
  obtain ⟨θ,hθ,ht⟩ := localCover (ULift.{w} V) (f ∘ a) ⟨f ∘ b,hy⟩
  exact ⟨θ,hθ,(StrongHomClass.realize_formula f θ).mp ht⟩

end CompactLascar
