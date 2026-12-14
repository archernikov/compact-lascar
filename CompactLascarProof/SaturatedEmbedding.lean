module

public import CompactLascarProof.Statement
public import CompactLascarProof.AtomicTupleEmbedding
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.SetTheory.Cardinal.Basic

@[expose] public section


/-! Realization of small tuple types gives embeddings of small
substructures over the named parameters. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe w
variable {L : Language} {V : Type w} [L.Structure V]

theorem embedding_from_tupleSaturated
    {κ : Cardinal.{w}} (sat : TupleSaturated L V κ)
    {W P : Type w} [L.Structure W] [L.Structure P]
    (e : V ↪ₑ[L] W) (j : P ↪[L] W) (A : Set V) (smallA : Cardinal.mk A < κ)
    (smallP : Cardinal.mk P < κ) :
    ∃ f : P ↪[L] V, ∀ x : P, ∀ y : A, j x = e y.val → f x = y.val := by
  obtain ⟨a,eq⟩ := sat W e A smallA P smallP j
  have atomic (φ : L.Formula P) (hq : QuantifierFree φ) : φ.Realize a ↔ φ.Realize id := by
    let inc := L.lhomWithConstants A
    have link := eq (inc.onFormula φ)
    rw [inc.realize_onFormula,inc.realize_onFormula] at link
    have h := embedding_realize_qf j hq id (default : Fin 0 → P)
    rw [show ⇑j ∘ (default : Fin 0 → P) = (default : Fin 0 → W) from Subsingleton.elim _ _] at h
    exact link.trans h
  refine ⟨atomicTupleEmbedding a atomic,?_⟩
  intro x y h
  let φ : L[[A]].Formula P := (Term.var x).equal ((L.con y).term)
  have hy : φ.Realize (show P → e.toEmbedding.withConstants A from j) := by
    rw [Formula.realize_equal,Term.realize_var,Term.realize_constants]
    exact h
  have z := (eq φ).mpr hy
  rw [Formula.realize_equal,Term.realize_var,Term.realize_constants,coe_con] at z
  exact z

end CompactLascar
