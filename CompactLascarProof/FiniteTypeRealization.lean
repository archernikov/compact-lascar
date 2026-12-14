module

public import CompactLascarProof.SimultaneousTypes
public import Mathlib.ModelTheory.ElementaryMaps

@[expose] public section


/-! A tuple in an elementary extension defines a partial type
whose finite fragments are realized in the original structure. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

variable {L : Language} {V W α : Type*} [L.Structure V] [L.Structure W] [Nonempty V]

def formulaConjunction : List (L.Formula α) → L.Formula α
  | [] => ⊤
  | φ :: rest => φ ⊓ formulaConjunction rest

omit [Nonempty V] in
theorem realize_formulaConjunction (s : List (L.Formula α)) (a : α → V) :
    (formulaConjunction s).Realize a ↔ ∀ φ ∈ s, (φ : L.Formula α).Realize a := by
  induction s with
  | nil => simp [formulaConjunction]
  | cons φ s ih => simp [formulaConjunction,Formula.realize_inf,ih]

theorem exists_realize_formula_iff_exClosure (φ : L.Formula α) :
    (∃ a : α → V, φ.Realize a) ↔ V ⊨ φ.exClosure := by
  refine Iff.trans ?_ Formula.exists_realize_equivSentence_iff_realize_exClosure
  exact exists_congr fun a => by
    let := constantsOn.structure a
    exact (Formula.realize_equivSentence V φ).symm

theorem elementary_finiteType
    (e : V ↪ₑ[L] W) (A : Set V) (s : Finset (L[[A]].Formula α))
    (b : α → W) (yes : ∀ φ ∈ s, (φ : L[[A]].Formula α).Realize
      (show α → e.toEmbedding.withConstants A from b)) :
    ∃ a : α → V, ∀ φ ∈ s, (φ : L[[A]].Formula α).Realize a := by
  let P := e.toEmbedding.withConstants A
  let : Nonempty P := ⟨e (Classical.choice ‹Nonempty V›)⟩
  let f := e.liftWithConstants A
  let φ := formulaConjunction s.toList
  have h : P ⊨ φ.exClosure :=
    (exists_realize_formula_iff_exClosure φ).mp ⟨b,
      (realize_formulaConjunction s.toList (show α → P from b)).mpr
        (fun ψ hψ => yes ψ (Finset.mem_toList.mp hψ))⟩
  obtain ⟨a,ha⟩ := (exists_realize_formula_iff_exClosure φ).mpr ((f.map_sentence _).mpr h)
  exact ⟨a,fun ψ hψ => (realize_formulaConjunction s.toList a).mp ha ψ (Finset.mem_toList.mpr hψ)⟩

end CompactLascar
