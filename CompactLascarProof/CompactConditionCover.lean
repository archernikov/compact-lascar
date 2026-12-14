module

public import Mathlib.ModelTheory.Satisfiability

@[expose] public section


/-! Compactness turns a cover by sufficient conditions into a finite
cover. This is stated for sentences, so it also applies in the language
with constants naming a parameter tuple. -/
noncomputable section
open scoped Classical FirstOrder
namespace CompactLascar

universe u v w
variable {L : FirstOrder.Language.{u,v}}

theorem finite_sentence_cover (T : L.Theory) (φ : L.Sentence) (S : Set L.Sentence)
    (cover : ∀ M : FirstOrder.Language.Theory.ModelType.{u,v,max u v} T,
      M ⊨ φ → ∃ ψ ∈ S, M ⊨ ψ) :
    ∃ s : Finset L.Sentence, (↑s : Set L.Sentence) ⊆ S ∧
      ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T],
        M ⊨ φ → ∃ ψ ∈ s, M ⊨ ψ := by
  let R := T ∪ ({φ} ∪ FirstOrder.Language.Formula.not '' S)
  have bad : ¬ R.IsSatisfiable := by
    intro h
    let M := h.some
    have mR := M.is_model
    have mT : M ⊨ T := T.model_iff.mpr
      (fun ψ hψ => R.model_iff.mp mR ψ (.inl hψ))
    let MT : FirstOrder.Language.Theory.ModelType T := ⟨M⟩
    obtain ⟨ψ,hψ,yes⟩ := cover MT (R.model_iff.mp mR φ (.inr (.inl rfl)))
    have no := R.model_iff.mp mR ψ.not (.inr (.inr ⟨ψ,hψ,rfl⟩))
    exact ((FirstOrder.Language.Sentence.realize_not M).mp no) yes
  have nf : ¬ R.IsFinitelySatisfiable := fun h =>
    bad (FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr h)
  unfold FirstOrder.Language.Theory.IsFinitelySatisfiable at nf
  push Not at nf
  obtain ⟨p, hp, unsat⟩ := nf
  let q := p.filter fun ψ => ψ ∈ FirstOrder.Language.Formula.not '' S
  have pre (ψ : q) : ∃ χ ∈ S, χ.not = ψ.val := (Finset.mem_filter.mp ψ.property).2
  choose pick pickS pickEq using pre
  let s : Finset L.Sentence := Finset.univ.image pick
  refine ⟨s,?_,?_⟩
  · intro ψ hψ
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hψ
    exact pickS i
  · intro M struct inhabited model yes
    by_contra no
    let P : L.Theory := ↑p
    have mP : M ⊨ P := P.model_iff.mpr (by
      intro ψ hψ
      rcases hp hψ with hT | hφ | hS
      · exact T.model_iff.mp model ψ hT
      · obtain rfl := hφ
        exact yes
      · let i : q := ⟨ψ, Finset.mem_filter.mpr ⟨hψ,hS⟩⟩
        have hn : ¬ M ⊨ pick i := fun h => no ⟨pick i,Finset.mem_image_of_mem _ (Finset.mem_univ _),h⟩
        rw [← show (pick i).not = ψ from pickEq i]
        exact (FirstOrder.Language.Sentence.realize_not M).mpr hn)
    let := mP
    exact unsat (FirstOrder.Language.Theory.Model.isSatisfiable M)

end CompactLascar
