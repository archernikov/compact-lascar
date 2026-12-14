module

public import CompactLascarProof.CompactConditionCover
public import CompactLascarProof.ParameterCondition

@[expose] public section


/-! Apply sentence compactness with constants naming the free variables. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe u v w z
variable {L : Language.{u,v}} {α : Type w}

theorem finite_formula_cover (T : L.Theory) (φ : L.Formula α) (S : Set (L.Formula α))
    (cover : ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M] [M ⊨ T] (a : α → M),
      φ.Realize a → ∃ ψ ∈ S, ψ.Realize a) :
    ∃ s : Finset (L.Formula α), (↑s : Set (L.Formula α)) ⊆ S ∧
      ∀ (M : Type z) [L.Structure M] [Nonempty M] [M ⊨ T] (a : α → M),
        φ.Realize a → ∃ ψ ∈ s, ψ.Realize a := by
  let inc := L.lhomWithConstants α
  let Tc := inc.onTheory T
  let enc : L.Formula α ≃ L[[α]].Sentence := Formula.equivSentence
  have h : ∀ M : Tc.ModelType, M ⊨ enc φ → ∃ ψ ∈ enc '' S, M ⊨ ψ := by
    intro M hm
    let := inc.reduct M
    let mT : M ⊨ T := (inc.onTheory_model T).mp M.is_model
    let a (i : α) : M := L.con i
    obtain ⟨ψ,hψ,hy⟩ := cover M a ((Formula.realize_equivSentence M φ).mp hm)
    exact ⟨enc ψ,⟨ψ,hψ,rfl⟩,(Formula.realize_equivSentence M ψ).mpr hy⟩
  obtain ⟨s,hs,hfin⟩ := finite_sentence_cover Tc (enc φ) (enc '' S) h
  refine ⟨s.image enc.symm,?_ ,?_⟩
  · intro ψ hψ
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hψ
    obtain ⟨q,hq,rfl⟩ := hs hp
    simpa using hq
  · intro M inst nonempty model a hm
    let := constantsOn.structure a
    let := Language.withConstantsStructure (L := L) (M := M) (α := α)
    let hmT : M ⊨ Tc := (inc.onTheory_model T).mpr model
    have aφ : M ⊨ enc φ :=
      (Formula.realize_equivSentence_symm M (enc φ) a).mp (by simpa [enc] using hm)
    obtain ⟨p,hp,yes⟩ := hfin M aφ
    exact ⟨enc.symm p,Finset.mem_image_of_mem _ hp,
      (Formula.realize_equivSentence_symm M p a).mpr yes⟩

theorem QuantifierFree.disj {n : ℕ} {φ ψ : L.BoundedFormula α n}
    (h : QuantifierFree φ) (h' : QuantifierFree ψ) : QuantifierFree (φ ⊔ ψ) :=
  ⟨h.negate,h'⟩

def disjoinConditions : List (L.Formula α) → L.Formula α
  | [] => ⊥
  | q :: qs => q ⊔ disjoinConditions qs

theorem disjoinConditions_qf (qs : List (L.Formula α))
    (h : ∀ q ∈ qs, QuantifierFree q) : QuantifierFree (disjoinConditions qs) := by
  induction qs with
  | nil => exact trivial
  | cons q qs ih =>
    exact (h q List.mem_cons_self).disj (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem disjoinConditions_realize {M : Type z} [L.Structure M] (a : α → M)
    (qs : List (L.Formula α)) :
    (disjoinConditions qs).Realize a ↔ ∃ q ∈ qs, q.Realize a := by
  induction qs with
  | nil => simp [disjoinConditions]
  | cons q qs ih =>
    simp only [disjoinConditions,Formula.realize_sup,ih,List.mem_cons]
    constructor
    · rintro (hq | ⟨p,hp,hy⟩)
      · exact ⟨q,Or.inl rfl,hq⟩
      · exact ⟨p,Or.inr hp,hy⟩
    · rintro ⟨p,rfl | hp,hy⟩
      · exact .inl hy
      · exact .inr ⟨p,hp,hy⟩

/-- If a theory locally covers a formula by sufficient quantifier-free
conditions, it proves equivalence to a single quantifier-free formula. -/
theorem quantifierFree_of_local_conditions (T : L.Theory) (φ : L.Formula α)
    (S : Set (L.Formula α)) (qf : ∀ θ ∈ S, QuantifierFree θ)
    (cover : ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M] [M ⊨ T] (a : α → M),
      φ.Realize a → ∃ ψ ∈ S, ψ.Realize a)
    (enough : ∀ (M : Type z) [L.Structure M] [Nonempty M] [M ⊨ T] (a : α → M),
      ∀ ψ ∈ S, ψ.Realize a → φ.Realize a) :
    ∃ θ : L.Formula α, QuantifierFree θ ∧
      ∀ (M : Type z) [L.Structure M] [Nonempty M] [M ⊨ T] (a : α → M),
        θ.Realize a ↔ φ.Realize a := by
  obtain ⟨s,hs,hcov⟩ := finite_formula_cover T φ S cover
  refine ⟨disjoinConditions s.toList,
    disjoinConditions_qf _ (fun θ hθ => qf θ (hs (Finset.mem_toList.mp hθ))),?_⟩
  intro M struct nonempty model a
  rw [disjoinConditions_realize]
  constructor
  · rintro ⟨θ,hθ,hy⟩
    exact enough M a θ (hs (Finset.mem_toList.mp hθ)) hy
  · intro hp
    obtain ⟨θ,hθ,hy⟩ := hcov M a hp
    exact ⟨θ,Finset.mem_toList.mpr hθ,hy⟩

end CompactLascar
