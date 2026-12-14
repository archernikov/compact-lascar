module

public import CompactLascarProof.ParameterCondition
public import Mathlib.ModelTheory.Complexity

@[expose] public section


/-! Every omitted quantifier-free condition yields a syntactically
universal sentence forbidding that condition. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

variable {L : Language} {α : Type*}

theorem QuantifierFree.isQF {n : ℕ} {φ : L.BoundedFormula α n} (h : QuantifierFree φ) :
    φ.IsQF := by
  induction φ with
  | falsum => exact .falsum
  | equal s t => exact (.equal s t : (s.bdEqual t).IsAtomic).isQF
  | rel r ts => exact (.rel r ts : (r.boundedFormula ts).IsAtomic).isQF
  | imp p q ihp ihq => exact (ihp h.1).imp (ihq h.2)
  | all => exact False.elim h

theorem QuantifierFree.restrictVars {β : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (h : QuantifierFree φ) (f : φ.freeVarFinset → β) :
    QuantifierFree (φ.restrictFreeVar f) := by
  induction φ with
  | falsum => exact trivial
  | equal => exact trivial
  | rel => exact trivial
  | imp p q ihp ihq => exact ⟨ihp h.1 _,ihq h.2 _⟩
  | all => exact False.elim h

theorem universal_alls {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsUniversal) :
    φ.alls.IsUniversal := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (.all h)

/-- The universal closure of the negation, quantifying only free
variables that occur in the input formula. -/
def forbidCondition (φ : L.Formula α) : L.Sentence :=
  (Formula.relabel (Sum.inr : φ.freeVarFinset → Empty ⊕ φ.freeVarFinset)
    (φ.restrictFreeVar id).not).iAlls φ.freeVarFinset

theorem forbidCondition_universal {φ : L.Formula α} (h : QuantifierFree φ) :
    (forbidCondition φ).IsUniversal := by
  unfold forbidCondition Formula.iAlls
  apply universal_alls
  apply BoundedFormula.IsQF.isUniversal
  apply BoundedFormula.IsQF.relabel
  exact ((h.restrictVars id).negate.isQF).relabel _

theorem forbidCondition_realize (φ : L.Formula α) (V : Type*) [L.Structure V] [Nonempty V] :
    V ⊨ forbidCondition φ ↔ ∀ a : α → V, ¬ φ.Realize a := by
  unfold Language.Sentence.Realize
  unfold forbidCondition
  rw [Formula.realize_iAlls]
  simp only [Formula.realize_relabel, Function.comp_def, Sum.elim_inr, Formula.realize_not]
  constructor
  · intro h a yes
    have eq := BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
      (v := fun x => a x.val) (xs := fun x => Fin.elim0 x) a (fun _ => rfl)
    exact h (fun x => a x.val) (eq.mpr yes)
  · intro h a yes
    let v (i : α) : V := if hi : i ∈ φ.freeVarFinset then a ⟨i,hi⟩ else Classical.choice ‹Nonempty V›
    apply h v
    have eq := BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
      (v := a) (xs := fun x => Fin.elim0 x) v (fun i => by simp [v,i.property])
    exact eq.mp yes

end CompactLascar
