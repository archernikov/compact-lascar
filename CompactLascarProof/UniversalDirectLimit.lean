module

public import CompactLascarProof.FormulaSubtype
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.DirectLimit

@[expose] public section


/-! A chain of models of a universal theory has a direct limit model.
Finite tuples are supported by a common stage. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

variable {L : Language} {α : Type*}
variable {G : ℕ → Type*} [∀ i, L.Structure (G i)]
variable (f : ∀ i j, i ≤ j → G i ↪[L] G j)
variable [DirectedSystem G fun i j h => f i j h]

theorem quantifierFree_of_isQF {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsQF) :
    QuantifierFree φ := by
  induction h with
  | falsum => exact trivial
  | of_isAtomic ha => cases ha <;> exact trivial
  | imp _ _ hp hq => exact ⟨hp,hq⟩

theorem universal_directLimit_realize {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsUniversal)
    (valid : ∀ i (a : α → G i) (b : Fin n → G i), φ.Realize a b) :
    ∀ i (a : α → G i) (b : Fin n → G i),
      φ.Realize (DirectLimit.of L ℕ G f i ∘ a) (DirectLimit.of L ℕ G f i ∘ b) := by
  induction h with
  | of_isQF hq =>
    intro i a b
    exact (embedding_realize_qf _ (quantifierFree_of_isQF hq) a b).mpr (valid i a b)
  | @all n ψ hψ ih =>
    intro i a b x
    obtain ⟨j,y,rfl⟩ := DirectLimit.exists_of (L := L) (f := f) x
    let k := max i j
    let fi := f i k (le_max_left _ _)
    let fj := f j k (le_max_right _ _)
    have subValid (s : ℕ) (a' : α → G s) (b' : Fin (n+1) → G s) : ψ.Realize a' b' := by
      have hall := valid s a' (Fin.init b')
      simpa only [Fin.snoc_init_self] using hall (b' (Fin.last n))
    have h0 := ih subValid k (fi ∘ a) (Fin.snoc (fi ∘ b) (fj y))
    have ha : DirectLimit.of L ℕ G f k ∘ (fi ∘ a) = DirectLimit.of L ℕ G f i ∘ a := by
      funext x
      exact DirectLimit.of_f
    have hb : DirectLimit.of L ℕ G f k ∘ Fin.snoc (fi ∘ b) (fj y) =
        Fin.snoc (DirectLimit.of L ℕ G f i ∘ b) (DirectLimit.of L ℕ G f j y) := by
      funext l
      refine Fin.lastCases ?_ (fun x => ?_) l
      · simpa only [Function.comp_apply,Fin.snoc_last] using
          (DirectLimit.of_f (L := L) (f := f) (hij := le_max_right i j) (x := y))
      · simpa only [Function.comp_apply,Fin.snoc_castSucc] using
          (DirectLimit.of_f (L := L) (f := f) (hij := le_max_left i j) (x := b x))
    exact ha ▸ hb ▸ h0

theorem universal_directLimit_model (T : L.Theory) [T.IsUniversal] [∀ i, G i ⊨ T] :
    Language.DirectLimit G f ⊨ T := by
  refine T.model_iff.mpr ?_
  intro φ hφ
  have each (i : ℕ) (a : Empty → G i) (b : Fin 0 → G i) :
      @Language.BoundedFormula.Realize L (G i) _ Empty 0 φ a b := by
    rw [show a = default from Subsingleton.elim _ _,
        show b = default from Subsingleton.elim _ _]
    exact T.realize_sentence_of_mem (M := G i) hφ
  have h := universal_directLimit_realize f (Theory.IsUniversal.isUniversal_of_mem hφ)
    each 0 default default
  have he₁ : (DirectLimit.of L ℕ G f 0 ∘ (default : Empty → G 0)) = default :=
    Subsingleton.elim _ _
  have he₂ : (DirectLimit.of L ℕ G f 0 ∘ (default : Fin 0 → G 0)) = default :=
    Subsingleton.elim _ _
  rw [he₁,he₂] at h
  exact h

end CompactLascar
