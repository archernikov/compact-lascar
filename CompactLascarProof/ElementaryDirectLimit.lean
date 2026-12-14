module

public import CompactLascarProof.UniversalDirectLimit
public import Mathlib.ModelTheory.ElementaryMaps

@[expose] public section


/-! A directed limit of elementary embeddings is an elementary
extension of each stage. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

variable {L : Language} {V W α : Type*} [L.Structure V] [L.Structure W]

theorem elementary_realize_bounded (e : V ↪ₑ[L] W) {n : ℕ}
    (φ : L.BoundedFormula α n) (a : α → V) (b : Fin n → V) :
    φ.Realize (e ∘ a) (e ∘ b) ↔ φ.Realize a b := by
  have h := e.map_formula φ.toFormula (Sum.elim a b)
  rw [Sum.comp_elim,BoundedFormula.realize_toFormula,BoundedFormula.realize_toFormula] at h
  exact h

section DirectLimit
variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
variable {G : ι → Type*} [∀ i, L.Structure (G i)]
variable (f : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
variable [DirectedSystem G fun i j h => (f i j h).toEmbedding]

abbrev elemToEmb (i j : ι) (h : i ≤ j) := (f i j h).toEmbedding

theorem elementary_directLimit_realize {n : ℕ} (φ : L.BoundedFormula α n) :
    ∀ i (a : α → G i) (b : Fin n → G i),
      φ.Realize (DirectLimit.of L ι G (elemToEmb f) i ∘ a)
        (DirectLimit.of L ι G (elemToEmb f) i ∘ b) ↔ φ.Realize a b := by
  induction φ with
  | falsum => intro i a b; rfl
  | equal s t =>
    intro i a b
    exact (embedding_realize_qf (DirectLimit.of L ι G (elemToEmb f) i) (φ := s.bdEqual t)
      trivial a b)
  | rel r ts =>
    intro i a b
    exact (embedding_realize_qf (DirectLimit.of L ι G (elemToEmb f) i)
      (φ := r.boundedFormula ts) trivial a b)
  | imp p q ih₁ ih₂ =>
    intro i a b
    exact imp_congr (ih₁ i a b) (ih₂ i a b)
  | @all n ψ ih =>
    intro i a b
    change (∀ x, ψ.Realize (DirectLimit.of L ι G (elemToEmb f) i ∘ a)
      (Fin.snoc (DirectLimit.of L ι G (elemToEmb f) i ∘ b) x)) ↔ ∀ x, ψ.Realize a (Fin.snoc b x)
    constructor
    · intro h x
      apply (ih i a (Fin.snoc b x)).mp
      rw [Fin.comp_snoc]
      exact h (DirectLimit.of L ι G (elemToEmb f) i x)
    · intro h x
      obtain ⟨j,y,rfl⟩ := DirectLimit.exists_of (L := L) (f := elemToEmb f) x
      obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
      let fi := f i k hik
      let fj := f j k hjk
      have hy := (elementary_realize_bounded fi ψ.all a b).mpr h
      have hy' : ψ.Realize (fi ∘ a) (Fin.snoc (fi ∘ b) (fj y)) := hy (fj y)
      have final := (ih k (fi ∘ a) (Fin.snoc (fi ∘ b) (fj y))).mpr hy'
      have fa : DirectLimit.of L ι G (elemToEmb f) k ∘ (fi ∘ a) =
          DirectLimit.of L ι G (elemToEmb f) i ∘ a :=
        funext fun s => DirectLimit.of_f (f := elemToEmb f)
      have fb : DirectLimit.of L ι G (elemToEmb f) k ∘ (fi ∘ b) =
          DirectLimit.of L ι G (elemToEmb f) i ∘ b :=
        funext fun s => DirectLimit.of_f (f := elemToEmb f)
      rw [Fin.comp_snoc,fa,fb] at final
      have yEq : DirectLimit.of L ι G (elemToEmb f) k (fj y) =
          DirectLimit.of L ι G (elemToEmb f) j y := DirectLimit.of_f (f := elemToEmb f)
      rwa [yEq] at final

def elementaryDirectLimitOf (i : ι) : G i ↪ₑ[L] Language.DirectLimit G (elemToEmb f) where
  toFun := DirectLimit.of L ι G (elemToEmb f) i
  map_formula' := by
    intro n φ a
    have h := elementary_directLimit_realize f φ i a (default : Fin 0 → G i)
    rw [show (DirectLimit.of L ι G (elemToEmb f) i ∘ (default : Fin 0 → G i)) = default from
      Subsingleton.elim _ _] at h
    exact h

end DirectLimit
end CompactLascar
