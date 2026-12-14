module

public import Mathlib.ModelTheory.ElementarySubstructures

@[expose] public section


/-! A fixed injection into a structure induces at most one
first-order structure on its domain. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

variable {L : Language} {V W : Type*} [L.Structure W]

theorem structures_eq_of_common_embedding {s₁ s₂ : L.Structure V}
    (e₁ : @Language.Embedding L V W s₁ inferInstance)
    (e₂ : @Language.Embedding L V W s₂ inferInstance)
    (same : ∀ x, e₁ x = e₂ x) : s₁ = s₂ := by
  apply Language.Structure.ext
  · funext n f a
    apply e₂.injective
    calc
      e₂ (s₁.funMap f a) = e₁ (s₁.funMap f a) := (same _).symm
      _ = Structure.funMap f (e₁ ∘ a) := @Language.Embedding.map_fun' L V W s₁ inferInstance e₁ n f a
      _ = Structure.funMap f (e₂ ∘ a) := congrArg (Structure.funMap f) (funext fun i => same (a i))
      _ = e₂ (s₂.funMap f a) := (@Language.Embedding.map_fun' L V W s₂ inferInstance e₂ n f a).symm
  · funext n r a
    apply propext
    have eq : (e₁.toFun ∘ a) = (e₂.toFun ∘ a) := funext fun i => same (a i)
    have h₁ := @Language.Embedding.map_rel' L V W s₁ inferInstance e₁ n r a
    have h₂ := @Language.Embedding.map_rel' L V W s₂ inferInstance e₂ n r a
    rw [eq] at h₁
    exact h₁.symm.trans h₂

end CompactLascar
