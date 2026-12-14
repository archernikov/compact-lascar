module

public import CompactLascarProof.ParameterTerms
public import Mathlib.Logic.Small.List

@[expose] public section


/-! Generating real elements by the distinguished unary functions preserves smallness. -/
noncomputable section
open Set
namespace CompactLascar

universe l
variable {V α : Type*}

private def applyWord (f : Functions V) (word : List (Σ n : ℕ, Fin n)) (x : V) : V :=
  word.foldl (fun y p => f p.1 p.2 y) x

theorem small_generatedBy (f : Functions V) (a : α → V) [Small.{l} α] :
    Small.{l} {x | GeneratedBy f a x} := by
  let value (p : α × List (Σ n : ℕ, Fin n)) := applyWord f p.2 (a p.1)
  have eq : {x | GeneratedBy f a x} = Set.range value := by
    ext x
    constructor
    · intro hx
      induction hx with
      | parameter i => exact ⟨⟨i,[]⟩,rfl⟩
      | @apply y hy n j ih =>
        obtain ⟨⟨i,word⟩,rfl⟩ := ih
        exact ⟨⟨i,word ++ [⟨n,j⟩]⟩,by simp [value,applyWord,List.foldl_append]⟩
    · rintro ⟨⟨i,word⟩,rfl⟩
      change GeneratedBy f a (applyWord f word (a i))
      have closed (w : List (Σ n : ℕ, Fin n)) (z : V) (hz : GeneratedBy f a z) :
          GeneratedBy f a (applyWord f w z) := by
        induction w generalizing z with
        | nil => exact hz
        | cons p w ih => exact ih _ (.apply hz p.1 p.2)
      exact closed _ _ (.parameter i)
  rw [eq]
  exact small_range value

end CompactLascar
