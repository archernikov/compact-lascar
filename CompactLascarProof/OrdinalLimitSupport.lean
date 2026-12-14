module

public import CompactLascarProof.ElementarySystem
public import Mathlib.SetTheory.Ordinal.Family

@[expose] public section


/-! Small tuples in a direct limit indexed by all ordinals of a
universe are supported by a single stage. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language Set
namespace CompactLascar

universe u v w s
variable {L : Language.{u,v}} {T : L.Theory}

theorem ordinalLimit_small_tuple (D : ElementarySystem.{u,v,w,s+1} T Ordinal.{s})
    {α : Type*} [Small.{s} α] (x : α → D.Limit) :
    ∃ (i : Ordinal.{s}) (a : α → D.Carrier i), x = D.limitOf i ∘ a := by
  have repr (s : α) : ∃ (i : Ordinal.{s}) (y : D.Carrier i), D.limitOf i y = x s :=
    DirectLimit.exists_of (L := L) (f := fun i j h => (D.map i j h).toEmbedding) (x s)
  choose stage value eq using repr
  obtain ⟨i,hi⟩ := Ordinal.bddAbove_of_small (s := Set.range stage)
  have le (s : α) : stage s ≤ i := hi (Set.mem_range_self s)
  refine ⟨i,fun s => D.map (stage s) i (le s) (value s),?_⟩
  funext s
  exact (eq s).symm.trans (D.limitOf_comp (stage s) i (le s) (value s)).symm

end CompactLascar
