module

public import CompactLascarProof.ClopenCardinality

@[expose] public section


/-! Count clopens using a subbasis indexed by a given type. -/
noncomputable section
open scoped Classical Topology
open Set TopologicalSpace
namespace CompactLascar

universe u
variable {X J : Type u} [TopologicalSpace X] [CompactSpace X]

theorem clopen_card_le_subbasis (U : J → Set X)
    (generates : (inferInstance : TopologicalSpace X) = generateFrom (Set.range U)) :
    Cardinal.mk {C : Set X // IsClopen C} ≤ max Cardinal.aleph0 (Cardinal.mk J) := by
  let F (s : Finset J) : Set X := ⋂₀ (U '' (s : Set J))
  let B := (fun f : Set (Set X) => ⋂₀ f) '' {f : Set (Set X) | f.Finite ∧ f ⊆ Set.range U}
  have basis : IsTopologicalBasis B := isTopologicalBasis_of_subbasis generates
  have eq : B = Set.range F := by
    ext O
    constructor
    · rintro ⟨q,⟨finite,sub⟩,rfl⟩
      have h (v : q) : ∃ j, U j = v.val := sub v.property
      choose pick hp using h
      let := finite.fintype
      have fset : (Set.range pick).Finite := Set.finite_range _
      refine ⟨fset.toFinset,?_⟩
      have eqQ : U '' Set.range pick = q := by
        ext v
        constructor
        · rintro ⟨_,⟨x,rfl⟩,rfl⟩
          rw [hp x]
          exact x.property
        · intro hv
          exact ⟨pick ⟨v,hv⟩,Set.mem_range_self _,hp _⟩
      change ⋂₀ (U '' (fset.toFinset : Set J)) = ⋂₀ q
      rw [Set.Finite.coe_toFinset,eqQ]
    · rintro ⟨s,rfl⟩
      exact ⟨U '' (s : Set J),⟨s.finite_toSet.image U,Set.image_subset_range _ _⟩,rfl⟩
  have sizes : Cardinal.mk B ≤ max Cardinal.aleph0 (Cardinal.mk J) := by
    rw [eq]
    apply (Cardinal.mk_range_le (f := F)).trans
    let e : Finset J → Finset (ℕ ⊕ J) := fun F => F.map ⟨Sum.inr,Sum.inr_injective⟩
    calc
      _ ≤ Cardinal.mk (Finset (ℕ ⊕ J)) := Cardinal.mk_le_of_injective (f := e) (Finset.map_injective _)
      _ = Cardinal.mk (ℕ ⊕ J) := Cardinal.mk_finset_of_infinite _
      _ = _ := by
        rw [Cardinal.mk_sum,Cardinal.mk_nat,Cardinal.lift_aleph0,Cardinal.lift_id']
        exact Cardinal.add_eq_max (le_rfl : Cardinal.aleph0 ≤ Cardinal.aleph0)
  exact (clopen_card_le_basis basis).trans (max_le (le_max_left _ _) sizes)

end CompactLascar
