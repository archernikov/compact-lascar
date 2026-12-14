module

public import CompactLascarProof.DiagramCover

@[expose] public section


/-! Compatible local labels on a closed cover extend to a global
admissible diagram by using central labels on the uncovered pairs. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {G I J V : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [LinearOrder V]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {f : Functions V} {U : J → Many V H} {t : V → G}

theorem compatible_label_cover (S : J → V → Prop)
    (cover : ∀ x, ∃ j, S j x)
    (closed : ∀ j n k x, S j x → S j (f n k x))
    (pieces : ∀ j, Diagram g π (S j) f (U j) t)
    (compat : ∀ j k x y, S j x → S j y → S k x → S k y →
      ∀ i n, U j i n x y = U k i n x y) :
    ∃ B, Diagram g π whole f B t ∧
      ∀ j i n x y, S j x → S j y → B i n x y = U j i n x y := by
  let A : Many V H := fun i n x y =>
    if h : PairCovered S x y then U h.choose i n x y else 1
  have eq (j i n x y) (hx : S j x) (hy : S j y) :
      A i n x y = U j i n x y := by
    have h : PairCovered S x y := ⟨j,hx,hy⟩
    change (if h : PairCovered S x y then U h.choose i n x y else 1) = _
    rw [dite_eq_left h]
    exact compat h.choose j x y h.choose_spec.1 h.choose_spec.2 hx hy i n
  refine ⟨fillCover (g := g) (π := π) S A t,?_ ,?_⟩
  · exact Diagram.fillCover S cover
      (fun j => (pieces j).congrLabels (eq j)) (closedCover_localizes S cover closed)
  · intro j i n x y hx hy
    exact (ite_eq_left (show PairCovered S x y from ⟨j,hx,hy⟩)).trans (eq j i n x y hx hy)

end CompactLascar
