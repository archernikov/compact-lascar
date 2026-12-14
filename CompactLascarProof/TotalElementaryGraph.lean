module

public import CompactLascarProof.ElementaryGraphs
public import CompactLascarProof.AtomicTupleEmbedding

@[expose] public section


/-! A total and surjective elementary graph defines an automorphism. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language Set
namespace CompactLascar

variable {L : Language} {V : Type*} [L.Structure V]
namespace ElementaryGraph

def toAutomorphism (D : ElementaryGraph L V)
    (dom : ∀ x, ∃ y, (x,y) ∈ D.graph) (ran : ∀ y, ∃ x, (x,y) ∈ D.graph) : V ≃[L] V := by
  let a (x : V) := (dom x).choose
  have ha (x : V) : (x,a x) ∈ D.graph := (dom x).choose_spec
  let e := atomicTupleEmbedding a (fun φ _ => (D.preserves V id a ha φ).symm)
  have surj : Function.Surjective a := by
    intro y
    obtain ⟨x,hx⟩ := ran y
    exact ⟨x,D.functional (ha x) hx⟩
  exact {
    toEquiv := Equiv.ofBijective a ⟨e.injective,surj⟩
    map_fun' := e.map_fun'
    map_rel' := e.map_rel' }

theorem toAutomorphism_apply (D : ElementaryGraph L V)
    (dom : ∀ x, ∃ y, (x,y) ∈ D.graph) (ran : ∀ y, ∃ x, (x,y) ∈ D.graph)
    {x y : V} (h : (x,y) ∈ D.graph) : D.toAutomorphism dom ran x = y :=
  D.functional (dom x).choose_spec h

end ElementaryGraph
end CompactLascar
