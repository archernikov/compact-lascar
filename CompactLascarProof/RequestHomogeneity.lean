module

public import CompactLascarProof.BackAndForthIteration
public import CompactLascarProof.ElementaryGraphExtension
public import CompactLascarProof.TotalElementaryGraph
public import CompactLascarProof.EmbeddingElementaryGraph
public import CompactLascarProof.RequestModelSaturation
public import CompactLascarProof.SaturatedPhaseOrbit

@[expose] public section


/-! Saturation and the size of the request model give small-embedding
homogeneity by back-and-forth. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language Set
namespace CompactLascar

universe u v w l
variable {L : Language.{u,v}} {T : L.Theory} {V : Type (max u v w + 1)}
variable [L.Structure V] [Nonempty V]

namespace ElementaryGraph

omit [Nonempty V] in
theorem small_target (D : ElementaryGraph L V) (h : Small.{max u v w} D.graph) :
    Small.{max u v w} D.target := by
  let := h
  let f (p : D.graph) : D.target := ⟨p.val.2,p.val.1,p.property⟩
  apply small_of_surjective (f := f)
  rintro ⟨y,x,hxy⟩
  exact ⟨⟨(x,y),hxy⟩,rfl⟩

omit [Nonempty V] in
theorem small_swap (D : ElementaryGraph L V) (h : Small.{max u v w} D.graph) :
    Small.{max u v w} D.swap.graph := by
  let := h
  let f (p : D.swap.graph) : D.graph := ⟨p.val.swap,p.property⟩
  exact small_of_injective (f := f) (fun x y eq =>
    Subtype.ext (Prod.swap_injective (congrArg Subtype.val eq)))

theorem small_card_lt {A : Type (l + 1)} (h : Small.{l} A) :
    Cardinal.mk A < requestCardinal.{l} := by
  have hh := (Cardinal.small_iff_lift_mk_lt_univ.mp h)
  simpa only [Cardinal.lift_id] using hh

theorem small_extendDomain (D : ElementaryGraph L V)
    (sat : TupleSaturated L V requestCardinal.{max u v w})
    (small : Small.{max u v w} D.graph) (x : V) :
    ∃ E : ElementaryGraph L V, Small.{max u v w} E.graph ∧ D.graph ⊆ E.graph ∧
      (∃ y, (x,y) ∈ E.graph) := by
  have oneSmall : (1 : Cardinal.{max u v w + 1}) < requestCardinal.{max u v w} :=
    Cardinal.one_lt_aleph0.trans_le Cardinal.aleph0_lt_univ.le
  obtain ⟨E,sub,dom,p,hp⟩ := D.extendDomain.{u,v,max u v w+1} sat (small_card_lt.{max u v w} (D.small_target.{u,v,w} small)) oneSmall x
  let := small
  exact ⟨E,small_subset hp,sub,dom⟩

theorem small_advance (D : ElementaryGraph L V)
    (sat : TupleSaturated L V requestCardinal.{max u v w})
    (small : Small.{max u v w} D.graph) (x : V) :
    ∃ E : ElementaryGraph L V, Small.{max u v w} E.graph ∧ D.graph ⊆ E.graph ∧
      (∃ y, (x,y) ∈ E.graph) ∧ (∃ y, (y,x) ∈ E.graph) := by
  obtain ⟨D',hd',sub,dom⟩ := D.small_extendDomain sat small x
  obtain ⟨Q,hq,subq,ran⟩ := D'.swap.small_extendDomain sat (D'.small_swap hd') x
  have enlarge : D'.graph ⊆ Q.swap.graph := fun p hp => subq (show p.swap ∈ D'.swap.graph from hp)
  exact ⟨Q.swap,Q.small_swap hq,sub.trans enlarge,
    Exists.imp (fun _ h => enlarge h) dom,ran⟩

end ElementaryGraph

set_option maxHeartbeats 1000000 in
theorem smallEmbeddingHomogeneous_of_requestCardinal [V ⊨ T]
    (qe : QuantifierElimination.{u,v,max u v w + 1,0} T)
    (sat : TupleSaturated L V requestCardinal.{max u v w})
    (card : Cardinal.mk V = requestCardinal.{max u v w}) :
    SmallEmbeddingHomogeneous L V requestCardinal.{max u v w} := by
  have eq : Cardinal.mk Ordinal.{max u v w} = Cardinal.mk V := Cardinal.mk_ordinal.trans card.symm
  let b := (Cardinal.eq.mp eq).some
  intro P inst small i j
  let D := ElementaryGraph.ofEmbeddings qe i j
  let := small_of_lt_requestCardinal.{max u v w} small
  have sd : Small.{max u v w} D.graph := small_range _
  obtain ⟨E,sub,dom,ran⟩ := D.exists_total_graph b
    (fun Q h x => Q.small_advance sat h x) sd b.surjective
  let auto := E.toAutomorphism dom ran
  exact ⟨⟨auto.toEquiv,auto,rfl⟩,fun x => E.toAutomorphism_apply dom ran (sub ⟨x,rfl⟩)⟩

end CompactLascar
