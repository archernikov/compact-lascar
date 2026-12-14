module

public import CompactLascarProof.ElementaryGraphs
public import Mathlib.SetTheory.Ordinal.Univ
public import Mathlib.Logic.Small.Set

@[expose] public section


/-! A transfinite back-and-forth schema. Every stage extends
the initial graph and all earlier stages. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language Set
namespace CompactLascar

universe u v l w
variable {L : Language.{u,v}} {V : Type w} [L.Structure V]

namespace ElementaryGraph

variable (D₀ : ElementaryGraph L V) (b : Ordinal.{l} → V)

def pastUnion {j : Ordinal.{l}} (f : Set.Iio j → ElementaryGraph L V)
    (mono : Monotone (fun i => (f i).graph))
    (base : ∀ i, D₀.graph ⊆ (f i).graph) : ElementaryGraph L V :=
  let F : WithBot (Set.Iio j) → ElementaryGraph L V :=
    fun i => WithBot.recBotCoe D₀ f i
  ElementaryGraph.directedUnion F (by
    intro i k h
    induction i using WithBot.recBotCoe <;> induction k using WithBot.recBotCoe
    · exact Subset.rfl
    · exact base _
    · exact False.elim ((WithBot.not_coe_le_bot _) h)
    · exact mono (WithBot.coe_le_coe.mp h))

theorem prefix_base {j : Ordinal.{l}} (f : Set.Iio j → ElementaryGraph L V)
    (mono : Monotone (fun i => (f i).graph))
    (base : ∀ i, D₀.graph ⊆ (f i).graph) :
    D₀.graph ⊆ (D₀.pastUnion f mono base).graph :=
  fun _ hx => Set.mem_iUnion.mpr ⟨⊥,hx⟩

theorem subset_prefix {j : Ordinal.{l}} (f : Set.Iio j → ElementaryGraph L V)
    (mono : Monotone (fun i => (f i).graph))
    (base : ∀ i, D₀.graph ⊆ (f i).graph) (i : Set.Iio j) :
    (f i).graph ⊆ (D₀.pastUnion f mono base).graph :=
  fun _ hx => Set.mem_iUnion.mpr ⟨(i : WithBot (Set.Iio j)),hx⟩

theorem prefix_small {j : Ordinal.{l}} (f : Set.Iio j → ElementaryGraph L V)
    (mono : Monotone (fun i => (f i).graph))
    (base : ∀ i, D₀.graph ⊆ (f i).graph) (h₀ : Small.{l} D₀.graph)
    (hs : ∀ i, Small.{l} (f i).graph) :
    Small.{l} (D₀.pastUnion f mono base).graph := by
  let : Small.{l} (WithBot (Set.Iio j)) :=
    small_of_injective (Equiv.optionCongr (equivShrink.{l} (Set.Iio j))).injective
  let F : WithBot (Set.Iio j) → ElementaryGraph L V := fun i => WithBot.recBotCoe D₀ f i
  let : ∀ i, Small.{l} (F i).graph :=
    by
      intro i
      cases i using WithBot.recBotCoe with
      | bot => exact h₀
      | coe i => exact hs i
  change Small.{l} (⋃ i, (F i).graph)
  exact small_iUnion _

variable (advance : ∀ D : ElementaryGraph L V, Small.{l} D.graph →
  ∀ x : V, ∃ E : ElementaryGraph L V, Small.{l} E.graph ∧ D.graph ⊆ E.graph ∧
    (∃ y, (x,y) ∈ E.graph) ∧ (∃ y, (y,x) ∈ E.graph))

def iterationStep (j : Ordinal.{l}) (f : Set.Iio j → ElementaryGraph L V) :
    ElementaryGraph L V :=
  if hm : Monotone (fun i => (f i).graph) ∧ ∀ i, D₀.graph ⊆ (f i).graph then
    let D := D₀.pastUnion f hm.1 hm.2
    if hs : Small.{l} D.graph then (advance D hs (b j)).choose else D₀
  else D₀

def iteration : Ordinal.{l} → ElementaryGraph L V :=
  WellFounded.fix Ordinal.lt_wf (fun j f =>
    D₀.iterationStep b advance j (fun i => f i.val (Set.mem_Iio.mp i.property)))

theorem iteration_spec (h₀ : Small.{l} D₀.graph) (j : Ordinal.{l}) :
    let E := D₀.iteration b advance j
    Small.{l} E.graph ∧ D₀.graph ⊆ E.graph ∧
      (∀ i < j, (D₀.iteration b advance i).graph ⊆ E.graph) ∧
      (∃ y, (b j,y) ∈ E.graph) ∧ (∃ y, (y,b j) ∈ E.graph) := by
  induction j using Ordinal.lt_wf.induction
  rename_i j ih
  change Small.{l} (D₀.iteration b advance j).graph ∧ _
  let f (i : Set.Iio j) := D₀.iteration b advance i.val
  have hm : Monotone (fun i : Set.Iio j => (f i).graph) ∧ ∀ i, D₀.graph ⊆ (f i).graph := by
    constructor
    · intro i k h
      rcases lt_or_eq_of_le h with hlt | rfl
      · exact (ih k.val k.property).2.2.1 i.val hlt
      · exact Subset.rfl
    · exact fun i => (ih i.val i.property).2.1
  have hs := D₀.prefix_small f hm.1 hm.2 h₀ (fun i => (ih i.val i.property).1)
  have eq : D₀.iteration b advance j = (advance (D₀.pastUnion f hm.1 hm.2) hs (b j)).choose := by
    unfold iteration
    rw [WellFounded.fix_eq]
    change D₀.iterationStep b advance j f = _
    unfold iterationStep
    rw [dite_eq_left hm, dite_eq_left hs]
  rw [eq]
  obtain ⟨small,sub,dom,ran⟩ := (advance (D₀.pastUnion f hm.1 hm.2) hs (b j)).choose_spec
  exact ⟨small,(D₀.prefix_base f hm.1 hm.2).trans sub,
    fun i hi => (D₀.subset_prefix f hm.1 hm.2 ⟨i,hi⟩).trans sub,dom,ran⟩

include advance in

theorem exists_total_graph (h₀ : Small.{l} D₀.graph) (hb : Function.Surjective b) :
    ∃ E : ElementaryGraph L V, D₀.graph ⊆ E.graph ∧
      (∀ x, ∃ y, (x,y) ∈ E.graph) ∧ (∀ y, ∃ x, (x,y) ∈ E.graph) := by
  let F := D₀.iteration b advance
  have h (j : Ordinal.{l}) := D₀.iteration_spec b advance h₀ j
  let E := ElementaryGraph.directedUnion F (fun j k le => by
    rcases lt_or_eq_of_le le with lt | rfl
    · exact (h k).2.2.1 j lt
    · exact Subset.rfl)
  refine ⟨E,fun p hp => Set.mem_iUnion.mpr ⟨0,(h 0).2.1 hp⟩,?_,?_⟩
  · intro x
    obtain ⟨j,rfl⟩ := hb x
    obtain ⟨y,hy⟩ := (h j).2.2.2.1
    exact ⟨y,Set.mem_iUnion.mpr ⟨j,hy⟩⟩
  · intro y
    obtain ⟨j,rfl⟩ := hb y
    obtain ⟨x,hx⟩ := (h j).2.2.2.2
    exact ⟨x,Set.mem_iUnion.mpr ⟨j,hx⟩⟩

end ElementaryGraph
end CompactLascar
