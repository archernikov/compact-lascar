module

public import CompactLascarProof.UltrapowerIteration
public import CompactLascarProof.FreshUltrapowerPoint
public import CompactLascarProof.OrdinalLimitSupport
public import Mathlib.SetTheory.Ordinal.Family

@[expose] public section


/-! Each successor map in the request chain omits a point. Thus the
predecessors of an ordinal inject into the stage at that ordinal. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language CategoryTheory CategoryTheory.Limits
namespace CompactLascar

universe u v w
variable {L : Language.{u,v}} {T : L.Theory}
variable (X : WideElementaryModel.{u,v,w} T)
variable (inf : ∀ Y : WideElementaryModel.{u,v,w} T, Infinite Y)

include inf in
theorem requestStage_has_fresh (j : Ordinal.{max u v w}) :
    ∃ y : (requestSystem.{u,v,w} X).Carrier (Order.succ j), ∀ x : (requestSystem.{u,v,w} X).Carrier j,
      y ≠ (requestSystem.{u,v,w} X).map j (Order.succ j) (Order.le_succ j) x := by
  let Φ := requestIterationSuccessor.{u,v,w} X
  let F := Φ.iterationFunctor Ordinal.{max u v w}
  let V := F.obj j
  let : Infinite V := inf V
  obtain ⟨y,hy⟩ := requestUltrapower_fresh_point.{u,v,max u v w + 1} (L := L) (V := V.Carrier) (α := V.Carrier) (Classical.choice V.nonempty')
  let iso := Φ.iterationFunctorObjSuccIso j (not_isMax j)
  let e : requestSuccessorModel.{u,v,w} V ↪ₑ[L] F.obj (Order.succ j) := iso.inv
  refine ⟨e y,fun x hx => ?_⟩
  have same := Φ.iterationFunctor_map_succ j (not_isMax j)
  have value := congrArg (fun k : V ↪ₑ[L] F.obj (Order.succ j) => k x) same
  exact hy x (e.injective (hx.trans value))

def requestFreshPoint (j : Ordinal.{max u v w}) :
    (requestSystem.{u,v,w} X).Carrier (Order.succ j) :=
  (requestStage_has_fresh.{u,v,w} X inf j).choose

theorem requestFreshPoint_spec (j : Ordinal.{max u v w}) (x : (requestSystem.{u,v,w} X).Carrier j) :
    requestFreshPoint.{u,v,w} X inf j ≠ (requestSystem.{u,v,w} X).map j (Order.succ j) (Order.le_succ j) x :=
  (requestStage_has_fresh.{u,v,w} X inf j).choose_spec x

def requestStage_indexEmbedding (i : Ordinal.{max u v w}) :
    Set.Iio i ↪ (requestSystem.{u,v,w} X).Carrier i := by
  let D := requestSystem.{u,v,w} X
  let e (j : Set.Iio i) := D.map (Order.succ j.val) i (Order.succ_le_of_lt j.property)
    (requestFreshPoint.{u,v,w} X inf j.val)
  have earlier {j k : Set.Iio i} (jk : j.val < k.val) : e j ≠ e k := by
    intro h
    let y := D.map (Order.succ j.val) k.val (Order.succ_le_of_lt jk) (requestFreshPoint.{u,v,w} X inf j.val)
    have comp := D.map_comp (Order.succ j.val) k.val (Order.succ k.val)
      (Order.succ_le_of_lt jk) (Order.le_succ k.val) (requestFreshPoint.{u,v,w} X inf j.val)
    have comp' := D.map_comp (Order.succ j.val) (Order.succ k.val) i
      ((Order.succ_le_of_lt jk).trans (Order.le_succ k.val)) (Order.succ_le_of_lt k.property)
      (requestFreshPoint.{u,v,w} X inf j.val)
    have eq : D.map (Order.succ k.val) i (Order.succ_le_of_lt k.property)
      (D.map k.val (Order.succ k.val) (Order.le_succ k.val) y) = e j :=
      (congrArg _ comp).trans comp'
    have same := (D.map (Order.succ k.val) i (Order.succ_le_of_lt k.property)).injective (h.symm.trans eq.symm)
    exact requestFreshPoint_spec.{u,v,w} X inf k.val y same
  refine ⟨e,fun j k h => ?_⟩
  rcases lt_trichotomy j.val k.val with lt | eq | gt
  · exact (earlier lt h).elim
  · exact Subtype.ext eq
  · exact (earlier gt h.symm).elim

include inf in
theorem requestStage_eventually_contains_arity
    {P : Type (max u v w + 1)} [Small.{max u v w} P] (base : Ordinal.{max u v w}) :
    ∃ (j : Ordinal.{max u v w}), base ≤ j ∧ Nonempty (P ↪ (requestSystem.{u,v,w} X).Carrier j) := by
  let A := Shrink.{max u v w} P
  let idx (x : A) := Ordinal.typein WellOrderingRel x
  have inj : Function.Injective idx := Ordinal.typein_injective WellOrderingRel
  obtain ⟨z,hz⟩ := Ordinal.bddAbove_of_small (s := Set.range idx)
  let j := max base (Order.succ z)
  have bound (a : A) : idx a < j :=
    ((hz (Set.mem_range_self a)).trans_lt (Order.lt_succ_of_not_isMax (not_isMax z))).trans_le (le_max_right _ _)
  let f : A ↪ Set.Iio j := ⟨fun a => ⟨idx a,bound a⟩,fun _ _ h => inj (congrArg Subtype.val h)⟩
  exact ⟨j,le_max_left _ _,⟨(((equivShrink P).toEmbedding).trans f).trans (requestStage_indexEmbedding.{u,v,w} X inf j)⟩⟩

end CompactLascar
