module

public import CompactLascarProof.UltrapowerIterationGrowth
public import CompactLascarProof.UltrapowerStageRealization
public import CompactLascarProof.SaturatedEmbedding
public import Mathlib.SetTheory.Ordinal.Univ

@[expose] public section


/-! The elementary limit of the ordinal request iteration realizes
all tuple types of size below the universe cardinal. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language CategoryTheory
namespace CompactLascar

universe u v w l
variable {L : Language.{u,v}} {T : L.Theory}
variable (X : WideElementaryModel.{u,v,w} T)
variable (inf : ∀ Y : WideElementaryModel.{u,v,w} T, Infinite Y)

abbrev requestLimit (X : WideElementaryModel.{u,v,w} T) : WideElementaryModel.{u,v,w} T :=
  (requestSystem.{u,v,w} X).limitModel 0

abbrev requestCardinal : Cardinal.{l + 1} :=
  Cardinal.univ.{l,l + 1}

theorem small_of_lt_requestCardinal {A : Type (l + 1)}
    (h : Cardinal.mk A < requestCardinal.{l}) : Small.{l} A := by
  exact (Cardinal.small_iff_lift_mk_lt_univ.{l+1,l}).2 (by simpa only [Cardinal.lift_id] using h)

set_option maxHeartbeats 1000000 in
include inf in
theorem requestLimit_tupleSaturated :
    TupleSaturated L (requestLimit.{u,v,w} X) requestCardinal.{max u v w} := by
  intro W inst e A smallA P smallP b
  let := small_of_lt_requestCardinal.{max u v w} smallA
  let := small_of_lt_requestCardinal.{max u v w} smallP
  let D := requestSystem.{u,v,w} X
  let Φ := requestIterationSuccessor.{u,v,w} X
  let F := Φ.iterationFunctor Ordinal.{max u v w}
  obtain ⟨i,names,eq⟩ := ordinalLimit_small_tuple.{u,v,max u v w+1,max u v w} D (Subtype.val : A → D.Limit)
  obtain ⟨j,ij,⟨arity⟩⟩ := requestStage_eventually_contains_arity.{u,v,w} X inf (P := P) i
  let S := F.obj j
  let jNext := Order.succ j
  let iso := Φ.iterationFunctorObjSuccIso j (not_isMax j)
  let inv : requestSuccessorModel.{u,v,w} S ↪ₑ[L] F.obj jNext := iso.inv
  let stage := D.limitOf j
  let step := (D.limitOf jNext).comp inv
  have commute (x : S) : step (ultrapowerDiagonal (L := L) (requestFilter L S.Carrier S.Carrier) x) =
      stage x := by
    have last := Φ.iterationFunctor_map_succ j (not_isMax j)
    have val := congrArg (fun k : S ↪ₑ[L] F.obj jNext => k x) last
    exact (congrArg (D.limitOf jNext) val).symm.trans (D.limitOf_comp j jNext (Order.le_succ j) x)
  let aName (p : A) := D.map i j ij (names p)
  have named (p : A) : stage (aName p) = p.val :=
    (D.limitOf_comp i j ij (names p)).trans (congrFun eq p).symm
  exact realize_type_from_stage.{u,v,max u v w+1} stage step commute e A aName named arity b

end CompactLascar
