module

public import CompactLascarProof.ElementaryModelCategory
public import CompactLascarProof.SmallRequestUltrapower
public import Mathlib.CategoryTheory.SmallObject.TransfiniteIteration
public import Mathlib.SetTheory.Ordinal.Arithmetic

@[expose] public section


/-! A transfinite chain of request ultrapowers, with small stages
and elementary direct limits at limit ordinals. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language CategoryTheory CategoryTheory.Limits
open CategoryTheory.SmallObject
namespace CompactLascar

universe u v w
variable {L : Language.{u,v}} {T : L.Theory}

abbrev WideElementaryModel (T : L.Theory) :=
  ElementaryModel.{u,v,max u v w + 1} T

instance ordinalElementaryIteration :
    HasIterationOfShape Ordinal.{max u v w} (WideElementaryModel.{u,v,w} T) where
  hasColimitsOfShape_of_isSuccLimit j hj := by
    let : Nonempty (Set.Iio j) := hj.nonempty_Iio.to_subtype
    infer_instance
  hasColimitsOfShape := inferInstance

def requestSuccessorModel (X : WideElementaryModel.{u,v,w} T) : WideElementaryModel.{u,v,w} T :=
  let V := X.Carrier
  let W := Ultrapower V (requestFilter L V V)
  let diag := ultrapowerDiagonal (L := L) (requestFilter L V V)
  { Carrier := W
    is_model := (diag.theory_model_iff T).mp X.is_model
    nonempty' := ⟨diag (Classical.choice X.nonempty')⟩ }

def requestIterationSuccessor (X : WideElementaryModel.{u,v,w} T) : SuccStruct (WideElementaryModel.{u,v,w} T) where
  X₀ := X
  succ := requestSuccessorModel
  toSucc Y := ultrapowerDiagonal (requestFilter L Y.Carrier Y.Carrier)

abbrev requestSystem (X : WideElementaryModel.{u,v,w} T) :=
  elementarySystemOfFunctor ((requestIterationSuccessor X).iterationFunctor Ordinal.{max u v w})

theorem small_of_elementaryIso {X Y : WideElementaryModel.{u,v,w} T} (e : X ≅ Y)
    (h : Small.{max u v w} X) : Small.{max u v w} Y := by
  let := h
  let inv : Y ↪ₑ[L] X := e.inv
  exact small_of_injective inv.injective

theorem small_requestStage (X : WideElementaryModel.{u,v,w} T) (xs : Small.{max u v w} X)
    (j : Ordinal.{max u v w}) :
    Small.{max u v w} ((requestSystem X).stage j) := by
  let Φ := requestIterationSuccessor X
  let F := Φ.iterationFunctor Ordinal.{max u v w}
  change Small.{max u v w} (F.obj j)
  induction j using Ordinal.limitRecOn with
  | zero => exact small_of_elementaryIso (Φ.iterationFunctorObjBotIso _).symm xs
  | add_one j ih =>
    let := ih
    have hs : Small.{max u v w} (requestSuccessorModel (F.obj j)) :=
      small_requestUltrapower
    have iso := Φ.iterationFunctorObjSuccIso j (not_isMax j)
    simpa only [Order.succ_eq_add_one] using small_of_elementaryIso iso.symm hs
  | limit j hj ih =>
    let FI := (Set.principalSegIio j).monotone.functor ⋙ F
    let D := elementarySystemOfFunctor FI
    let : Nonempty (Set.Iio j) := hj.nonempty_Iio.to_subtype
    let : ∀ i : Set.Iio j, Small.{max u v w} (D.Carrier i) := fun i => ih i.val i.property
    have limitSmall : Small.{max u v w} D.Limit := D.limit_small_of_small
    let a : Set.Iio j := Classical.choice ‹Nonempty (Set.Iio j)›
    let : Small.{max u v w} (D.limitModel a) := limitSmall
    have colimitSmall : Small.{max u v w} (elementaryModelCocone FI).pt :=
      small_of_injective (equivShrink.{max u v w + 1} (D.limitModel a)).symm.injective
    let iso := (elementaryModelCocone_isColimit FI).coconePointUniqueUpToIso
      (F.isColimitOfIsWellOrderContinuous j hj)
    exact small_of_elementaryIso iso colimitSmall

end CompactLascar
