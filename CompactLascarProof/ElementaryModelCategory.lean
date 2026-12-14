module

public import CompactLascarProof.ElementaryLimitMap
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape

@[expose] public section


/-! The category with elementary embeddings as morphisms has colimits
of nonempty directed orders, given by first-order direct limits. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language CategoryTheory CategoryTheory.Limits
namespace CompactLascar

universe u v w i s
variable {L : Language.{u,v}} {T : L.Theory}

abbrev ElementaryModel (T : L.Theory) := T.ModelType.{u,v,w}

instance elementaryModelCategory :
    Category.{w} (ElementaryModel.{u,v,w} T) where
  Hom X Y := X ↪ₑ[L] Y
  id X := ElementaryEmbedding.refl L X
  comp f g := g.comp f
  id_comp f := by ext x; rfl
  comp_id f := by ext x; rfl
  assoc f g h := by ext x; rfl

variable {ι : Type i} [Preorder ι]

def elementarySystemOfFunctor (F : ι ⥤ ElementaryModel.{u,v,w} T) :
    ElementarySystem.{u,v,w,i} T ι where
  stage j := F.obj j
  map j k h := F.map (homOfLE h)
  map_self j x := by
    have e : F.map (homOfLE (le_refl j)) = 𝟙 (F.obj j) := F.map_id j
    exact congrArg (fun f : F.obj j ↪ₑ[L] F.obj j => f x) e
  map_comp j k l hjk hkl x := by
    have e := F.map_comp (homOfLE hjk) (homOfLE hkl)
    exact congrArg (fun f : F.obj j ↪ₑ[L] F.obj l => f x) e.symm

variable [IsDirectedOrder ι] [Nonempty ι] [Small.{w} ι]

def elementaryModelCocone (F : ι ⥤ ElementaryModel.{u,v,w} T) : Cocone F := by
  let D := elementarySystemOfFunctor F
  let a : ι := Classical.choice ‹Nonempty ι›
  refine ⟨D.shrinkLimitModel a,?_⟩
  refine { app := fun j => D.shrinkLimitOf a j, naturality := ?_ }
  intro j k h
  change (D.shrinkLimitOf a k).comp (D.map j k (leOfHom h)) = D.shrinkLimitOf a j
  exact ElementaryEmbedding.ext (D.shrinkLimitOf_comp a j k (leOfHom h))

def elementaryModelCocone_isColimit (F : ι ⥤ ElementaryModel.{u,v,w} T) :
    IsColimit (elementaryModelCocone F) := by
  let D := elementarySystemOfFunctor F
  let a : ι := Classical.choice ‹Nonempty ι›
  let N := D.limitModel a
  let S := D.shrinkLimitModel a
  let e : N ≃[L] S := (equivShrink.{w} N).inducedStructureEquiv
  let incl (j : ι) : F.obj j ↪ₑ[L] S := D.shrinkLimitOf a j
  have repr (x : S) : ∃ j y, incl j y = x := by
    obtain ⟨j,y,h⟩ := DirectLimit.exists_of (L := L) (G := D.Carrier)
      (f := fun i j h => (D.map i j h).toEmbedding) (e.symm x)
    exact ⟨j,y,(congrArg e h).trans (e.apply_symm_apply x)⟩
  let legs (s : Cocone F) (j : ι) : D.Carrier j ↪ₑ[L] s.pt := s.ι.app j
  have compat (s : Cocone F) (j k : ι) (h : j ≤ k) (x : D.Carrier j) :
      legs s k (D.map j k h x) = legs s j x :=
    congrArg (fun m : F.obj j ↪ₑ[L] s.pt => m x) (s.w (homOfLE h))
  let desc (s : Cocone F) : S ↪ₑ[L] s.pt :=
    (D.limitLift (legs s) (compat s)).comp e.symm.toElementaryEmbedding
  have fac (s : Cocone F) (j : ι) (x : F.obj j) : desc s (incl j x) = legs s j x := by
    change D.limitLift (legs s) (compat s) (e.symm (e (D.limitOf j x))) = legs s j x
    exact (congrArg (D.limitLift (legs s) (compat s)) (e.symm_apply_apply (D.limitOf j x))).trans
      (D.limitLift_of (legs s) (compat s) j x)
  let desc' (s : Cocone F) : (elementaryModelCocone F).pt ⟶ s.pt := desc s
  refine ⟨desc',?_,?_⟩
  · intro s j
    change (desc s).comp (incl j) = legs s j
    exact ElementaryEmbedding.ext (fac s j)
  · intro s m hm
    let m' : S ↪ₑ[L] s.pt := m
    change m' = desc s
    apply ElementaryEmbedding.ext
    intro x
    obtain ⟨j,y,rfl⟩ := repr x
    exact (congrArg (fun k : F.obj j ↪ₑ[L] s.pt => k y) (hm j)).trans (fac s j y).symm

instance elementaryModel_hasColimitsOfShape : HasColimitsOfShape ι (ElementaryModel.{u,v,w} T) where
  has_colimit F := ⟨⟨⟨elementaryModelCocone F,elementaryModelCocone_isColimit F⟩⟩⟩

end CompactLascar
