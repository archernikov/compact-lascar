module

public import CompactLascarProof.DiagonalUltrapower
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section


/-! A single ultrapower realizes all finitely realized partial types
with the chosen tuple index, over every subset of the starting model. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language Filter
namespace CompactLascar

universe w
variable {L : Language} {V α : Type w} [L.Structure V] [Nonempty V]

structure TupleTypeRequest (L : Language) (V α : Type w) [L.Structure V] where
  parameters : Set V
  formulas : Set (L[[parameters]].Formula α)
  finite : ∀ s : Finset (L[[parameters]].Formula α), (s : Set _) ⊆ formulas →
    ∃ a : α → V, ∀ φ ∈ s, φ.Realize a

abbrev RequestClause (L : Language) (V α : Type w) [L.Structure V] :=
  Σ r : TupleTypeRequest L V α, r.formulas

def requestFilter (L : Language) (V α : Type w) [L.Structure V] :
    Ultrafilter (Finset (RequestClause L V α)) :=
  Ultrafilter.of atTop

theorem realize_in_requestUltrapower (L : Language.{u,v}) (V α : Type (max u v w))
    [L.Structure V] [Nonempty V] :
    ∀ r : TupleTypeRequest L V α,
    ∃ a : α → Ultrapower V (requestFilter L V α), ∀ φ ∈ r.formulas,
      φ.Realize (show α → (ultrapowerDiagonal (L := L) (requestFilter L V α)).toEmbedding.withConstants
        r.parameters from a) := by
  let Q := RequestClause L V α
  let J := Finset Q
  let F := requestFilter L V α
  let W := Ultrapower V F
  have finite (s : J) (r : TupleTypeRequest L V α) :
      ∃ a : α → V, ∀ φ : r.formulas, (⟨r,φ⟩ : Q) ∈ s → φ.val.Realize a := by
    let i : r.formulas ↪ Q := ⟨(fun x => (⟨r,x⟩ : Q)), fun x y eq => by
      change (⟨r,x⟩ : Q) = ⟨r,y⟩ at eq
      exact eq_of_heq (Sigma.mk.inj eq).2⟩
    let sr : Finset r.formulas := s.preimage i i.injective.injOn
    let sf := sr.image Subtype.val
    have sfsub : (sf : Set _) ⊆ r.formulas := by
      intro φ hφ
      obtain ⟨ψ,_,rfl⟩ := Finset.mem_image.mp hφ
      exact ψ.property
    obtain ⟨a,ha⟩ := r.finite sf sfsub
    refine ⟨a,fun φ hφ => ha _ (Finset.mem_image_of_mem _ ?_)⟩
    exact Finset.mem_preimage.mpr hφ
  choose localTuple fulfilled using finite
  intro r
  let a (i : α) (s : J) : V := localTuple s r i
  refine ⟨fun i => (a i : W),fun φ hφ => (ultrapower_realize_withParameters F r.parameters φ a).mpr ?_⟩
  have ev : ∀ᶠ s in (F : Filter J), ({⟨r,⟨φ,hφ⟩⟩} : J) ≤ s :=
    (Ultrafilter.of_le (atTop : Filter J)) (eventually_ge_atTop _)
  exact ev.mono (fun s hs => fulfilled s r ⟨φ,hφ⟩ (hs (Finset.mem_singleton_self _)))

theorem simultaneously_realize_types (L : Language.{u,v}) (V α : Type (max u v w))
    [L.Structure V] [Nonempty V] :
    ∃ (W : Type (max u v w)) (struc : L.Structure W) (e : @ElementaryEmbedding L V W inferInstance struc),
      ∀ r : TupleTypeRequest L V α,
        ∃ a : α → W, ∀ φ ∈ r.formulas,
          φ.Realize (show α → e.toEmbedding.withConstants r.parameters from a) :=
  ⟨Ultrapower V (requestFilter L V α),inferInstance,ultrapowerDiagonal (requestFilter L V α),
    realize_in_requestUltrapower L V α⟩

end CompactLascar
