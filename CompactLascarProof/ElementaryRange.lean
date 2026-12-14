module

public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.SetTheory.Cardinal.Basic

@[expose] public section


/-! The range of an elementary embedding is an elementary substructure
of the same cardinality as the source. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

variable {L : Language} {V W : Type*} [L.Structure V] [L.Structure W]

def elementaryRange (e : V ↪ₑ[L] W) : L.ElementarySubstructure W where
  toSubstructure := e.toEmbedding.toHom.range
  isElementary' := by
    intro n φ x
    let g := e.toEmbedding.equivRange
    let y := g.symm ∘ x
    have gx : g ∘ y = x := funext fun i => g.apply_symm_apply (x i)
    have ex : e ∘ y = Subtype.val ∘ x := by
      funext i
      exact congrArg Subtype.val (g.apply_symm_apply (x i))
    rw [← ex]
    exact (e.map_formula' φ y).trans (gx ▸ (StrongHomClass.realize_formula g φ (v := y)).symm)

theorem elementaryRange_mem (e : V ↪ₑ[L] W) (y : W) :
    y ∈ elementaryRange e ↔ ∃ x, e x = y := Iff.rfl

theorem elementaryRange_card {V W : Type w} [L.Structure V] [L.Structure W]
    (e : V ↪ₑ[L] W) : Cardinal.mk (elementaryRange e) = Cardinal.mk V :=
  Cardinal.mk_congr e.toEmbedding.equivRange.toEquiv.symm

end CompactLascar
