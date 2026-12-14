module

public import CompactLascarProof.LascarStabilizers
public import Mathlib.ModelTheory.Skolem

@[expose] public section


/-! Downward Löwenheim–Skolem supplies a small elementary
substructure below the threshold used for the stabilizers. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe u v w
variable {L : Language.{u,v}} {V : Type (max u v w)} [L.Structure V]

theorem smallElementary_exists {κ : Cardinal.{max u v w}}
    (bound : max Cardinal.aleph0 (Cardinal.lift.{max u v w,max u v} L.card) < κ) :
    Nonempty (SmallElementary L V κ) := by
  let μ := max Cardinal.aleph0 (Cardinal.lift.{max u v w,max u v} L.card)
  by_cases hv : μ ≤ Cardinal.mk V
  · have hcard : Cardinal.lift.{max u v w,max u v} L.card ≤
        Cardinal.lift.{max u v,max u v w} μ := by
      calc
        _ ≤ μ := le_max_right _ _
        _ = _ := (Cardinal.lift_id'.{max u v,w} μ).symm
    have hsize : Cardinal.lift.{max u v w,max u v w} μ ≤
        Cardinal.lift.{max u v w,max u v w} (Cardinal.mk V) := Cardinal.lift_le.mpr hv
    obtain ⟨S,_,eq⟩ := exists_elementarySubstructure_card_eq L (M := V) ∅ μ
      (le_max_left _ _) (by simp) hcard hsize
    exact ⟨⟨S,(Cardinal.lift_inj.mp eq).trans_lt bound⟩⟩
  · let S : L.ElementarySubstructure V := ⊤
    have hs : Cardinal.mk S ≤ Cardinal.mk V := Cardinal.mk_le_of_injective (f := Subtype.val) Subtype.val_injective
    exact ⟨⟨S,hs.trans_lt ((lt_of_not_ge hv).trans bound)⟩⟩

end CompactLascar
