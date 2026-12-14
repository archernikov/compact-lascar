module

public import CompactLascarProof.CompactLascar
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section


/-! Clopen sets in a compact space are determined by finite lists
of basic open sets. -/
noncomputable section
open scoped Classical Topology
open Set TopologicalSpace
namespace CompactLascar

universe u
variable {X : Type u} [TopologicalSpace X] [CompactSpace X]
variable {B : Set (Set X)}

theorem clopen_finite_basis (basis : IsTopologicalBasis B)
    (C : {C : Set X // IsClopen C}) :
    ∃ F : Finset B, C.val = ⋃ V ∈ F, V.val := by
  have h (x : C.val) : ∃ V : B, x.val ∈ V.val ∧ V.val ⊆ C.val := by
    obtain ⟨V,hV,hx,sub⟩ := basis.exists_subset_of_mem_open x.property C.property.2
    exact ⟨⟨V,hV⟩,hx,sub⟩
  choose V contains included using h
  have cover : C.val ⊆ ⋃ x : C.val, (V x).val := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,contains ⟨x,hx⟩⟩
  obtain ⟨F,hF⟩ := C.property.1.isCompact.elim_finite_subcover
    (fun x => (V x).val) (fun x => basis.isOpen (V x).property) cover
  refine ⟨F.image V,le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hF hx)
    obtain ⟨hyF,hxy⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨V y,Set.mem_iUnion.mpr ⟨Finset.mem_image_of_mem _ hyF,hxy⟩⟩
  · intro x hx
    obtain ⟨W,hW⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hWF,hxW⟩ := Set.mem_iUnion.mp hW
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hWF
    exact included y hxW

theorem clopen_card_le_basis (basis : IsTopologicalBasis B) :
    Cardinal.mk {C : Set X // IsClopen C} ≤ max Cardinal.aleph0 (Cardinal.mk B) := by
  let f (C : {C : Set X // IsClopen C}) := (clopen_finite_basis basis C).choose
  have inject : Function.Injective f := by
    intro C D eq
    apply Subtype.ext
    rw [(clopen_finite_basis basis C).choose_spec, (clopen_finite_basis basis D).choose_spec]
    change (⋃ V ∈ f C, V.val) = ⋃ V ∈ f D, V.val
    rw [eq]
  let e : Finset B → Finset (ℕ ⊕ B) := fun F => F.map ⟨Sum.inr,Sum.inr_injective⟩
  have ei : Function.Injective e := Finset.map_injective _
  calc
    _ ≤ Cardinal.mk (Finset (ℕ ⊕ B)) := Cardinal.mk_le_of_injective (ei.comp inject)
    _ = Cardinal.mk (ℕ ⊕ B) := Cardinal.mk_finset_of_infinite _
    _ = _ := by
      rw [Cardinal.mk_sum,Cardinal.mk_nat,Cardinal.lift_aleph0,Cardinal.lift_id']
      exact Cardinal.add_eq_max (le_rfl : Cardinal.aleph0 ≤ Cardinal.aleph0)

end CompactLascar
