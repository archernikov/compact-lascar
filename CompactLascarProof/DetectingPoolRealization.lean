module

public import CompactLascarProof.SimpleLascarRealization
public import CompactLascarProof.ProductIndexSize
public import CompactLascarProof.MarkerSize
public import CompactLascarProof.RapidMeshInput
public import Mathlib.Topology.Algebra.Group.Subgroup

@[expose] public section


/-! A detecting pool gives enough independent coordinates with
cardinality bounded by a basis of the original compact group. -/
noncomputable section
open scoped Classical Topology
open Set TopologicalSpace
namespace CompactLascar

universe u
variable {G I : Type u} {H : I → Type u}
variable [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G] [IsTopologicalGroup G]
variable [∀ j, Group (H j)] [∀ j, MetricSpace (H j)] [∀ j, CompactSpace (H j)]
variable [∀ j, IsTopologicalGroup (H j)]
variable [∀ j, IsIsometricSMul (H j) (H j)] [∀ j, IsIsometricSMul (H j)ᵐᵒᵖ (H j)]
variable (π : Maps G H)

set_option maxHeartbeats 1000000 in
theorem simpleLascarRealization_of_pool
    (hc : ∀ i, Continuous (π i)) (ho : ∀ i, IsOpen (connectedComponent (1 : H i)))
    (hn : ∀ i, ∃ y ∈ connectedComponent (1 : H i), y ≠ 1)
    (detect : Detects π)
    {B : Set (Set G)} (basis : IsTopologicalBasis B) :
    SimpleLascarRealization.{u} G (max Cardinal.aleph0 (Cardinal.mk B)) := by
  obtain ⟨J,indep,ker⟩ := select_quotients hc detect
  let p := subfamily π J
  let K := Subgroup.connectedComponentOfOne G
  let L (i : J) := Subgroup.connectedComponentOfOne (H i.val)
  have component (i : J) (x : K) : p i x.val ∈ L i := by
    change π i.val x.val ∈ connectedComponent (1 : H i.val)
    have h := (hc i.val).image_connectedComponent_subset (1 : G) ⟨x.val,x.property,rfl⟩
    simpa only [map_one] using h
  let q : K →* ((i : J) → L i) :=
    { toFun := fun x i => ⟨p i x.val,component i x⟩
      map_one' := by
        funext i
        exact Subtype.ext (map_one (p i))
      map_mul' := fun x y => by
        funext i
        exact Subtype.ext (map_mul (p i) x.val y.val) }
  have cq : Continuous q := continuous_pi fun i =>
    ((hc i.val).comp continuous_subtype_val).subtype_mk _
  have surj : Function.Surjective q := by
    intro y
    obtain ⟨x,hx,eq⟩ := indep (fun i => (y i).val) (fun i => (y i).property)
    exact ⟨⟨x,hx⟩,funext fun i => Subtype.ext (eq i)⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  have oq := open_of_open_range q cq (by rw [Set.range_eq_univ.mpr surj]; exact isOpen_univ)
  let C := (fun U : Set G => (Subtype.val : K → G) ⁻¹' U) '' B
  have cbasis : IsTopologicalBasis C := basis.induced Subtype.val
  have sizeC : Cardinal.mk C ≤ Cardinal.mk B := Cardinal.mk_image_le
  let : ∀ i : J, Nontrivial (L i) := fun i => by
    obtain ⟨y,hy,yn⟩ := hn i.val
    exact ⟨⟨⟨y,hy⟩,1,fun h => yn (congrArg Subtype.val h)⟩⟩
  have sizeJ : Cardinal.mk J ≤ max Cardinal.aleph0 (Cardinal.mk B) :=
    product_quotient_index_card_bound (q := q) ⟨surj,cq,oq⟩ (1 : K) cbasis
      (le_max_left _ _) (sizeC.trans (le_max_right _ _))
  let nets := compactCoordinateNets (fun i : J => H i.val)
  have openP : OpenProjections p :=
    open_projections_of_components (π := p) (fun i => hc i.val) (fun i => ho i.val) indep
  have marks := marker_card_bound (g := nets) (π := p) (fun i => hc i.val) basis
    (le_max_left _ _) sizeJ (le_max_right _ _)
  exact simpleLascarRealization_of_coordinates standardMesh_rapid (g := nets)
    (fun i => hc i.val) ker openP _ (le_max_left _ _) sizeJ marks

end CompactLascar
