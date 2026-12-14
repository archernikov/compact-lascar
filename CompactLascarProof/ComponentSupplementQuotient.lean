module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Metrizable.Urysohn

@[expose] public section


/-! A compact group with an open identity component has a quotient
detected by a connected factor of a supplement decomposition. -/
noncomputable section
open scoped Classical Topology
open Set TopologicalSpace
namespace CompactLascar

variable {R : Type*} [Group R] [TopologicalSpace R] [T2Space R]
  [CompactSpace R] [IsTopologicalGroup R]

omit [T2Space R] [CompactSpace R] in
theorem component_map_open_subgroup {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (q : R →* H) (cont : Continuous q) (openQ : IsOpenMap q)
    (openR : IsOpen (connectedComponent (1 : R))) :
    (Subgroup.connectedComponentOfOne R).map q = Subgroup.connectedComponentOfOne H := by
  let S := (Subgroup.connectedComponentOfOne R).map q
  have os : IsOpen (S : Set H) := openQ _ openR
  let O : OpenSubgroup H := ⟨S,os⟩
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    change q x ∈ connectedComponent (1 : H)
    rw [← map_one q]
    exact cont.image_connectedComponent_subset 1 ⟨x,hx,rfl⟩
  · intro y hy
    exact isPreconnected_connectedComponent.subset_isClopen
      ⟨O.isClosed,O.isOpen⟩ ⟨1,mem_connectedComponent,S.one_mem⟩ hy

omit [T2Space R] [CompactSpace R] in
theorem detect_connected_of_supplement
    [SecondCountableTopology R] (P B : Subgroup R) [B.Normal]
    (closed : IsClosed (B : Set R))
    (openR : IsOpen (connectedComponent (1 : R)))
    (rel : ∀ x ∈ Subgroup.connectedComponentOfOne R, ∃ p ∈ P, ∃ b ∈ B, x = p*b)
    (proper : ∃ p ∈ P, p ∉ B) :
    let H := R ⧸ B
    let q := QuotientGroup.mk' B
    MetrizableSpace H ∧ IsOpen (connectedComponent (1 : H)) ∧
      (∃ p ∈ P, q p ≠ 1) ∧
      ∀ y ∈ connectedComponent (1 : H), ∃ p ∈ P, q p = y := by
  let H := R ⧸ B
  let q := QuotientGroup.mk' B
  let : IsClosed (B : Set R) := closed
  have eq := component_map_open_subgroup q QuotientGroup.continuous_mk
    QuotientGroup.isOpenMap_coe openR
  refine ⟨inferInstanceAs (MetrizableSpace H),?_,?_,?_⟩
  · rw [← show ((Subgroup.connectedComponentOfOne R).map q : Set H) =
        connectedComponent (1 : H) from congrArg SetLike.coe eq]
    exact QuotientGroup.isOpenMap_coe _ openR
  · obtain ⟨p,hp,hpn⟩ := proper
    exact ⟨p,hp,fun eq => hpn ((QuotientGroup.eq_one_iff p).mp eq)⟩
  · intro y hy
    have hy' : y ∈ (Subgroup.connectedComponentOfOne R).map q :=
      eq.symm ▸ (show y ∈ Subgroup.connectedComponentOfOne H from hy)
    obtain ⟨x,hx,rfl⟩ := hy'
    obtain ⟨p,hp,b,hb,rfl⟩ := rel x hx
    have hb' : q b = 1 := (QuotientGroup.eq_one_iff b).mpr hb
    exact ⟨p,hp,by rw [map_mul,hb',mul_one]⟩

end CompactLascar
