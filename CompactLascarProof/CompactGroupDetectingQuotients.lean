module

public import CompactLascarProof.UnitaryPointSeparation
public import CompactLascarProof.UnitarySupplementProper
public import CompactLascarProof.CompactLinearIdentityOpen
public import CompactLascarProof.ComponentSupplementQuotient
public import CompactLascarProof.QuotientDetectorTransfer
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section


/-! Detect each nontrivial closed connected normal subgroup using
a compact metrizable quotient whose identity component is its image. -/
noncomputable section
open scoped Classical Matrix Matrix.Norms.Operator Topology
open Set
namespace CompactLascar

variable {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [CompactSpace G] [IsTopologicalGroup G]

theorem compactGroup_hasDetectingQuotients : HasDetectingQuotients G := by
  intro N normal closed conn nt
  obtain ⟨x,hx,ne⟩ := nt
  obtain ⟨n,r,det,cr⟩ := exists_unitary_matrix_detector ne
  let R := r.range
  let s : G →* R := r.rangeRestrict
  have surj : Function.Surjective s := r.rangeRestrict_surjective
  have cs : Continuous s := (cr.subtype_mk _).subtype_mk _
  let : CompactSpace R := surj.compactSpace cs
  let ρ : R →* unitary (ComplexMat (Fin n)) := r.range.subtype
  have cρ : Continuous (unitaryValue ρ) := continuous_subtype_val.comp continuous_subtype_val
  have jρ : Function.Injective (unitaryValue ρ) := Subtype.val_injective.comp Subtype.val_injective
  let P := N.map s
  have pclosed : IsClosed (P : Set R) := (closed.isCompact.image cs).isClosed
  have pconn : IsConnected (P : Set R) := conn.image s cs.continuousOn
  let : N.Normal := normal
  let : P.Normal := Subgroup.Normal.map normal s surj
  have pnt : ∃ y ∈ P, y ≠ 1 :=
    ⟨s x,⟨x,hx,rfl⟩,fun h => det (congrArg Subtype.val h)⟩
  let B := unitarySupplement ρ cρ P pclosed
  let : B.Normal := unitarySupplement_normal ρ cρ P pclosed jρ
  have bc := unitarySupplement_closed ρ cρ P pclosed
  have eq := unitarySupplement_sup_identityComponent ρ cρ P pclosed jρ pconn
  have rel (y : R) (hy : y ∈ Subgroup.connectedComponentOfOne R) :
      ∃ p ∈ P, ∃ b ∈ B, y = p*b := by
    obtain ⟨p,hp,b,hb,e⟩ := Subgroup.mem_sup_of_normal_right.mp (eq.symm ▸ hy)
    exact ⟨p,hp,b,hb,e.symm⟩
  have ho : IsOpen (connectedComponent (1 : R)) :=
    compactLinear_identityComponent_open (unitaryAsUnits ρ) cρ jρ
  let : SecondCountableTopology (ComplexMat (Fin n)) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  let : SecondCountableTopology R := (cρ.isClosedEmbedding jρ).isEmbedding.secondCountableTopology
  obtain ⟨metric,op,won,onto⟩ := detect_connected_of_supplement P B bc ho rel
    (unitarySupplement_proper ρ cρ P pclosed jρ pconn pnt)
  let H := R ⧸ B
  let := metric
  let q : G →* H := (QuotientGroup.mk' B).comp s
  have cq : Continuous q := QuotientGroup.continuous_mk.comp cs
  have sq : Function.Surjective q := QuotientGroup.mk_surjective.comp surj
  have m : ∃ y ∈ N, q y ≠ 1 := by
    obtain ⟨p,⟨y,hy,rfl⟩,h⟩ := won
    exact ⟨y,hy,h⟩
  have f (y : H) (hy : y ∈ connectedComponent (1 : H)) : ∃ p ∈ N, q p = y := by
    obtain ⟨p,⟨z,hz,rfl⟩,e⟩ := onto y hy
    exact ⟨z,hz,e⟩
  exact transfer_metric_detector q cq sq op N conn m f

end CompactLascar
