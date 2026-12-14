module

public import CompactLascarProof.SubbasisCardinality
public import CompactLascarProof.LanguageSize

@[expose] public section


/-! The pair-code topology has a subbasis consisting of single label
tests and pullbacks of a basis for the group topology. -/
noncomputable section
open scoped Classical Topology
open Set TopologicalSpace
namespace CompactLascar

universe u
variable {G I : Type u} {H : I → Type u} {M : Mesh}
variable [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {B : Set (Set G)}

abbrev Letter (g : FamilyNets M H) (j : I × ℕ) :=
  {h : H j.1 // h ∈ (g j.1).alphabet j.2}

def codeSpaceMap (p : Y g π) : ((j : I × ℕ) → Letter g j) × G :=
  (fun j => ⟨p.val.1 j.1 j.2,p.property.1 j.1 j.2⟩,p.val.2)

def codeSubbasis (B : Set (Set G)) (g : FamilyNets M H) (π : Maps G H) :
    LabelSymbol g ⊕ B → Set (Y g π)
  | .inl a => {p | p.val.1 a.1 a.2.1 = a.2.2.val}
  | .inr b => {p | p.val.2 ∈ b.val}

theorem codeSubbasis_generates (hc : ∀ i, Continuous (π i)) (basis : IsTopologicalBasis B) :
    (inferInstance : TopologicalSpace (Y g π)) = generateFrom (range (codeSubbasis B g π)) := by
  let : CompactSpace (Y g π) := isCompact_iff_compactSpace.mp (compact_Y g hc)
  let E := codeSpaceMap (g := g) (π := π)
  have con : Continuous E := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro j
      apply Continuous.subtype_mk
      exact (continuous_apply j.2).comp ((continuous_apply j.1).comp
        (continuous_fst.comp continuous_subtype_val))
    · exact continuous_snd.comp continuous_subtype_val
  have inj : Function.Injective E := by
    intro p q eq
    apply Subtype.ext
    apply Prod.ext
    · funext i n
      exact congrArg (fun xy : ((j : I × ℕ) → Letter g j) × G => (xy.1 (i,n)).val) eq
    · exact congrArg (fun z : ((j : I × ℕ) → Letter g j) × G => z.2) eq
  have induced := (con.isClosedEmbedding inj).isInducing.eq_induced
  let orig : TopologicalSpace (Y g π) := inferInstance
  have discs (j : I × ℕ) : DiscreteTopology (Letter g j) := inferInstance
  have step (j : I × ℕ) (a : Letter g j) :
      E ⁻¹' {v | v.1 j = a} = codeSubbasis B g π (.inl ⟨j.1,j.2,a⟩) := by
    ext p
    exact Subtype.ext_iff
  apply le_antisymm
  · apply le_generateFrom
    rintro _ ⟨a,rfl⟩
    rcases a with a | b
    · rw [← step (a.1,a.2.1) a.2.2]
      exact (isOpen_discrete ({a.2.2} : Set (Letter g (a.1,a.2.1)))).preimage
        ((continuous_apply _).comp (continuous_fst.comp con))
    · exact (basis.isOpen b.property).preimage (continuous_snd.comp con)
  · change generateFrom (range (codeSubbasis B g π)) ≤ orig
    rw [show orig = TopologicalSpace.induced E inferInstance from induced]
    apply continuous_iff_le_induced.mp
    let : TopologicalSpace (Y g π) := generateFrom (range (codeSubbasis B g π))
    apply Continuous.prodMk
    · apply continuous_pi
      intro j
      have localBasis := isTopologicalBasis_singletons (Letter g j)
      apply localBasis.continuous_iff.mpr
      rintro s ⟨a,rfl⟩
      change IsOpen (E ⁻¹' {v | v.1 j = a})
      rw [step j a]
      exact isOpen_generateFrom_of_mem (Set.mem_range_self _)
    · apply basis.continuous_iff.mpr
      intro b hb
      change IsOpen (codeSubbasis B g π (.inr ⟨b,hb⟩))
      exact isOpen_generateFrom_of_mem (Set.mem_range_self _)

theorem marker_card_bound (hc : ∀ i, Continuous (π i)) (basis : IsTopologicalBasis B)
    {κ : Cardinal.{u}} (infinite : Cardinal.aleph0 ≤ κ)
    (coords : Cardinal.mk I ≤ κ) (groupBasis : Cardinal.mk B ≤ κ) :
    Cardinal.mk (Marker g π) ≤ κ := by
  let : CompactSpace (Y g π) := isCompact_iff_compactSpace.mp (compact_Y g hc)
  have h := clopen_card_le_subbasis (codeSubbasis B g π) (codeSubbasis_generates hc basis)
  apply h.trans
  apply max_le infinite
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  exact (add_le_add (labelSymbol_card_bound infinite coords) groupBasis).trans_eq
    ((Cardinal.add_eq_max infinite).trans (max_self κ))

end CompactLascar
