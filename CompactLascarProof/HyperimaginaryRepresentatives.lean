module

public import CompactLascarProof.HyperimaginaryOrbitType
public import CompactLascarProof.RealTupleOrbitAvoidance
public import CompactLascarProof.BoundedRealGeneration
public import CompactLascarProof.SmallGeneratedSets

@[expose] public section


/-! Representatives of small hyperimaginary families can be chosen to
avoid any prescribed small set of unbounded generated real elements. -/
noncomputable section
open scoped Classical FirstOrder
open Set FirstOrder Language
namespace CompactLascar

universe u
variable {G I : Type u} {H : I → Type u} {M : Mesh}
variable [Group G] [TopologicalSpace G] [∀ j, Group (H j)] [∀ j, MetricSpace (H j)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {V : Type (u+1)} [LinearOrder V] [Nonempty V]
variable {f : Functions V} {U : Many V H} {t : V → G}
variable {P : Type (u+1)}

abbrev diagramHyperConstraint (g : FamilyNets M H) (π : Maps G H) (f : Functions V)
    (U : Many V H) (t : V → G) (P : Type (u+1)) :=
  @HyperClassConstraint.{0,u,u+1,u,u+1} (diagramLanguage g π) V
    (diagramStructure g π f U t) P

set_option maxHeartbeats 1500000 in
omit [LinearOrder V] in
theorem exists_hyperRepresentatives_avoiding
    (sat : @TupleSaturated (diagramLanguage g π) V (diagramStructure g π f U t)
      requestCardinal.{u}) (card : Cardinal.mk V = requestCardinal.{u})
    (small : Small.{u} P) (a : P → V)
    {J : Type*} (C : J → diagramHyperConstraint g π f U t P)
    (source : letI := diagramStructure g π f U t; ∀ i j, (C i).representative j = a ((C i).positions j))
    (D : Set V) (smallD : Small.{u} D) :
    letI := diagramStructure g π f U t
    let K := fixingSubgroup (languageAutomorphisms (diagramLanguage g π) V)
      (Set.range (fun i => (C i).point))
    ∃ σ : K, ∀ z ∈ D, GeneratedBy f (fun i => σ.val • a i) z →
      Small.{u} (MulAction.orbit K z) := by
  let L := diagramLanguage g π
  let := diagramStructure g π f U t
  let K := fixingSubgroup (languageAutomorphisms L V) (Set.range (fun i => (C i).point))
  let A := Set.range a ∪ D
  let : Small.{u} P := small
  let : Small.{u} (Set.range a) := small_range a
  let : Small.{u} D := smallD
  have smallA : Small.{u} A := inferInstance
  have includeC (i : J) (j : (C i).sort.Arity) : (C i).representative j ∈ A :=
    .inl ⟨(C i).positions j,(source i j).symm⟩
  obtain ⟨τ,describes⟩ := exists_type_for_hyperimaginary_orbit sat card small a C source A includeC
  let Z := {z : D // ¬ Small.{u} (MulAction.orbit K z.val)}
  let terms : (L.Term P × Z) → L.Term P := Prod.fst
  let avoid (i : L.Term P × Z) : A := ⟨i.2.val.val,.inr i.2.val.property⟩
  obtain ⟨σ,hσ⟩ := exists_typeOrbit_avoids (H := K) sat
    (ElementaryGraph.small_card_lt smallA) (ElementaryGraph.small_card_lt small)
    τ describes terms avoid (fun i => i.2.property)
  refine ⟨σ,fun z hz hgen => ?_⟩
  by_contra unbounded
  obtain ⟨w,hw⟩ := (generatedBy_iff_term (g := g) (π := π) (U := U) (t := t) z).mp hgen
  let e := languageAutomorphismEquiv L V σ.val
  have eq : (fun i => σ.val • a i) = e ∘ a := funext fun i =>
    (languageAutomorphismEquiv_apply L V σ.val (a i)).symm
  rw [eq,HomClass.realize_term,languageAutomorphismEquiv_apply] at hw
  exact hσ (w,⟨⟨z,hz⟩,unbounded⟩) hw

set_option maxHeartbeats 1500000 in
theorem bounded_realOverHyper_generated
    [CompactSpace G] [IsTopologicalGroup G]
    [∀ j, IsIsometricSMul (H j) (H j)] [∀ j, IsIsometricSMul (H j)ᵐᵒᵖ (H j)]
    (hc : ∀ i, Continuous (π i))
    (qe : QuantifierElimination.{0,u,u+1,0} (admissibleCompanionIn.{u,u,u,u+1} g π))
    (m : Diagram g π whole f U t)
    (model : @Theory.Model _ V (diagramStructure g π f U t)
      (admissibleCompanionIn.{u,u,u,u+1} g π))
    (sat : @TupleSaturated (diagramLanguage g π) V (diagramStructure g π f U t)
      requestCardinal.{u}) (card : Cardinal.mk V = requestCardinal.{u})
    (small : Small.{u} P) (a : P → V)
    {J : Type*} (C : J → diagramHyperConstraint g π f U t P)
    (source : letI := diagramStructure g π f U t; ∀ i j, (C i).representative j = a ((C i).positions j)) :
    letI := diagramStructure g π f U t
    let K := fixingSubgroup (languageAutomorphisms (diagramLanguage g π) V)
      (Set.range (fun i => (C i).point))
    ∀ z : V, Small.{u} (MulAction.orbit K z) → GeneratedBy f a z := by
  let L := diagramLanguage g π
  let := diagramStructure g π f U t
  let A := Set.range a
  let K := fixingSubgroup (languageAutomorphisms L V) (Set.range (fun i => (C i).point))
  let R := fixingSubgroup (languageAutomorphisms L V) A
  have sub : R ≤ K := by
    intro σ hσ
    apply (mem_fixingSubgroup_iff _).mpr
    rintro _ ⟨i,rfl⟩
    change σ • Hyperimaginary.mk L V (C i).sort (C i).representative = _
    rw [Hyperimaginary.smul_mk]
    congr 1
    funext j
    exact (mem_fixingSubgroup_iff _).mp hσ _ ⟨(C i).positions j,(source i j).symm⟩
  change ∀ z : V, Small.{u} (MulAction.orbit K z) → GeneratedBy f a z
  intro z bounded
  let e (y : MulAction.orbit R z) : MulAction.orbit K z :=
    ⟨y.val,by obtain ⟨r,hr⟩ := y.property; exact ⟨⟨r.val,sub r.property⟩,hr⟩⟩
  let : Small.{u} (MulAction.orbit K z) := bounded
  have sr : Small.{u} (MulAction.orbit R z) :=
    small_of_injective (f := e) (fun _ _ eq => Subtype.ext (congrArg (fun z : MulAction.orbit K _ => z.val) eq))
  let := small
  have result := bounded_real_generated hc qe m model sat card A (small_range a) sr
  exact generatedBy_least result (fun i => by
    obtain ⟨j,hj⟩ := i.property
    rw [← hj]
    exact .parameter j) (fun n k _ h => .apply h n k)

set_option maxHeartbeats 1500000 in
theorem exists_hyperRepresentatives_intersection
    [CompactSpace G] [IsTopologicalGroup G]
    [∀ j, IsIsometricSMul (H j) (H j)] [∀ j, IsIsometricSMul (H j)ᵐᵒᵖ (H j)]
    (hc : ∀ i, Continuous (π i))
    (qe : QuantifierElimination.{0,u,u+1,0} (admissibleCompanionIn.{u,u,u,u+1} g π))
    (m : Diagram g π whole f U t)
    (model : @Theory.Model _ V (diagramStructure g π f U t)
      (admissibleCompanionIn.{u,u,u,u+1} g π))
    (sat : @TupleSaturated (diagramLanguage g π) V (diagramStructure g π f U t)
      requestCardinal.{u}) (card : Cardinal.mk V = requestCardinal.{u})
    {Q : Type (u+1)} (smallP : Small.{u} P) (smallQ : Small.{u} Q) (a : P → V) (b : Q → V)
    {J₁ J₂ : Type*} (E : J₁ → diagramHyperConstraint g π f U t P)
    (F : J₂ → diagramHyperConstraint g π f U t Q)
    (srcE : letI := diagramStructure g π f U t; ∀ i j, (E i).representative j = a ((E i).positions j))
    (srcF : letI := diagramStructure g π f U t; ∀ i j, (F i).representative j = b ((F i).positions j)) :
    letI := diagramStructure g π f U t
    let K₁ := fixingSubgroup (languageAutomorphisms (diagramLanguage g π) V)
      (Set.range (fun i => (E i).point))
    let K₂ := fixingSubgroup (languageAutomorphisms (diagramLanguage g π) V)
      (Set.range (fun i => (F i).point))
    ∃ (σ : K₁) (τ : K₂), ∀ z : V,
      GeneratedBy f (fun i => σ.val • a i) z →
      GeneratedBy f (fun j => τ.val • b j) z →
      Small.{u} (MulAction.orbit K₁ z) ∧ Small.{u} (MulAction.orbit K₂ z) := by
  let L := diagramLanguage g π
  let := diagramStructure g π f U t
  let K₁ := fixingSubgroup (languageAutomorphisms L V) (Set.range (fun i => (E i).point))
  let K₂ := fixingSubgroup (languageAutomorphisms L V) (Set.range (fun i => (F i).point))
  let D₂ := {z : V | Small.{u} (MulAction.orbit K₂ z)}
  let := smallP
  let := smallQ
  let := small_generatedBy f b
  have smallD₂ : Small.{u} D₂ := small_subset (s := {z | GeneratedBy f b z})
    (fun z hz => bounded_realOverHyper_generated hc qe m model sat card smallQ b F srcF z hz)
  obtain ⟨σ,hs⟩ := exists_hyperRepresentatives_avoiding sat card smallP a E srcE D₂ smallD₂
  let D₁ := {z : V | GeneratedBy f (fun i => σ.val • a i) z}
  obtain ⟨τ,ht⟩ := exists_hyperRepresentatives_avoiding sat card smallQ b F srcF D₁
    (small_generatedBy f (fun i => σ.val • a i))
  exact ⟨σ,τ,fun z hz₁ hz₂ => ⟨hs z (ht z hz₁ hz₂) hz₁,ht z hz₁ hz₂⟩⟩

end CompactLascar
