module

public import CompactLascarProof.FreshOrderedCopy
public import CompactLascarProof.SaturatedPhaseOrbit
public import CompactLascarProof.ElementaryRange
public import CompactLascarProof.CommonEmbedding
public import CompactLascarProof.LascarStabilizers

@[expose] public section


/-! A phase-preserving automorphism factors as the product of
stabilizers of two small elementary substructures. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe uG uI uH w
variable {G : Type uG} {I : Type uI} {H : I → Type uH} {M : Mesh}
variable [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
variable [∀ j, Group (H j)] [∀ j, MetricSpace (H j)]
variable [∀ j, IsIsometricSMul (H j) (H j)] [∀ j, IsIsometricSMul (H j)ᵐᵒᵖ (H j)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {V : Type (max uG uI uH w)} [LinearOrder V] [Nonempty V]
variable {f : Functions V} {U : Many V H} {t : V → G}
variable [CompactSpace (Y g π)] [TotallyDisconnectedSpace (Y g π)]

set_option maxHeartbeats 1000000 in
theorem saturated_phase_factor
    (hc : ∀ j, Continuous (π j))
    (qe : QuantifierElimination.{0,max uG uI uH,max uG uI uH w,0}
      (admissibleCompanionIn.{uG,uI,uH,w} g π))
    (m : Diagram g π whole f U t)
    {κ : Cardinal.{max uG uI uH w}} (large : Cardinal.aleph0 ≤ κ)
    (model : @Theory.Model _ V (diagramStructure g π f U t)
      (admissibleCompanionIn.{uG,uI,uH,w} g π))
    (sat : @TupleSaturated (diagramLanguage g π) V (diagramStructure g π f U t) κ)
    (hom : @SmallEmbeddingHomogeneous (diagramLanguage g π) V (diagramStructure g π f U t) κ)
    (S₀ : @SmallElementary (diagramLanguage g π) V (diagramStructure g π f U t) κ)
    (σ : diagramAutos (g := g) (π := π) f U t)
    (fixed : ∀ x : V, t (σ • x) = t x) :
    ∃ (N : @SmallElementary (diagramLanguage g π) V (diagramStructure g π f U t) κ)
      (τ : diagramAutos (g := g) (π := π) f U t),
      (∀ x ∈ N.val, τ • x = x) ∧ (∀ x ∈ S₀.val, (τ⁻¹ * σ) • x = x) := by
  let L := diagramLanguage g π
  let := diagramStructure g π f U t
  let := model
  let S := S₀.val
  let D : Set V := S
  let B : Set V := D ∪ (fun x : V => σ • x) '' D
  have clsD (n : ℕ) (k : Fin n) (x : V) (hx : x ∈ D) : f n k x ∈ D :=
    S.toSubstructure.fun_mem (show L.Functions 1 from ⟨n,k⟩) (fun _ => x) (fun _ => hx)
  have clsB (n : ℕ) (k : Fin n) (x : V) (hx : x ∈ B) : f n k x ∈ B := by
    rcases hx with hx | ⟨y,hy,rfl⟩
    · exact Or.inl (clsD n k x hx)
    · exact Or.inr ⟨f n k y,clsD n k y hy,diagramAutomorphism_fun σ n k y⟩
  let fD := closedPieceFunctions D clsD
  let UD := closedPieceLabels D U
  let tD := closedPiecePhases D t
  let fB := closedPieceFunctions B clsB
  let UB := closedPieceLabels B U
  let tB := closedPiecePhases B t
  have mD := diagram_closedPiece m D clsD
  have smallD : Cardinal.mk D < κ := S₀.property
  have smallB : Cardinal.mk B < κ :=
    (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt large smallD
      (Cardinal.mk_image_le.trans_lt smallD))
  have smallBD : Cardinal.mk (B ⊕ D) < κ := by
    simp only [Cardinal.mk_sum,Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt large smallB smallD
  have smallDD : Cardinal.mk (D ⊕ D) < κ := by
    simp only [Cardinal.mk_sum,Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt large smallD smallD
  obtain ⟨q,j,left⟩ := saturated_fresh_ordered_copy hc qe m mD model sat B clsB smallBD
  obtain ⟨p,_⟩ := canonical_ordered_amalgam mD mD
  let l₀ : D ↪ B := ⟨fun x => ⟨x.val,Or.inl x.property⟩,fun _ _ h => Subtype.ext (congrArg (fun x : B => x.val) h)⟩
  let l₁ : D ↪ B := ⟨fun x => ⟨σ • x.val,Or.inr ⟨x.val,x.property,rfl⟩⟩,
    fun x y h => by
      apply Subtype.ext
      have eq : σ.val x.val = σ.val y.val := congrArg Subtype.val h
      exact σ.val.injective eq⟩
  let r : D ↪ D := Function.Embedding.refl _
  let i₀ := orderedAmalgamEmbedding p q l₀ r
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  let i₁ := orderedAmalgamEmbedding p q l₁ r
    (fun n k x => Subtype.ext (diagramAutomorphism_fun σ n k x.val))
    (fun _ _ _ => rfl) (fun i n x y => diagramAutomorphism_label m σ i n x.val y.val)
    (fun _ _ _ _ => rfl) (fun x => fixed x.val) (fun _ => rfl)
  let := diagramStructure g π q.functions q.labels (Sum.elim tB tD)
  let := diagramStructure g π p.functions p.labels (Sum.elim tD tD)
  obtain ⟨τ,hτ⟩ := hom (D ⊕ D) smallDD (j.comp i₀) (j.comp i₁)
  have hRight (x : D) : τ • j (.inr x) = j (.inr x) := hτ (.inr x)
  have hLeft (x : D) : τ • j (.inl (l₀ x)) = j (.inl (l₁ x)) := hτ (.inl x)
  let rawD := diagramStructure g π fD UD tD
  let := rawD
  let rEmb : @Language.Embedding L D (B ⊕ D) (diagramStructure g π fD UD tD)
      (diagramStructure g π q.functions q.labels (Sum.elim tB tD)) :=
    diagramEmbedding ⟨Sum.inr,Sum.inr_injective⟩ q.functions q.labels (Sum.elim tB tD)
      (fun n k x => (q.rightFun n k x).symm)
      (fun x y => Prod.ext (funext fun i => funext fun n => q.rightLabel i n x y) rfl)
  let qEmb := j.comp rEmb
  let incl := closedPieceInclusion (g := g) (π := π) (U := U) (t := t) D clsD
  let sourceIncl : @Language.Embedding L D V (ElementarySubstructure.inducedStructure S)
      (diagramStructure g π f U t) :=
    @Language.ElementaryEmbedding.toEmbedding L D V (ElementarySubstructure.inducedStructure S)
      (diagramStructure g π f U t) S.subtype
  have structEq : ElementarySubstructure.inducedStructure S = rawD :=
    @structures_eq_of_common_embedding L D V (diagramStructure g π f U t)
      (ElementarySubstructure.inducedStructure S) rawD sourceIncl incl (fun _ => rfl)
  have smodel : @Theory.Model L D (ElementarySubstructure.inducedStructure S) (admissibleCompanionIn.{uG,uI,uH,w} g π) :=
    (S.theory_model_iff _).mpr model
  let : D ⊨ admissibleCompanionIn.{uG,uI,uH,w} g π :=
    Eq.mp (congrArg (fun s => @Theory.Model L D s (admissibleCompanionIn.{uG,uI,uH,w} g π)) structEq) smodel
  let : Nonempty D := (inferInstance : Nonempty S)
  let elementary := elementary_of_quantifierElimination qe qEmb
  let N : L.ElementarySubstructure V := elementaryRange elementary
  have nSmall : Cardinal.mk N < κ := by
    change Cardinal.mk (elementaryRange elementary) < κ
    rw [elementaryRange_card]
    exact smallD
  refine ⟨⟨N,nSmall⟩,τ,?_,?_⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := (elementaryRange_mem elementary x).mp hx
    exact hRight y
  · intro x hx
    let xD : D := ⟨x,hx⟩
    have eq := hLeft xD
    rw [left (l₀ xD),left (l₁ xD)] at eq
    change τ • x = σ • x at eq
    rw [mul_smul,← eq,inv_smul_smul]

end CompactLascar
