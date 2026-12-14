module

public import CompactLascarProof.DiagramLimit
public import CompactLascarProof.UltraproductObservations
public import CompactLascarProof.PairCodeLimit

@[expose] public section


/-! Closure of the admissible class under first-order ultraproducts. -/
noncomputable section
open scoped Classical FirstOrder Topology
open FirstOrder Filter
namespace CompactLascar

variable {ι G I : Type*} {W : ι → Type*} {H : I → Type*} {M : Mesh}
variable [∀ i, LinearOrder (W i)] [∀ i, Nonempty (W i)]
variable [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
variable [∀ j, Group (H j)] [∀ j, MetricSpace (H j)]
variable [∀ j, IsIsometricSMul (H j) (H j)] [∀ j, IsIsometricSMul (H j)ᵐᵒᵖ (H j)]
variable {g : FamilyNets M H} {π : Maps G H}
variable (F : Ultrafilter ι)
variable {d : ∀ i, Functions (W i)} {A : ∀ i, Many (W i) H} {t : ∀ i, W i → G}
variable (pieces : ∀ i, Diagram g π whole (d i) (A i) (t i))

@[instance_reducible]
def ultraStructure : (diagramLanguage g π).Structure (UltraCarrier (W := W) F) :=
  letI : ∀ i, (diagramLanguage g π).Structure (W i) := fun i =>
    diagramStructure g π (d i) (A i) (t i)
  inferInstance

theorem ultraproduct_admissible [LinearOrder (UltraCarrier (W := W) F)]
    (hc : ∀ j, Continuous (π j)) :
    ∃ u : UltraCarrier (W := W) F → G,
      Diagram g π whole (ultraFunctions (g := g) (π := π) F d A t)
        (ultraLabels F d A t pieces) u ∧
      ultraStructure (g := g) (π := π) F (d := d) (A := A) (t := t) =
        diagramStructure g π (ultraFunctions (g := g) (π := π) F d A t)
          (ultraLabels F d A t pieces) u := by
  let V := UltraCarrier (W := W) F
  let f := ultraFunctions (g := g) (π := π) F d A t
  let U := ultraLabels F d A t pieces
  have obs : ObservedLimit F (ultraRep F) f U d A :=
    ⟨fun _ _ => ultraRep_distinct F, ultraNames F d A t, ultraLabels_eventually F d A t pieces⟩
  obtain ⟨u,m,hu⟩ := diagram_limit F (ultraRep F) t obs pieces hc
  refine ⟨u,m,?_⟩
  let : ∀ i, (diagramLanguage g π).Structure (W i) := fun i =>
    diagramStructure g π (d i) (A i) (t i)
  apply Language.Structure.ext
  · funext n s a
    cases n with
    | zero => exact Empty.elim s
    | succ n =>
      cases n with
      | zero =>
        have aa : a = fun _ => a 0 := funext fun k => congrArg a (Fin.eq_zero k)
        conv_lhs => rw [aa]
        rfl
      | succ n => exact Empty.elim s
  · funext n s a
    match n with
    | 0 => exact PEmpty.elim s
    | 1 => exact PEmpty.elim s
    | 2 =>
      change LabelSymbol g ⊕ Marker g π at s
      apply propext
      have tr := ultra_relMap (L := diagramLanguage g π) F (n := 2) s a
      rcases s with j | c
      · refine tr.trans ?_
        have labs := ultraLabels_eventually F d A t pieces j.1 j.2.1 (a 0) (a 1)
        change (∀ᶠ i in (F : Filter ι),
          A i j.1 j.2.1 (ultraRep F (a 0) i) (ultraRep F (a 1) i) = j.2.2.val) ↔
            U j.1 j.2.1 (a 0) (a 1) = j.2.2.val
        constructor
        · intro obs
          obtain ⟨i,eq₁,eq₂⟩ := (labs.and obs).exists
          exact eq₁.symm.trans eq₂
        · intro eq
          exact labs.mono (fun _ hi => hi.trans eq)
      · refine tr.trans ?_
        let p (i : ι) := code (A i) (t i) (ultraRep F (a 0) i) (ultraRep F (a 1) i)
        let q := code U u (a 0) (a 1)
        change (∀ᶠ i in (F : Filter ι), Holds c (p i)) ↔ Holds c q
        apply holds_limit_iff _ _ _ (fun i => (pieces i).belongs trivial trivial) (m.belongs trivial trivial) _ c
        exact pairCode_tendsto _ _ _
          (fun j n => ultraLabels_eventually F d A t pieces j n (a 0) (a 1))
          (phase_limit_ratio F (fun i x => t i (ultraRep F x i)) u hu (a 0) (a 1))
    | _+3 => exact PEmpty.elim s

end CompactLascar
