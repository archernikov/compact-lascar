module

public import CompactLascarProof.DiagramLanguage
public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section


/-! Finite alphabet labels and naming equations in Mathlib's
first-order ultraproduct. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Filter
namespace CompactLascar

variable {ι : Type*} {W : ι → Type*} (F : Ultrafilter ι)

abbrev UltraCarrier := (F : Filter ι).Product W

def ultraRep (x : UltraCarrier (W := W) F) : ∀ i, W i :=
  (Quotient.exists_rep x).choose

theorem ultraRep_eq (x : UltraCarrier (W := W) F) :
    (ultraRep F x : UltraCarrier (W := W) F) = x :=
  (Quotient.exists_rep x).choose_spec

theorem ultraRep_distinct {x y : UltraCarrier (W := W) F} (ne : x ≠ y) :
    ∀ᶠ i in (F : Filter ι), ultraRep F x i ≠ ultraRep F y i := by
  apply F.eventually_not.mpr
  intro h
  exact ne ((ultraRep_eq F x).symm.trans ((Quotient.sound h).trans (ultraRep_eq F y)))

theorem ultra_relMap {L : Language} [∀ i, L.Structure (W i)] [∀ i, Nonempty (W i)]
    {n : ℕ} (r : L.Relations n) (a : Fin n → UltraCarrier (W := W) F) :
    Language.Structure.RelMap r a ↔
      ∀ᶠ i in (F : Filter ι), Language.Structure.RelMap r (fun j => ultraRep F (a j) i) := by
  have h := Language.Ultraproduct.realize_formula_cast (u := F)
    (r.formula (fun j : Fin n => Language.Term.var j)) (fun j => ultraRep F (a j))
  simp only [Language.Formula.realize_rel,Language.Term.realize_var] at h
  simpa only [ultraRep_eq] using! h

variable {G I : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [TopologicalSpace G]
variable [∀ j, Group (H j)] [∀ j, MetricSpace (H j)]
variable {g : FamilyNets M H} {π : Maps G H}
variable (d : ∀ i, Functions (W i)) (A : ∀ i, Many (W i) H) (t : ∀ i, W i → G)

def ultraFunctions : Functions (UltraCarrier (W := W) F) := fun n k x =>
  letI : ∀ i, (diagramLanguage g π).Structure (W i) := fun i =>
    diagramStructure g π (d i) (A i) (t i)
  Language.Structure.funMap (show (diagramLanguage g π).Functions 1 from ⟨n,k⟩) fun _ => x

theorem ultraFunctions_eq (n : ℕ) (k : Fin n) (x y : UltraCarrier (W := W) F) :
    ultraFunctions (g := g) (π := π) F d A t n k x = y ↔
      ∀ᶠ i in (F : Filter ι), d i n k (ultraRep F x i) = ultraRep F y i := by
  let : ∀ i, (diagramLanguage g π).Structure (W i) := fun i =>
    diagramStructure g π (d i) (A i) (t i)
  have h := Language.Ultraproduct.funMap_cast (u := F)
    (show (diagramLanguage g π).Functions 1 from ⟨n,k⟩) (fun _ => ultraRep F x)
  simp only [ultraRep_eq] at h
  change ultraFunctions (g := g) (π := π) F d A t n k x =
    ((fun i => d i n k (ultraRep F x i)) : UltraCarrier (W := W) F) at h
  rw [h]
  conv_lhs => rw [← ultraRep_eq F y]
  exact Quotient.eq

theorem ultraNames (n : ℕ) (x y : UltraCarrier (W := W) F) :
    ∀ᶠ i in (F : Filter ι),
      names (d i) n (ultraRep F x i) (ultraRep F y i) ↔
        names (ultraFunctions (g := g) (π := π) F d A t) n x y := by
  have eq : names (ultraFunctions (g := g) (π := π) F d A t) n x y ↔
      ∀ᶠ i in (F : Filter ι), names (d i) n (ultraRep F x i) (ultraRep F y i) := by
    unfold names
    rw [Ultrafilter.eventually_exists_iff]
    exact exists_congr (fun k => ultraFunctions_eq F d A t n k x y)
  by_cases h : names (ultraFunctions (g := g) (π := π) F d A t) n x y
  · exact (eq.mp h).mono (fun _ hi => iff_of_true hi h)
  · exact (F.eventually_not.mpr (fun hn => h (eq.mpr hn))).mono (fun _ hi => iff_of_false hi h)

variable [∀ i, LinearOrder (W i)]

omit [TopologicalSpace G] in
theorem ultraLabel_exists (m : ∀ i, Diagram g π whole (d i) (A i) (t i))
    (j : I) (n : ℕ) (x y : UltraCarrier (W := W) F) :
    ∃ h : ↥((g j).alphabet n), ∀ᶠ i in (F : Filter ι),
      A i j n (ultraRep F x i) (ultraRep F y i) = h.val := by
  apply Ultrafilter.eventually_exists_iff.mp
  exact Eventually.of_forall fun i =>
    ⟨⟨_, (m i).mem j n _ _ trivial trivial⟩,rfl⟩

def ultraLabels (m : ∀ i, Diagram g π whole (d i) (A i) (t i)) :
    Many (UltraCarrier (W := W) F) H :=
  fun j n x y => (ultraLabel_exists F d A t m j n x y).choose.val

omit [TopologicalSpace G] in
theorem ultraLabels_eventually (m : ∀ i, Diagram g π whole (d i) (A i) (t i))
    (j : I) (n : ℕ) (x y : UltraCarrier (W := W) F) :
    ∀ᶠ i in (F : Filter ι), A i j n (ultraRep F x i) (ultraRep F y i) =
      ultraLabels F d A t m j n x y :=
  (ultraLabel_exists F d A t m j n x y).choose_spec

end CompactLascar
