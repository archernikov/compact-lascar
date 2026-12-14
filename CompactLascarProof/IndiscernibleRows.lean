module

public import CompactLascarProof.Statement
public import CompactLascarProof.DiagramLanguage
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Data.Fintype.Sum
public import CompactLascarProof.IndiscerniblePhases

@[expose] public section


/-! Formula indiscernibility controls unary terms and ordered pair
codes in the diagram language. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

variable {L : Language} {V α β : Type*} [L.Structure V]

theorem SameFormulaType.term_eq {a b : α → V} (h : SameFormulaType L a b) (s t : L.Term α) :
    s.realize a = t.realize a ↔ s.realize b = t.realize b := by
  simpa only [Formula.realize_equal] using h (s.equal t)

section Rows
variable {β : Type} [Finite β] {C : Set V} {b : ℕ → β → V}

theorem FormulaIndiscernible.single (h : FormulaIndiscernible L C b) (i j : ℕ) :
    SameFormulaType L (b i) (b j) :=
  h (fun _ => i) (fun _ => j) (fun _ _ => iff_of_false (lt_irrefl _) (lt_irrefl _))
    (b i) (b j) (fun u => .inr ⟨u,rfl,rfl⟩)

theorem FormulaIndiscernible.pair (h : FormulaIndiscernible L C b) {i j k l : ℕ}
    (ij : i < j) (kl : k < l) :
    SameFormulaType L (Sum.elim (b i) (b j)) (Sum.elim (b k) (b l)) := by
  let := Fintype.ofFinite β
  let p : β ⊕ β → ℕ := Sum.elim (fun _ => i) (fun _ => j)
  let q : β ⊕ β → ℕ := Sum.elim (fun _ => k) (fun _ => l)
  apply h p q
  · intro u v
    cases u <;> cases v <;> simp [p,q,ij,kl,ij.not_gt,kl.not_gt]
  · intro u
    rcases u with y | y <;> exact .inr ⟨y,rfl,rfl⟩

theorem FormulaIndiscernible.withPoint (h : FormulaIndiscernible L C b)
    (i j : ℕ) {c : V} (hc : c ∈ C) :
    SameFormulaType L (Sum.elim (b i) (fun _ : Unit => c)) (Sum.elim (b j) (fun _ : Unit => c)) := by
  let := Fintype.ofFinite β
  apply h (fun _ => i) (fun _ => j) (fun _ _ => iff_of_false (lt_irrefl _) (lt_irrefl _))
  intro u
  rcases u with y | y
  · exact .inr ⟨y,rfl,rfl⟩
  · exact .inl ⟨hc,rfl⟩

end Rows

section Diagram
variable {G I V α : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [TopologicalSpace G] [T2Space G] [LinearOrder V]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {f : Functions V} {U : Many V H} {t : V → G}
variable [CompactSpace (Y g π)] [TotallyDisconnectedSpace (Y g π)]

theorem sameFormulaType_pairCode (m : Diagram g π whole f U t) {a b : α → V}
    (h : @SameFormulaType (diagramLanguage g π) V α (diagramStructure g π f U t) a b)
    (s r : (diagramLanguage g π).Term α) :
    letI := diagramStructure g π f U t
    code U t (s.realize a) (r.realize a) = code U t (s.realize b) (r.realize b) := by
  let := diagramStructure g π f U t
  apply code_eq_of_markers (m.belongs trivial trivial) (m.belongs trivial trivial)
  intro marker
  let R : (diagramLanguage g π).Relations 2 := Sum.inr marker
  have eq := h (Relations.formula₂ (L := diagramLanguage g π) R s r)
  have ea := Formula.realize_rel₂ (L := diagramLanguage g π) (R := R) (t₁ := s) (t₂ := r) (v := a)
  have eb := Formula.realize_rel₂ (L := diagramLanguage g π) (R := R) (t₁ := s) (t₂ := r) (v := b)
  exact ea.symm.trans (eq.trans eb)

end Diagram
end CompactLascar
