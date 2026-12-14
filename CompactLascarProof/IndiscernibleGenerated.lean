module

public import CompactLascarProof.GeneratedTransport

@[expose] public section


/-! Indiscernibility gives compatible intersections of generated row
pieces, preserves phases, and fixes terms over the base. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

variable {V α : Type*}
variable {f : Functions V}

theorem GeneratedBy.single {a : α → V} {x : V} (hx : GeneratedBy f a x) :
    ∃ i : α, GeneratedBy f (fun _ : Unit => a i) x := by
  induction hx with
  | parameter i => exact ⟨i,.parameter ()⟩
  | apply _ k j ih =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨i,.apply hi k j⟩

section Diagram
variable {G I : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {U : Many V H} {t : V → G}
variable {β : Type} [Finite β] {C : Set V} {b : ℕ → β → V}

abbrev DiagramRow (f : Functions V) (U : Many V H) (t : V → G) (C : Set V) (b : ℕ → β → V) :=
  @FormulaIndiscernible (diagramLanguage g π) V β (diagramStructure g π f U t) C b

theorem indiscTerm_overlap (row : DiagramRow (g := g) (π := π) f U t C b)
    (i j : ℕ) (s r : DiagramTerm g π β)
    (eq : evalDiagramTerm f U t (b i) s = evalDiagramTerm f U t (b j) r) :
    evalDiagramTerm f U t (b 0) s = evalDiagramTerm f U t (b 0) r := by
  let := diagramStructure g π f U t
  have toZero (s r : DiagramTerm g π β) {i j : ℕ} (lt : i < j)
      (h : s.realize (b i) = r.realize (b j)) :
      s.realize (b 0) = r.realize (b 0) := by
    have move {k l : ℕ} (kl : k < l) : s.realize (b k) = r.realize (b l) := by
      have test := (row.pair lt kl).term_eq (s.relabel Sum.inl) (r.relabel Sum.inr)
      simp only [Term.realize_relabel,Sum.elim_comp_inl,Sum.elim_comp_inr] at test
      exact test.mp h
    have same : s.realize (b 1) = r.realize (b 1) :=
      (move (show 1 < 2 by decide)).trans
        ((move (show 0 < 2 by decide)).symm.trans (move (show 0 < 1 by decide)))
    exact ((row.single 1 0).term_eq s r).mp same
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact toZero s r lt eq
  · exact ((row.single i 0).term_eq s r).mp eq
  · exact (toZero r s gt eq.symm).symm

theorem indiscTerm_fixes (row : DiagramRow (g := g) (π := π) f U t C b)
    {x : V} (hx : GeneratedBy f (Subtype.val : C → V) x)
    (s : DiagramTerm g π β) (eq : evalDiagramTerm f U t (b 0) s = x) (i : ℕ) :
    evalDiagramTerm f U t (b i) s = x := by
  let := diagramStructure g π f U t
  obtain ⟨c,hc⟩ := hx.single
  obtain ⟨r,hr⟩ := (generatedBy_iff_term (g := g) (π := π) (U := U) (t := t) x).mp hc
  have test := (row.withPoint 0 i c.property).term_eq (s.relabel Sum.inl) (r.relabel Sum.inr)
  simp only [Term.realize_relabel,Sum.elim_comp_inl,Sum.elim_comp_inr] at test
  exact (test.mp (eq.trans hr.symm)).trans hr

variable [LinearOrder V] [T2Space G]
variable [CompactSpace (Y g π)] [TotallyDisconnectedSpace (Y g π)]

theorem indiscTerm_phase (m : Diagram g π whole f U t)
    (row : DiagramRow (g := g) (π := π) f U t C b)
    (s : DiagramTerm g π β) (i : ℕ) :
    t (evalDiagramTerm f U t (b i) s) = t (evalDiagramTerm f U t (b 0) s) := by
  let := diagramStructure g π f U t
  apply phase_constant_of_pair_indiscernible m (fun i => s.realize (b i)) _ i
  intro i j k l ij kl marker
  have eq := sameFormulaType_pairCode m (row.pair ij kl) (s.relabel Sum.inl) (s.relabel Sum.inr)
  simp only [Term.realize_relabel,Sum.elim_comp_inl,Sum.elim_comp_inr] at eq
  rw [eq]

end Diagram
end CompactLascar
