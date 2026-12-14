module

public import CompactLascarProof.CountableGeneratedBase

@[expose] public section


/-! Transport the countable-base intersection condition across an
embedding, using the same term representatives on both sides. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

variable {G I V W α : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {f : Functions V} {U : Many V H} {t : V → G}
variable {d : Functions W} {A : Many W H} {o : W → G}
variable {β : Type} [Finite β]

theorem diagramEmbedding_eval
    (e : @Language.Embedding (diagramLanguage g π) V W
      (diagramStructure g π f U t) (diagramStructure g π d A o))
    (a : α → V) (s : DiagramTerm g π α) :
    e (evalDiagramTerm f U t a s) = evalDiagramTerm d A o (e ∘ a) s := by
  let := diagramStructure g π f U t
  let := diagramStructure g π d A o
  exact (HomClass.realize_term e (t := s) (v := a)).symm

omit [Finite β] in
theorem indisc_shared_over_base
    (e : @Language.Embedding (diagramLanguage g π) V W
      (diagramStructure g π f U t) (diagramStructure g π d A o))
    {a : α → V} {B C : Set V}
    (small : ∀ x, GeneratedBy f a x → GeneratedBy f (Subtype.val : B → V) x →
      GeneratedBy f (Subtype.val : C → V) x)
    {c : β → V} (hc : ∀ i, c i ∈ B) {b : ℕ → β → W} (b0 : b 0 = e ∘ c) :
    ∀ x, GeneratedBy d (e ∘ a) x → GeneratedBy d (b 0) x →
      GeneratedBy d (Subtype.val : (e '' C : Set W) → W) x := by
  let := diagramStructure g π f U t
  let := diagramStructure g π d A o
  intro x ha hb
  obtain ⟨s,hs⟩ := (generatedBy_iff_term (g := g) (π := π) (U := A) (t := o) _).mp ha
  obtain ⟨r,hr⟩ := (generatedBy_iff_term (g := g) (π := π) (U := A) (t := o) _).mp hb
  let z := evalDiagramTerm f U t a s
  have ez : e z = x := (diagramEmbedding_eval e a s).trans hs
  have same : evalDiagramTerm f U t c r = z := by
    apply e.injective
    exact (diagramEmbedding_eval e c r).trans
      ((congrArg (fun bb => evalDiagramTerm d A o bb r) b0.symm).trans (hr.trans ez.symm))
  have ga : GeneratedBy f a z :=
    (generatedBy_iff_term (g := g) (π := π) (U := U) (t := t) _).mpr ⟨s,rfl⟩
  have gb : GeneratedBy f c z :=
    (generatedBy_iff_term (g := g) (π := π) (U := U) (t := t) _).mpr ⟨r,same⟩
  have seed (i : β) : GeneratedBy f (Subtype.val : B → V) (c i) :=
    .parameter (⟨c i,hc i⟩ : B)
  have gc := small z ga (generatedBy_least gb seed (fun n k _ h => .apply h n k))
  obtain ⟨v,hv⟩ := (generatedBy_iff_term (g := g) (π := π) (U := U) (t := t) _).mp gc
  have ev : evalDiagramTerm d A o (e ∘ (Subtype.val : C → V)) v = x := by
    exact (diagramEmbedding_eval e Subtype.val v).symm.trans ((congrArg e hv).trans ez)
  have gcv := (generatedBy_iff_term (g := g) (π := π) (U := A) (t := o) _).mpr ⟨v,ev⟩
  have seed' (p : C) : GeneratedBy d (Subtype.val : (e '' C : Set W) → W) (e p.val) :=
    .parameter (⟨e p.val,⟨p.val,p.property,rfl⟩⟩ : (e '' C : Set W))
  exact generatedBy_least gcv seed' (fun n k _ h => .apply h n k)

end CompactLascar
