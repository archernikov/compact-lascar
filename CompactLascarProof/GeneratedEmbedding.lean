module

public import CompactLascarProof.IndiscernibleGenerated

@[expose] public section


/-! Unary generation commutes with embeddings and with adjoining
parameter sets. -/
noncomputable section
open scoped FirstOrder
open FirstOrder Language Set
namespace CompactLascar

variable {G I V W α : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {f : Functions V} {U : Many V H} {t : V → G}
variable {d : Functions W} {A : Many W H} {o : W → G}

theorem embedding_cast_target_apply {L : Language} {A B : Type*}
    {s : L.Structure A} {t t' : L.Structure B} (h : t = t')
    (e : @Language.Embedding L A B s t) (x : A) :
    (h ▸ e : @Language.Embedding L A B s t') x = e x := by
  subst t'
  rfl

theorem generatedBy_embedding_iff (a : α → V) (y : W)
    (e : @Language.Embedding (diagramLanguage g π) V W
      (diagramStructure g π f U t) (diagramStructure g π d A o)) :
    GeneratedBy d (e ∘ a) y ↔ ∃ x, GeneratedBy f a x ∧ e x = y := by
  let := diagramStructure g π f U t
  let := diagramStructure g π d A o
  rw [generatedBy_iff_term (g := g) (π := π) (U := A) (t := o)]
  constructor
  · rintro ⟨φ,hφ⟩
    let x := φ.realize a
    refine ⟨x,(generatedBy_iff_term (g := g) (π := π) (U := U) (t := t) x).mpr ⟨φ,rfl⟩,?_⟩
    exact (HomClass.realize_term (v := a) (t := φ) e).symm.trans hφ
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨φ,hφ⟩ := (generatedBy_iff_term (g := g) (π := π) (U := U) (t := t) x).mp hx
    exact ⟨φ,(HomClass.realize_term (v := a) (t := φ) e).trans (congrArg e hφ)⟩

theorem GeneratedBy.map_parameters {a : α → V} {β : Type*} {b : β → V} {x : V}
    (h : GeneratedBy f a x) (factors : ∀ i, ∃ j, b j = a i) :
    GeneratedBy f b x :=
  generatedBy_least h (fun i => by obtain ⟨j,hj⟩ := factors i; rw [← hj]; exact .parameter j)
    (fun n k _ p => .apply p n k)

theorem generatedBy_union {B C : Set V} {x : V} :
    GeneratedBy f (Subtype.val : (B ∪ C : Set V) → V) x ↔
      GeneratedBy f (Subtype.val : B → V) x ∨ GeneratedBy f (Subtype.val : C → V) x := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := h.single
    rcases z.property with hzB | hzC
    · exact .inl (hz.map_parameters fun _ => ⟨⟨z.val,hzB⟩,rfl⟩)
    · exact .inr (hz.map_parameters fun _ => ⟨⟨z.val,hzC⟩,rfl⟩)
  · rintro (h | h)
    · exact h.map_parameters fun i => ⟨⟨i.val,.inl i.property⟩,rfl⟩
    · exact h.map_parameters fun i => ⟨⟨i.val,.inr i.property⟩,rfl⟩

end CompactLascar
