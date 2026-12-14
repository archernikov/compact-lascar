module

public import CompactLascarProof.AdjoinedPrefix
public import CompactLascarProof.FormulaSubtype

@[expose] public section


/-! The old part of the formula domain is the intersection with the
ambient generated parameter set. Its reset is computed in either order. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V : Type*} (D S : V → Prop) (f : Functions V)

abbrev OldFormulaVertices := {x : FormulaVertices D // old (newVertex S) x}

theorem resetAlong_oldFormulaVertices (closed : ∀ n k x, S x → S (f n k x))
    (n : ℕ) (k : Fin n) (x : OldFormulaVertices D S) :
    (resetAlong (fun y : OldFormulaVertices D S => y.val.val) f n k x).val =
      resetOnSubtype D f n k x.val := by
  by_cases h : D (f n k x.val.val)
  · have sx : S x.val.val := Classical.byContradiction x.property
    let y : OldFormulaVertices D S :=
      ⟨⟨f n k x.val.val,h⟩,not_not_intro (closed n k x.val.val sx)⟩
    have hex : ∃ w : OldFormulaVertices D S, f n k x.val.val = w.val.val := ⟨y,rfl⟩
    unfold resetAlong
    rw [dite_eq_left hex]
    apply Subtype.ext
    change hex.choose.val.val = resetFunctions D f n k x.val.val
    unfold resetFunctions
    rw [ite_eq_left h]
    exact hex.choose_spec.symm
  · have hn : ¬∃ w : OldFormulaVertices D S, f n k x.val.val = w.val.val :=
      fun ⟨w,hw⟩ => h (hw.symm ▸ w.val.property)
    unfold resetAlong
    rw [dite_eq_right hn]
    apply Subtype.ext
    change x.val.val = resetFunctions D f n k x.val.val
    unfold resetFunctions
    rw [ite_eq_right h]

variable {W G I α : Type*} {H : I → Type*} {M : Mesh}
variable [LinearOrder V] [LinearOrder W] [Fintype α] [Fintype (OldFormulaVertices D S)]
variable [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {U : Many V H} {t : V → G}
variable {d : Functions W} {A : Many W H} {o : W → G}

theorem ambient_trace_replacement (m : Diagram g π whole f U t) (m' : Diagram g π whole d A o)
    (closed : ∀ n k x, S x → S (f n k x))
    (E : DiagramPrefix g π) (τ : OldFormulaVertices D S → (diagramLanguage g π).Term α)
    (a : α → V) (b : α → W)
    (namesOld : ∀ x, interpretedTerms f U t τ a x = x.val.val)
    (sat : letI := diagramStructure g π f U t
           letI := diagramStructure g π d A o
           (traceCondition E τ a).Realize b) :
    let X := newVertex (D := D) S
    let e' := interpretedTerms d A o τ b
    let d' := extendOldFunctions X (resetAlong e' d)
    let A' := extendOldLabels X (fun i n x y => A i n (e' x) (e' y))
    let o' := extendPoint (oldInclusion X) (o ∘ e')
    Keeps X d' ∧ Diagram g π (old X) d' A' o' ∧
      Agree E (old X) (resetOnSubtype D f)
        (fun i n x y => U i n x.val y.val) (fun x => t x.val) d' A' o' := by
  dsimp only
  let := diagramStructure g π f U t
  let := diagramStructure g π d A o
  let X := newVertex (D := D) S
  let e := interpretedTerms f U t τ a
  let e' := interpretedTerms d A o τ b
  have ee : e = fun x => x.val.val := funext namesOld
  have inj : Function.Injective e := by
    rw [ee]
    intro x y h
    exact Subtype.ext (Subtype.ext h)
  let em : OldFormulaVertices D S ↪ W := ⟨e',traceCondition_injective E τ inj sat⟩
  have p := m'.pullAlong em
  have h := trace_agrees m E τ a b inj sat
  change Agree E whole (resetAlong e f) (fun i n x y => U i n (e x) (e y)) (t ∘ e)
    (resetAlong e' d) (fun i n x y => A i n (e' x) (e' y)) (o ∘ e') at h
  rw [ee] at h
  have cl := resetOnSubtype_keeps D S f closed
  have fEq : resetAlong (fun x : OldFormulaVertices D S => x.val.val) f =
      fun n k x => ⟨resetOnSubtype D f n k x.val,cl n k x.val x.property⟩ := by
    funext n k x
    exact Subtype.ext (resetAlong_oldFormulaVertices D S f closed n k x)
  rw [fEq] at h
  exact ⟨extendOldFunctions_keeps X _,p.extendOld X,Agree.fromOldSubtype X cl h⟩

end CompactLascar
