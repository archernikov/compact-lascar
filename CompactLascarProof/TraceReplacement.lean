module

public import CompactLascarProof.TraceDiagram
public import CompactLascarProof.PadOldDiagram

@[expose] public section


/-! Reconstruct the old part of the finite diagram in a new realization
of the quantifier-free parameter condition. -/
noncomputable section
open scoped Classical
open FirstOrder
namespace CompactLascar

variable {V W : Type*} {X : V → Prop}

theorem resetAlong_oldInclusion {f : Functions V} (closed : Keeps X f) :
    resetAlong (oldInclusion X) f =
      fun n j x => ⟨f n j x.val,closed n j x.val x.property⟩ := by
  funext n j x
  let y : {x // old X x} := ⟨f n j x.val,closed n j x.val x.property⟩
  have hf : ∃ a, f n j ((oldInclusion X) x) = (oldInclusion X) a := ⟨y,rfl⟩
  unfold resetAlong
  rw [dite_eq_left hf]
  exact (oldInclusion X).injective hf.choose_spec.symm

variable {M : Mesh} {G I α : Type*} {H : I → Type*}
variable [LinearOrder V] [LinearOrder W] [Fintype {x // old X x}] [Fintype α]
variable [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {f : Functions V} {U : Many V H} {t : V → G}
variable {d : Functions W} {A : Many W H} {o : W → G}

theorem traceReplacement (m : Diagram g π whole f U t) (m' : Diagram g π whole d A o)
    (closed : Keeps X f) (E : DiagramPrefix g π)
    (τ : {x // old X x} → (diagramLanguage g π).Term α)
    (a : α → V) (b : α → W)
    (namesOld : ∀ x, interpretedTerms f U t τ a x = x.val)
    (sat : letI := diagramStructure g π f U t
           letI := diagramStructure g π d A o
           (traceCondition E τ a).Realize b) :
    let e' := interpretedTerms d A o τ b
    let d' := extendOldFunctions X (resetAlong e' d)
    let A' := extendOldLabels X (fun i n x y => A i n (e' x) (e' y))
    let o' := extendPoint (oldInclusion X) (o ∘ e')
    Keeps X d' ∧ Diagram g π (old X) d' A' o' ∧ Agree E (old X) f U t d' A' o' := by
  dsimp only
  let := diagramStructure g π f U t
  let := diagramStructure g π d A o
  let e := interpretedTerms f U t τ a
  let e' := interpretedTerms d A o τ b
  have ee : e = oldInclusion X := funext namesOld
  have inj : Function.Injective e := by rw [ee]; exact (oldInclusion X).injective
  let em : {x // old X x} ↪ W := ⟨e',traceCondition_injective E τ inj sat⟩
  have p := m'.pullAlong em
  have h := trace_agrees m E τ a b inj sat
  change Agree E whole (resetAlong e f) (fun i n x y => U i n (e x) (e y)) (t ∘ e)
    (resetAlong e' d) (fun i n x y => A i n (e' x) (e' y)) (o ∘ e') at h
  rw [ee,resetAlong_oldInclusion closed] at h
  exact ⟨extendOldFunctions_keeps X _,p.extendOld X,Agree.fromOldSubtype X closed h⟩

end CompactLascar
