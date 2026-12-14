module

public import CompactLascarProof.AdjoinDiagram
public import CompactLascarProof.PhaseAlignment

@[expose] public section


/-! Convert the output of finite trace extension into an actual
extension of the target diagram. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V W G I : Type*} {H : I → Type*} {M : Mesh} {X : V → Prop}
variable [LinearOrder V] [LinearOrder W] [LinearOrder (Adjoined (W := W) X)]
variable [Group G] [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {d : Functions W} {A : Many W H} {o : W → G}
variable {j : Functions V} {B : Many V H} {z : V → G}

theorem adjoinTrace (target : Diagram g π whole d A o)
    (witness : Diagram g π whole j B z) (e : {x // old X x} ↪ W)
    (ext : Extends X (extendOldFunctions X (resetAlong e d))
      (extendOldLabels X (fun i n x y => A i n (e x) (e y)))
      (extendPoint (oldInclusion X) (o ∘ e)) j B z) :
    let l := targetInclusion (W := W) X
    let r := witnessInclusion X e
    ∃ F C t, Diagram g π whole F C t ∧
      (∀ n k x, F n k (l x) = l (d n k x)) ∧
      (∀ x y, code C t (l x) (l y) = code A o x y) ∧
      (∀ x y, code C t (r x) (r y) = code B z x y) ∧
      (∀ n k x, X x → F n k (r x) = r (j n k x)) := by
  dsimp only
  obtain ⟨z',good,oldPhases,shift⟩ := ext.align witness
  have funcs n k x (hx : old X x) :
      j n k x = (resetAlong e d n k ⟨x,hx⟩).val :=
    (ext.funcs n k x hx).trans (extendOldFunctions_apply X _ n k ⟨x,hx⟩)
  have labels i n x y (hx : old X x) (hy : old X y) :
      B i n x y = A i n (e ⟨x,hx⟩) (e ⟨y,hy⟩) :=
    (congrArg (fun p : Word H × G => p.1 i n) (ext.pairs x y hx hy)).trans
      (extendOldLabels_apply X (fun i n x y => A i n (e x) (e y)) i n ⟨x,hx⟩ ⟨y,hy⟩)
  have phases x (hx : old X x) : z' x = o (e ⟨x,hx⟩) :=
    (oldPhases x hx).trans (extendPoint_apply (oldInclusion X) _ ⟨x,hx⟩)
  obtain ⟨F,C,t,m,hf,hl,hr,tl,tr,_,newFunc⟩ :=
    adjoinDiagram target good e funcs labels phases
  refine ⟨F,C,t,m,hf,?_,?_,newFunc⟩
  · intro x y
    apply Prod.ext
    · funext i n
      exact hl i n x y
    · change ratio t _ _ = ratio o x y
      simp [ratio,tl]
  · intro x y
    apply Prod.ext
    · funext i n
      exact hr i n x y
    · change ratio t _ _ = ratio z x y
      exact (by simp [ratio,tr] : ratio t _ _ = ratio z' x y).trans (shift x y)

end CompactLascar
