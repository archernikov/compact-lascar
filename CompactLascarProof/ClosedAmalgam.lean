module

public import CompactLascarProof.AdjoinTrace

@[expose] public section


/-! Disjoint amalgamation of diagrams over a function-closed overlap. -/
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

theorem closed_amalgam (target : Diagram g π whole d A o)
    (witness : Diagram g π whole j B z)
    (e : {x // old X x} ↪ W) (closed : Keeps X j)
    (funcs : ∀ n k (x : {x // old X x}),
      d n k (e x) = e ⟨j n k x.val,closed n k x.val x.property⟩)
    (pairs : ∀ (x y : {x // old X x}), code B z x.val y.val = code A o (e x) (e y)) :
    let l := targetInclusion (W := W) X
    let r := witnessInclusion X e
    ∃ F C t, Diagram g π whole F C t ∧
      (∀ n k x, F n k (l x) = l (d n k x)) ∧
      (∀ n k x, F n k (r x) = r (j n k x)) ∧
      (∀ x y, code C t (l x) (l y) = code A o x y) ∧
      (∀ x y, code C t (r x) (r y) = code B z x y) ∧
      (∀ a x, l a = r x ↔ ∃ hx : old X x, a = e ⟨x,hx⟩) := by
  dsimp only
  have ext : Extends X (extendOldFunctions X (resetAlong e d))
      (extendOldLabels X (fun i n x y => A i n (e x) (e y)))
      (extendPoint (oldInclusion X) (o ∘ e)) j B z := by
    constructor
    · intro n k x hx
      let x₀ : {x // old X x} := ⟨x,hx⟩
      let y : {x // old X x} := ⟨j n k x,closed n k x hx⟩
      rw [extendOldFunctions_apply X (resetAlong e d) n k x₀]
      have existsY : ∃ u, d n k (e x₀) = e u := ⟨y,funcs n k x₀⟩
      have h : resetAlong e d n k x₀ = y := by
        rw [resetAlong,dite_eq_left existsY]
        exact e.injective (existsY.choose_spec.symm.trans (funcs n k x₀))
      exact congrArg Subtype.val h.symm
    · intro x y hx hy
      refine (pairs ⟨x,hx⟩ ⟨y,hy⟩).trans ?_
      apply Prod.ext
      · funext i n
        exact (extendOldLabels_apply X (fun i n x y => A i n (e x) (e y))
          i n ⟨x,hx⟩ ⟨y,hy⟩).symm
      · change (o (e ⟨x,hx⟩))⁻¹ * o (e ⟨y,hy⟩) =
          (extendPoint (oldInclusion X) (o ∘ e) x)⁻¹ * extendPoint (oldInclusion X) (o ∘ e) y
        exact congrArg₂ (fun a b : G => a⁻¹ * b)
          (extendPoint_apply (oldInclusion X) (o ∘ e) ⟨x,hx⟩).symm
          (extendPoint_apply (oldInclusion X) (o ∘ e) ⟨y,hy⟩).symm
  obtain ⟨F,C,t,m,left,lcode,rcode,new⟩ := adjoinTrace target witness e ext
  refine ⟨F,C,t,m,left,?_,lcode,rcode,?_⟩
  · intro n k x
    by_cases hx : X x
    · exact new n k x hx
    · change F n k (witnessMap X e x) = witnessMap X e (j n k x)
      rw [witnessMap_old X e x hx, witnessMap_old X e _ (closed n k x hx)]
      exact (left n k (e ⟨x,hx⟩)).trans
        (congrArg Sum.inl (funcs n k ⟨x,hx⟩))
  · intro a x
    constructor
    · intro h
      have hx := (witnessInclusion_mem_target X e x).mp ⟨a,h⟩
      exact ⟨hx,Sum.inl_injective (h.trans (witnessMap_old X e x hx))⟩
    · rintro ⟨hx,rfl⟩
      exact (witnessMap_old X e x hx).symm

end CompactLascar
