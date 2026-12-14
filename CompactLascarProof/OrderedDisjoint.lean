module

public import CompactLascarProof.DiagramPiece
public import CompactLascarProof.DiagramCover

@[expose] public section


/-! The disjoint amalgam with mixed labels determined by the ordered
phase difference. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V W G I : Type*} {H : I → Type*} {M : Mesh}
variable [LinearOrder V] [LinearOrder W] [order : LinearOrder (V ⊕ W)]
variable [Group G] [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {f : Functions V} {U : Many V H} {t : V → G}
variable {d : Functions W} {A : Many W H} {o : W → G}

theorem diagram_ordered_disjoint (left : Diagram g π whole f U t)
    (right : Diagram g π whole d A o) (ordered : ∀ x : V, ∀ y : W, @LT.lt _ order.toLT (Sum.inl x) (Sum.inr y)) :
    ∃ F C, Diagram g π whole F C (Sum.elim t o) ∧
      (∀ n k x, F n k (.inl x) = .inl (f n k x)) ∧
      (∀ n k y, F n k (.inr y) = .inr (d n k y)) ∧
      (∀ i n x y, C i n (.inl x) (.inl y) = U i n x y) ∧
      (∀ i n x y, C i n (.inr x) (.inr y) = A i n x y) ∧
      (∀ i n x y, C i n (.inl x) (.inr y) = (g i).pick n (π i ((t x)⁻¹ * o y))) ∧
      (∀ i n x y, C i n (.inr y) (.inl x) = ((g i).pick n (π i ((t x)⁻¹ * o y)))⁻¹) := by
  let l : V ↪ V ⊕ W := ⟨Sum.inl, Sum.inl_injective⟩
  let r : W ↪ V ⊕ W := ⟨Sum.inr, Sum.inr_injective⟩
  let F : Functions (V ⊕ W) := fun n k => Sum.elim (l ∘ f n k) (r ∘ d n k)
  let C : Many (V ⊕ W) H := fun i n x y =>
    match x,y with
    | .inl a,.inl b => U i n a b
    | .inr a,.inr b => A i n a b
    | _,_ => 1
  let S (b : Bool) : V ⊕ W → Prop := if b then (· ∈ Set.range r) else (· ∈ Set.range l)
  have cov : ∀ x, ∃ b, S b x := by
    rintro (x | y)
    · exact ⟨false,⟨x,rfl⟩⟩
    · exact ⟨true,⟨y,rfl⟩⟩
  have cls : ∀ b n k x, S b x → S b (F n k x) := by
    intro b n k x h
    cases b with
    | false =>
      obtain ⟨a,rfl⟩ := h
      exact ⟨f n k a,rfl⟩
    | true =>
      obtain ⟨a,rfl⟩ := h
      exact ⟨d n k a,rfl⟩
  have pieces : ∀ b, Diagram g π (S b) F C (Sum.elim t o) := by
    intro b
    cases b with
    | false =>
      apply left.asPiece_unordered l (fun _ _ _ _ => rfl) (fun _ _ => rfl)
      intro n x y _
      exact ⟨fun ⟨k,h⟩ => ⟨k,Sum.inl_injective h⟩,fun ⟨k,h⟩ => ⟨k,congrArg Sum.inl h⟩⟩
    | true =>
      apply right.asPiece_unordered r (fun _ _ _ _ => rfl) (fun _ _ => rfl)
      intro n x y _
      exact ⟨fun ⟨k,h⟩ => ⟨k,Sum.inr_injective h⟩,fun ⟨k,h⟩ => ⟨k,congrArg Sum.inr h⟩⟩
  have mixed (x : V) (y : W) : ¬ PairCovered S (.inl x) (.inr y) := by
    rintro ⟨b,hx,hy⟩
    cases b with
    | false => obtain ⟨a,h⟩ := hy; cases h
    | true => obtain ⟨a,h⟩ := hx; cases h
  let C' := fillCover (g := g) (π := π) S C (Sum.elim t o)
  refine ⟨F,C',Diagram.fillCover S cov pieces (closedCover_localizes S cov cls),
    fun _ _ _ => rfl,fun _ _ _ => rfl,?_,?_,?_,?_⟩
  · intro i n x y
    exact ite_eq_left (show PairCovered S (.inl x) (.inl y) from ⟨false,⟨x,rfl⟩,⟨y,rfl⟩⟩)
  · intro i n x y
    exact ite_eq_left (show PairCovered S (.inr x) (.inr y) from ⟨true,⟨x,rfl⟩,⟨y,rfl⟩⟩)
  · intro i n x y
    have h := mixed x y
    change (if PairCovered S (.inl x) (.inr y) then _ else _) = _
    rw [ite_eq_right h,Nets.center]
    split_ifs with hxy hyx
    · rw [coord_ratio]
      rfl
    · exact (hxy (ordered x y)).elim
    · exact (hxy (ordered x y)).elim
  · intro i n x y
    have h : ¬ PairCovered S (.inr y) (.inl x) := fun ⟨b,hb,hc⟩ => mixed x y ⟨b,hc,hb⟩
    change (if PairCovered S (.inr y) (.inl x) then _ else _) = _
    rw [ite_eq_right h,Nets.center]
    split_ifs with hyx hxy
    · exact (@lt_asymm _ order.toPreorder _ _ (ordered x y) hyx).elim
    · rw [coord_ratio]
      rfl
    · exact (hxy (ordered x y)).elim

end CompactLascar
