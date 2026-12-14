module

public import CompactLascarProof.CompatibleLabelCover
public import CompactLascarProof.AdjoinVertices
public import CompactLascarProof.DiagramPiece

@[expose] public section


/-! Adjoin one shared new part to a model, using several copies of
the old part. Compatibility of the copies makes both the functions
and the phase map well defined. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V W G I J : Type*} {H : I → Type*} {M : Mesh} {X : W → Prop}
variable [LinearOrder V] [LinearOrder W] [LinearOrder (Adjoined (W := V) X)]
variable [Group G] [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {f : Functions V} {A : Many V H} {t : V → G}
variable {d : Functions W} {B : Many W H} {z : W → G}

set_option maxHeartbeats 1000000 in
theorem shared_copies_amalgam (target : Diagram g π whole f A t)
    (witness : Diagram g π whole d B z) (base : J)
    (e : J → {x // old X x} ↪ V) (oldClosed : Keeps X d)
    (functions : ∀ j n k (x : {x // old X x}),
      f n k (e j x) = e j ⟨d n k x.val,oldClosed n k x.val x.property⟩)
    (labels : ∀ j i n (x y : {x // old X x}), B i n x.val y.val = A i n (e j x) (e j y))
    (phases : ∀ j (x : {x // old X x}), z x.val = t (e j x))
    (overlap : ∀ j k (x y : {x // old X x}), e j x = e k y → x.val = y.val)
    (shared : ∀ j n k x, X x → ∀ h : old X (d n k x), e j ⟨d n k x,h⟩ = e base ⟨d n k x,h⟩) :
    let l := targetInclusion (W := V) X
    let r j := witnessInclusion X (e j)
    ∃ F C q, Diagram g π whole F C q ∧
      (∀ n k x, F n k (l x) = l (f n k x)) ∧
      (∀ j n k x, F n k (r j x) = r j (d n k x)) ∧
      (∀ x y, code C q (l x) (l y) = code A t x y) ∧
      (∀ j x y, code C q (r j x) (r j y) = code B z x y) := by
  dsimp only
  let N := Adjoined (W := V) X
  let l : V ↪ N := targetInclusion X
  let r : J → W ↪ N := fun j => witnessInclusion X (e j)
  let F : Functions N := fun n k => Sum.elim (l ∘ f n k) (fun x => r base (d n k x.val))
  let q : N → G := Sum.elim t (fun x => z x.val)
  have lf (n) (k : Fin n) (x : V) : F n k (l x) = l (f n k x) := rfl
  have rf (j n) (k : Fin n) (x : W) : F n k (r j x) = r j (d n k x) := by
    by_cases hx : X x
    · change F n k (witnessMap X (e j) x) = witnessMap X (e j) (d n k x)
      rw [witnessMap_new X (e j) x hx]
      change witnessMap X (e base) (d n k x) = witnessMap X (e j) (d n k x)
      by_cases h : X (d n k x)
      · rw [witnessMap_new X (e base) _ h,witnessMap_new X (e j) _ h]
      · rw [witnessMap_old X (e base) _ h,witnessMap_old X (e j) _ h,shared j n k x hx h]
    · change F n k (witnessMap X (e j) x) = witnessMap X (e j) (d n k x)
      rw [witnessMap_old X (e j) x hx,witnessMap_old X (e j) _ (oldClosed n k x hx)]
      exact congrArg Sum.inl (functions j n k ⟨x,hx⟩)
  have qt (x : V) : q (l x) = t x := rfl
  have qz (j : J) (x : W) : q (r j x) = z x := by
    change q (witnessMap X (e j) x) = z x
    by_cases hx : X x
    · rw [witnessMap_new X (e j) x hx]; rfl
    · rw [witnessMap_old X (e j) x hx]
      exact (phases j ⟨x,hx⟩).symm
  have rr (j k : J) (x y : W) (h : r j x = r k y) : x = y := by
    change witnessMap X (e j) x = witnessMap X (e k) y at h
    by_cases hx : X x <;> by_cases hy : X y
    · rw [witnessMap_new X (e j) x hx,witnessMap_new X (e k) y hy] at h
      exact congrArg Subtype.val (Sum.inr_injective h)
    · rw [witnessMap_new X (e j) x hx,witnessMap_old X (e k) y hy] at h
      cases h
    · rw [witnessMap_old X (e j) x hx,witnessMap_new X (e k) y hy] at h
      cases h
    · rw [witnessMap_old X (e j) x hx,witnessMap_old X (e k) y hy] at h
      exact overlap j k ⟨x,hx⟩ ⟨y,hy⟩ (Sum.inl_injective h)
  let S (j : Option J) : N → Prop :=
    match j with
    | none => (· ∈ Set.range l)
    | some j => (· ∈ Set.range (r j))
  have cover (x : N) : ∃ j, S j x :=
    (adjoined_cover X (e base) x).elim (fun h => ⟨none,h⟩) (fun h => ⟨some base,h⟩)
  have closed (j : Option J) (n) (k : Fin n) (x : N) (hx : S j x) : S j (F n k x) := by
    cases j with
    | none => obtain ⟨a,rfl⟩ := hx; exact ⟨f n k a,(lf n k a).symm⟩
    | some j => obtain ⟨a,rfl⟩ := hx; exact ⟨d n k a,(rf j n k a).symm⟩
  let oldLabels : Many N H := fun i n x y =>
    match x,y with
    | .inl a,.inl b => A i n a b
    | _,_ => 1
  let newLabels (j : J) : Many N H := fun i n x y =>
    if hx : x ∈ Set.range (r j) then
      if hy : y ∈ Set.range (r j) then B i n hx.choose hy.choose else 1
    else 1
  have newEq j i n x y : newLabels j i n (r j x) (r j y) = B i n x y := by
    have hx : r j x ∈ Set.range (r j) := Set.mem_range_self x
    have hy : r j y ∈ Set.range (r j) := Set.mem_range_self y
    change (if hx : r j x ∈ Set.range (r j) then
      if hy : r j y ∈ Set.range (r j) then B i n hx.choose hy.choose else 1 else 1) = _
    rw [dite_eq_left hx,dite_eq_left hy,(r j).injective hx.choose_spec,(r j).injective hy.choose_spec]
  let localLabels : Option J → Many N H := fun j => j.elim oldLabels newLabels
  have pieces : ∀ j, Diagram g π (S j) F (localLabels j) q := by
    intro j
    cases j with
    | none =>
      exact target.asPiece_unordered l (fun _ _ _ _ => rfl)
        (fun x y => congrArg₂ (fun a b => a⁻¹ * b) (qt x) (qt y))
        (fun n x y _ => ⟨fun ⟨k,h⟩ => ⟨k,l.injective ((lf n k x).symm.trans h)⟩,
          fun ⟨k,h⟩ => ⟨k,(lf n k x).trans (congrArg l h)⟩⟩)
    | some j =>
      exact witness.asPiece_unordered (r j) (newEq j)
        (fun x y => congrArg₂ (fun a b => a⁻¹ * b) (qz j x) (qz j y))
        (fun n x y _ => ⟨fun ⟨k,h⟩ => ⟨k,(r j).injective ((rf j n k x).symm.trans h)⟩,
          fun ⟨k,h⟩ => ⟨k,(rf j n k x).trans (congrArg (r j) h)⟩⟩)
  have compatLeft j (x y : W) (hx : r j x ∈ Set.range l) (hy : r j y ∈ Set.range l)
      (i n) : oldLabels i n (r j x) (r j y) = newLabels j i n (r j x) (r j y) := by
    have xold := (witnessInclusion_mem_target X (e j) x).mp hx
    have yold := (witnessInclusion_mem_target X (e j) y).mp hy
    rw [newEq j]
    change oldLabels i n (witnessMap X (e j) x) (witnessMap X (e j) y) = _
    rw [witnessMap_old X (e j) x xold,witnessMap_old X (e j) y yold]
    exact (labels j i n ⟨x,xold⟩ ⟨y,yold⟩).symm
  have compat : ∀ j k x y, S j x → S j y → S k x → S k y →
      ∀ i n, localLabels j i n x y = localLabels k i n x y := by
    intro j k x y hx hy hx' hy' i n
    cases j with
    | none =>
      cases k with
      | none => rfl
      | some k =>
        obtain ⟨a,rfl⟩ := hx'
        obtain ⟨b,rfl⟩ := hy'
        exact compatLeft k a b hx hy i n
    | some j =>
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      cases k with
      | none => exact (compatLeft j a b hx' hy' i n).symm
      | some k =>
        obtain ⟨c,hc⟩ := hx'
        obtain ⟨d,hd⟩ := hy'
        have ac := rr j k a c hc.symm
        have bd := rr j k b d hd.symm
        subst c
        subst d
        change newLabels j i n (r j a) (r j b) = newLabels k i n (r j a) (r j b)
        rw [newEq j,← hc,← hd,newEq k]
  obtain ⟨C,good,eq⟩ := compatible_label_cover S cover closed pieces compat
  refine ⟨F,C,q,good,lf,rf,?_,?_⟩
  · intro x y
    exact Prod.ext (funext fun i => funext fun n =>
      eq none i n (l x) (l y) (Set.mem_range_self x) (Set.mem_range_self y)) rfl
  · intro j x y
    exact Prod.ext (funext fun i => funext fun n =>
      (eq (some j) i n (r j x) (r j y) (Set.mem_range_self x) (Set.mem_range_self y)).trans
        (newEq j i n x y))
      (congrArg₂ (fun a b => a⁻¹ * b) (qz j x) (qz j y))

end CompactLascar
