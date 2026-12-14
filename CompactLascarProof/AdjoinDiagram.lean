module

public import CompactLascarProof.AdjoinVertices
public import CompactLascarProof.DiagramPiece

@[expose] public section


/-! Glue a finite extension diagram onto the target, preserving the
target as a substructure and the finite diagram as a reset piece. -/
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

theorem adjoinDiagram (target : Diagram g π whole d A o)
    (witness : Diagram g π whole j B z) (e : {x // old X x} ↪ W)
    (funcs : ∀ n k x, ∀ hx : old X x, j n k x = (resetAlong e d n k ⟨x,hx⟩).val)
    (labels : ∀ i n x y, ∀ (hx : old X x) (hy : old X y),
      B i n x y = A i n (e ⟨x,hx⟩) (e ⟨y,hy⟩))
    (phases : ∀ x, ∀ hx : old X x, z x = o (e ⟨x,hx⟩)) :
    let l := targetInclusion (W := W) X
    let r := witnessInclusion X e
    ∃ F C t, Diagram g π whole F C t ∧
      (∀ n k x, F n k (l x) = l (d n k x)) ∧
      (∀ i n x y, C i n (l x) (l y) = A i n x y) ∧
      (∀ i n x y, C i n (r x) (r y) = B i n x y) ∧
      (∀ x, t (l x) = o x) ∧ (∀ x, t (r x) = z x) ∧
      (∀ n x y, x ≠ y → (names F n (r x) (r y) ↔ names j n x y)) ∧
      (∀ n k x, X x → F n k (r x) = r (j n k x)) := by
  dsimp only
  let l := targetInclusion (W := W) X
  let r := witnessInclusion X e
  let F := amalgamFunctions l r d j
  let C := amalgamLabels l r A B
  let t := amalgamPhases l r o z
  let S : Bool → Adjoined (W := W) X → Prop := fun b x =>
    if b then x ∈ Set.range r else x ∈ Set.range l
  have overlap (a : W) (x : V) (h : l a = r x) :
      ∃ hx : old X x, a = e ⟨x,hx⟩ := by
    have hx := (witnessInclusion_mem_target X e x).mp ⟨a,h⟩
    exact ⟨hx,l.injective (h.trans (witnessMap_old X e x hx))⟩
  have fl := amalgamFunctions_left l r d j
  have al := amalgamLabels_left l r A B
  have tl : ∀ x, t (l x) = o x := amalgamPhases_left l r o z
  have ar := amalgamLabels_right l r A B (by
    intro i n a b x y h h'
    obtain ⟨hx,rfl⟩ := overlap a x h
    obtain ⟨hy,rfl⟩ := overlap b y h'
    exact (labels i n x y hx hy).symm)
  have tr : ∀ x, t (r x) = z x := amalgamPhases_right l r o z (by
    intro a x h
    obtain ⟨hx,rfl⟩ := overlap a x h
    exact (phases x hx).symm)
  have fr := adjoin_names X e d j funcs
  have pieces : ∀ b, Diagram g π (S b) F C t := by
    intro b
    cases b with
    | false =>
      exact target.asPiece_unordered l al (fun x y => congrArg₂ (fun a b => a⁻¹ * b) (tl x) (tl y))
        (fun n x y _ => ⟨fun ⟨k,hk⟩ => ⟨k,l.injective ((fl n k x).symm.trans hk)⟩,
          fun ⟨k,hk⟩ => ⟨k,(fl n k x).trans (congrArg l hk)⟩⟩)
    | true => exact witness.asPiece_unordered r ar (fun x y => congrArg₂ (fun a b => a⁻¹ * b) (tr x) (tr y)) fr
  have cov : ∀ x, ∃ b, S b x := fun x =>
    (adjoined_cover X e x).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  have loc : ∀ n Y P, Legal whole (names F n) Y P → Connected Y P →
      ∃ b, ∀ x, Vertex P x → S b x := by
    intro n Y P legal conn
    have ih := pattern_in_two_parts (f := F) (fun x => x ∈ Set.range l)
      (fun x => x ∈ Set.range r) n
      (fun k x ⟨a,ha⟩ => ha ▸ ⟨d n k a, (fl n k a).symm⟩)
      (fun x hx => (adjoined_cover X e x).resolve_left hx)
      (by
        intro k x hx
        obtain ⟨y,rfl⟩ := (adjoined_cover X e x).resolve_left hx
        exact ⟨j n k y,(amalgamFunctions_right_new l r d j n k y hx).symm⟩)
      legal conn
    exact ih.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  let C' := fillCover (g := g) (π := π) S C t
  refine ⟨F,C',t,Diagram.fillCover S cov pieces loc,fl,?_,?_,tl,tr,fr,?_⟩
  · intro i n x y
    exact (ite_eq_left (show PairCovered S (l x) (l y) from
      ⟨false,Set.mem_range_self _,Set.mem_range_self _⟩)).trans (al i n x y)
  · intro i n x y
    exact (ite_eq_left (show PairCovered S (r x) (r y) from
      ⟨true,Set.mem_range_self _,Set.mem_range_self _⟩)).trans (ar i n x y)

  · intro n k x hx
    exact amalgamFunctions_right_new l r d j n k x
      (fun h => ((witnessInclusion_mem_target X e x).mp h) hx)

end CompactLascar
