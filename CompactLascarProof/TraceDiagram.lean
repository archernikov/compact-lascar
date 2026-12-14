module

public import CompactLascarProof.DiagramPullback
public import CompactLascarProof.TraceAgreement
public import CompactLascarProof.PatternOrientation

@[expose] public section


/-! The finite trace names an admissible replacement diagram on the old
vertices, independently of the orders used for its pattern tests. -/
noncomputable section
open scoped Classical
open FirstOrder
namespace CompactLascar

variable {M : Mesh} {G I V W J α : Type*} {H : I → Type*}
variable [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]
variable {g : FamilyNets M H} {π : Maps G H}

omit [TopologicalSpace G] in
theorem Diagram.changeOrder [oldOrder : LinearOrder V] (newOrder : LinearOrder V)
    {Z : V → Prop} {f : Functions V} {U : Many V H} {t : V → G}
    (m : @Diagram V G I H M _ _ _ oldOrder g π Z f U t) :
    @Diagram V G I H M _ _ _ newOrder g π Z f U t := by
  have mv := @Diagram.valid V G I H M _ _ _ oldOrder g π Z f U t m
  have mm := @Diagram.mem V G I H M _ _ _ oldOrder g π Z f U t m
  let := newOrder
  refine ⟨fun i => ⟨?_,?_,?_⟩,mm⟩
  · exact @Valid.norm V (H i) oldOrder _ _ M Z (names f) (U i) (coord π t i) (mv i)
  · intro n
    exact Rule.changeOrder (baseOrder := newOrder) oldOrder
      ((@Valid.norm V (H i) oldOrder _ _ M Z (names f) (U i) (coord π t i) (mv i)) n)
      ((@Valid.rules V (H i) oldOrder _ _ M Z (names f) (U i) (coord π t i) (mv i)) n)
  · exact @Valid.approx V (H i) oldOrder _ _ M Z (names f) (U i) (coord π t i) (mv i)

omit [TopologicalSpace G] in
theorem Diagram.pullAlong [LinearOrder W] [domainOrder : LinearOrder J]
    {d : Functions W} {A : Many W H} {o : W → G} (m : Diagram g π whole d A o)
    (e : J ↪ W) :
    Diagram g π whole (resetAlong e d) (fun i n x y => A i n (e x) (e y)) (o ∘ e) := by
  let induced : LinearOrder J := LinearOrder.lift' e e.injective
  have pas : letI := induced
      Diagram g π whole (resetAlong e d) (fun i n x y => A i n (e x) (e y)) (o ∘ e) := by
    let := induced
    exact (m.restrictDomain (D := fun z => z ∈ Set.range e) (fun _ _ => trivial)).pull e
      (fun _ _ => Iff.rfl) (fun x => ⟨x,rfl⟩) _ (resetAlong_comm e d)
  exact (Diagram.changeOrder (oldOrder := induced) domainOrder pas)

end CompactLascar
