module

public import CompactLascarProof.FiniteRuleWitness
public import CompactLascarProof.PatternOrientation
public import CompactLascarProof.PhaseLimit

@[expose] public section


/-! Closure of admissible diagrams under eventual agreements of finite
observations, with compact phase limits. -/
noncomputable section
open scoped Classical Topology
open Filter
namespace CompactLascar

variable {ι V G I : Type*} {W : ι → Type*} {H : I → Type*} {M : Mesh}
variable [LinearOrder V] [∀ i, LinearOrder (W i)]
variable [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]
variable {g : FamilyNets M H} {π : Maps G H}

structure ObservedLimit (F : Ultrafilter ι) (rep : V → ∀ i, W i)
    (f : Functions V) (U : Many V H) (d : ∀ i, Functions (W i)) (A : ∀ i, Many (W i) H) : Prop where
  distinct : ∀ x y, x ≠ y → ∀ᶠ i in (F : Filter ι), rep x i ≠ rep y i
  names : ∀ n x y, ∀ᶠ i in (F : Filter ι), names (d i) n (rep x i) (rep y i) ↔ names f n x y
  labels : ∀ j n x y, ∀ᶠ i in (F : Filter ι), A i j n (rep x i) (rep y i) = U j n x y

theorem diagram_limit (F : Ultrafilter ι) (rep : V → ∀ i, W i)
    {f : Functions V} {U : Many V H} {d : ∀ i, Functions (W i)} {A : ∀ i, Many (W i) H}
    (t : ∀ i, W i → G) (h : ObservedLimit (H := H) F rep f U d A)
    (pieces : ∀ i, Diagram g π whole (d i) (A i) (t i)) (hc : ∀ j, Continuous (π j)) :
    ∃ u : V → G, Diagram g π whole f U u ∧
      ∀ x, Tendsto (fun i => t i (rep x i)) (F : Filter ι) (𝓝 (u x)) := by
  obtain ⟨u,hu⟩ := exists_phase_limit F (fun i x => t i (rep x i))
  refine ⟨u, ⟨?_,?_⟩, hu⟩
  · intro j
    refine ⟨?_,?_,?_⟩
    · intro n
      constructor
      · intro x _
        obtain ⟨i,eq⟩ := (h.labels j n x x).exists
        exact eq.symm.trans (((pieces i).valid j).norm n |>.1 (rep x i) trivial)
      · intro x y _ _
        obtain ⟨i,h₁,h₂⟩ := ((h.labels j n x y).and (h.labels j n y x)).exists
        rw [← h₁,← h₂]
        exact ((pieces i).valid j).norm n |>.2 (rep x i) (rep y i) trivial trivial
    · intro n
      apply Rule.of_finite_restrictions
      intro D
      have evNe : ∀ᶠ i in (F : Filter ι), ∀ x y : ↥D, x ≠ y → rep x.val i ≠ rep y.val i := by
        apply Filter.eventually_all.mpr
        intro x
        apply Filter.eventually_all.mpr
        intro y
        by_cases ne : x = y
        · exact Filter.Eventually.of_forall (fun _ h => (h ne).elim)
        · exact (h.distinct x.val y.val (fun eq => ne (Subtype.ext eq))).mono (fun _ hi _ => hi)
      have evBoth : ∀ᶠ i in (F : Filter ι), ∀ x y : ↥D,
          (names (d i) n (rep x.val i) (rep y.val i) ↔ names f n x.val y.val) ∧
          A i j n (rep x.val i) (rep y.val i) = U j n x.val y.val ∧
          A i j (n+1) (rep x.val i) (rep y.val i) = U j (n+1) x.val y.val := by
        apply Filter.eventually_all.mpr
        intro x
        apply Filter.eventually_all.mpr
        intro y
        exact (h.names n x.val y.val).and ((h.labels j n x.val y.val).and
          (h.labels j (n+1) x.val y.val))
      obtain ⟨i,hi,hboth⟩ := (evNe.and evBoth).exists
      let e : ↥D ↪ W i := ⟨fun x => rep x.val i,fun x y he =>
        Classical.byContradiction (fun ne => hi x y ne he)⟩
      let inherited : LinearOrder ↥D := inferInstance
      let induced : LinearOrder ↥D := LinearOrder.lift' e e.injective
      have pulled : @Rule ↥D (H j) induced _ _ (M.level n) whole
          (pullRelation (finiteVertexEmbedding D) (names f n))
          (pullTable (finiteVertexEmbedding D) (U j n))
          (pullTable (finiteVertexEmbedding D) (U j (n+1))) := by
        let := induced
        exact Rule.finite_witness (subOrder := induced) e (fun _ _ => Iff.rfl) (((pieces i).valid j).rules n)
          (fun _ => trivial) (fun x y _ => (hboth x y).1)
          (fun x y => (hboth x y).2.1.symm) (fun x y => (hboth x y).2.2.symm)
      exact Rule.changeOrder (baseOrder := inherited) induced
        ⟨fun x _ => by
          change U j n x.val x.val = 1
          rw [← (hboth x x).2.1]
          exact ((pieces i).valid j).norm n |>.1 _ trivial,
          fun x y _ _ => by
            change U j n y.val x.val = (U j n x.val y.val)⁻¹
            rw [← (hboth x y).2.1,← (hboth y x).2.1]
            exact ((pieces i).valid j).norm n |>.2 _ _ trivial trivial⟩ pulled
    · intro n x y _ _
      rw [coord_ratio]
      apply phase_limit_approx F (fun i x => t i (rep x i)) u hu (π j) (hc j)
      filter_upwards [h.labels j n x y] with i eq
      rw [← eq]
      have b := ((pieces i).valid j).approx n (rep x i) (rep y i) trivial trivial
      rw [coord_ratio] at b
      exact b
  · intro j n x y _ _
    obtain ⟨i,eq⟩ := (h.labels j n x y).exists
    rw [← eq]
    exact (pieces i).mem j n (rep x i) (rep y i) trivial trivial

end CompactLascar
