module

public import CompactLascarProof.DetectingPoolRealization
public import CompactLascarProof.InvariantMetric
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Metrizable.Uniformity

@[expose] public section


/-! Index the detecting pool by closed normal subgroups of the
original group, so its types live in the original universe. -/
noncomputable section
open scoped Classical Topology
open TopologicalSpace Set
namespace CompactLascar

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

structure MetricQuotientIndex where
  kernel : Subgroup G
  normal : kernel.Normal
  closed : IsClosed (kernel : Set G)
  metric : MetrizableSpace (G ⧸ kernel)
  openComponent : letI := normal
    IsOpen (connectedComponent (1 : G ⧸ kernel))
  nontrivialComponent : letI := normal
    ∃ y ∈ connectedComponent (1 : G ⧸ kernel), y ≠ 1

variable {G}

abbrev MetricQuotientIndex.target (i : MetricQuotientIndex G) := G ⧸ i.kernel

instance (i : MetricQuotientIndex G) : Group i.target :=
  let := i.normal
  inferInstanceAs (Group (G ⧸ i.kernel))

instance (i : MetricQuotientIndex G) : IsTopologicalGroup i.target :=
  let := i.normal
  inferInstanceAs (IsTopologicalGroup (G ⧸ i.kernel))

instance [CompactSpace G] (i : MetricQuotientIndex G) : CompactSpace i.target :=
  inferInstanceAs (CompactSpace (G ⧸ i.kernel))

def MetricQuotientIndex.projection (i : MetricQuotientIndex G) : G →* i.target :=
  let := i.normal
  QuotientGroup.mk' i.kernel

omit [IsTopologicalGroup G] in
theorem MetricQuotientIndex.projection_continuous (i : MetricQuotientIndex G) :
    Continuous i.projection :=
  QuotientGroup.continuous_mk

@[instance_reducible]
def MetricQuotientIndex.biInvariantMetric [CompactSpace G] (i : MetricQuotientIndex G) :
    MetricSpace i.target :=
  let := i.metric
  let := TopologicalSpace.metrizableSpaceMetric i.target
  invariantMetric (K := i.target)

theorem MetricQuotientIndex.biInvariant [CompactSpace G] (i : MetricQuotientIndex G) :
    letI := i.biInvariantMetric
    IsIsometricSMul i.target i.target ∧ IsIsometricSMul i.targetᵐᵒᵖ i.target := by
  let := i.metric
  let := TopologicalSpace.metrizableSpaceMetric i.target
  exact invariantMetric_isometric

def HasDetectingQuotients (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Prop :=
  ∀ N : Subgroup G, N.Normal → IsClosed (N : Set G) → IsConnected (N : Set G) →
    (∃ x ∈ N, x ≠ 1) →
    ∃ i : MetricQuotientIndex G, (∃ x ∈ N, i.projection x ≠ 1) ∧
      ∀ y ∈ connectedComponent (1 : i.target), ∃ x ∈ N, i.projection x = y

theorem simpleLascarRealization_of_detectingQuotients [T2Space G] [CompactSpace G]
    (detects : HasDetectingQuotients G)
    {B : Set (Set G)} (basis : IsTopologicalBasis B) :
    SimpleLascarRealization.{u} G (max Cardinal.aleph0 (Cardinal.mk B)) := by
  let I := MetricQuotientIndex G
  let H (i : I) := i.target
  let : ∀ i : I, MetricSpace (H i) := fun i => i.biInvariantMetric
  let : ∀ i : I, CompactSpace (H i) := fun i => inferInstanceAs (CompactSpace i.target)
  let : ∀ i : I, IsTopologicalGroup (H i) := fun i => inferInstanceAs (IsTopologicalGroup i.target)
  let : ∀ i : I, IsIsometricSMul (H i) (H i) := fun i => i.biInvariant.1
  let : ∀ i : I, IsIsometricSMul (H i)ᵐᵒᵖ (H i) := fun i => i.biInvariant.2
  let π : Maps G H := fun i => i.projection
  have h : Detects π := detects
  exact simpleLascarRealization_of_pool π (fun i => i.projection_continuous)
    (fun i => i.openComponent) (fun i => i.nontrivialComponent) h basis

end CompactLascar
