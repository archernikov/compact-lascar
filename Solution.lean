module

public import CompactLascarProof.CompactGroupDetectingQuotients
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

@[expose] public section


/-! Compact Hausdorff groups as Lascar groups of complete simple
one-based theories with quantifier elimination. -/
noncomputable section
open TopologicalSpace
namespace CompactLascar

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G]
  [T2Space G] [IsTopologicalGroup G]

theorem compactHausdorffGroup_lascarRealization {B : Set (Set G)}
    (basis : IsTopologicalBasis B) :
    SimpleLascarRealization.{u} G (max Cardinal.aleph0 (Cardinal.mk B)) :=
  simpleLascarRealization_of_detectingQuotients (compactGroup_hasDetectingQuotients (G := G)) basis

theorem compactMetrizableGroup_countableLascarRealization [MetrizableSpace G] :
    SimpleLascarRealization.{u} G Cardinal.aleph0 := by
  let := TopologicalSpace.metrizableSpaceMetric G
  let : SecondCountableTopology G := EMetric.secondCountable_of_sigmaCompact G
  obtain ⟨B,countable,_,basis⟩ := exists_countable_basis G
  have size : Cardinal.mk B ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr countable
  simpa only [max_eq_left size] using compactHausdorffGroup_lascarRealization G basis

end CompactLascar
