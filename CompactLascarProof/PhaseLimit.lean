module

public import CompactLascarProof.CompactLascar
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section


/-! Compactness supplies phase limits, and the approximation
inequalities for labels pass to those limits. -/
noncomputable section
open Filter Topology
namespace CompactLascar

variable {ι V G H : Type*} [Group G] [TopologicalSpace G]
variable [CompactSpace G] [IsTopologicalGroup G]
variable [Group H] [MetricSpace H]

omit [Group G] [IsTopologicalGroup G] in
theorem exists_phase_limit (F : Ultrafilter ι) (t : ι → V → G) :
    ∃ u : V → G, ∀ x, Tendsto (fun i => t i x) (F : Filter ι) (𝓝 (u x)) := by
  have limit (x : V) : ∃ y : G, Tendsto (fun i => t i x) (F : Filter ι) (𝓝 y) := by
    obtain ⟨y,_,hy⟩ := isCompact_univ.ultrafilter_le_nhds
      (F.map (fun i => t i x)) (by simp)
    exact ⟨y,hy⟩
  choose u hu using limit
  exact ⟨u,hu⟩

omit [CompactSpace G] in
theorem phase_limit_ratio (F : Ultrafilter ι) (t : ι → V → G) (u : V → G)
    (lim : ∀ x, Tendsto (fun i => t i x) (F : Filter ι) (𝓝 (u x))) (x y : V) :
    Tendsto (fun i => ratio (t i) x y) (F : Filter ι) (𝓝 (ratio u x y)) := by
  exact (lim x).inv.mul (lim y)

omit [CompactSpace G] in
theorem phase_limit_approx (F : Ultrafilter ι) (t : ι → V → G) (u : V → G)
    (lim : ∀ x, Tendsto (fun i => t i x) (F : Filter ι) (𝓝 (u x)))
    (π : G →* H) (hc : Continuous π) (x y : V) (label : H) (bound : ℝ)
    (close : ∀ᶠ i in (F : Filter ι), dist (π (ratio (t i) x y)) label ≤ bound) :
    dist (π (ratio u x y)) label ≤ bound := by
  apply le_of_tendsto _ close
  exact (hc.continuousAt.tendsto.comp (phase_limit_ratio F t u lim x y)).dist tendsto_const_nhds

end CompactLascar
