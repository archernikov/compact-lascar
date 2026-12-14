module

public import CompactLascarProof.CompactLascar
public import Mathlib.Topology.Order.Compact

@[expose] public section


/-! A compact metrizable group has a compatible bi-invariant metric.
The new distance is the maximum over all left and right translates. -/
noncomputable section
open scoped Classical Topology
open Set
namespace CompactLascar

variable {K : Type*} [Group K] [MetricSpace K] [CompactSpace K] [IsTopologicalGroup K]

def translateDist (x y : K) (p : K × K) : ℝ :=
  dist (p.1 * x * p.2) (p.1 * y * p.2)

omit [CompactSpace K] in
theorem continuous_translateDist :
    Continuous (fun p : (K × K) × (K × K) => translateDist p.1.1 p.1.2 p.2) := by
  unfold translateDist
  fun_prop

def invariantDist (x y : K) : ℝ := sSup (Set.range (translateDist x y))

theorem invariantDist_continuous : Continuous fun p : K × K => invariantDist p.1 p.2 := by
  simpa only [invariantDist,Set.image_univ] using
    (isCompact_univ (X := K × K)).continuous_sSup
      (f := fun (xy : K × K) p => translateDist xy.1 xy.2 p) continuous_translateDist

theorem translateDist_le (x y : K) (p : K × K) : translateDist x y p ≤ invariantDist x y := by
  have cont : Continuous (translateDist x y) := continuous_translateDist.comp ((continuous_const (y := (x,y))).prodMk continuous_id)
  exact le_csSup (isCompact_range cont).bddAbove (Set.mem_range_self p)

omit [CompactSpace K] [IsTopologicalGroup K] in
theorem invariantDist_le {x y : K} {r : ℝ} (h : ∀ p, translateDist x y p ≤ r) :
    invariantDist x y ≤ r := csSup_le (Set.range_nonempty _) (by rintro _ ⟨p,rfl⟩; exact h p)

theorem dist_le_invariantDist (x y : K) : dist x y ≤ invariantDist x y := by
  simpa [translateDist] using translateDist_le x y (1,1)

theorem invariantDist_self (x : K) : invariantDist x x = 0 :=
  le_antisymm (invariantDist_le fun p => by simp [translateDist])
    (by simpa using dist_le_invariantDist x x)

omit [CompactSpace K] [IsTopologicalGroup K] in
theorem invariantDist_comm (x y : K) : invariantDist x y = invariantDist y x := by
  unfold invariantDist
  congr 1
  apply congrArg Set.range
  funext p
  exact dist_comm _ _

theorem invariantDist_triangle (x y z : K) :
    invariantDist x z ≤ invariantDist x y + invariantDist y z := by
  apply invariantDist_le
  intro p
  exact (dist_triangle (p.1*x*p.2) (p.1*y*p.2) (p.1*z*p.2)).trans
    (add_le_add (translateDist_le x y p) (translateDist_le y z p))

theorem invariantDist_left (k x y : K) : invariantDist (k*x) (k*y) = invariantDist x y := by
  apply le_antisymm
  · apply invariantDist_le
    intro p
    simpa [translateDist,mul_assoc] using translateDist_le x y (p.1*k,p.2)
  · apply invariantDist_le
    intro p
    simpa [translateDist,mul_assoc] using translateDist_le (k*x) (k*y) (p.1*k⁻¹,p.2)

theorem invariantDist_right (k x y : K) : invariantDist (x*k) (y*k) = invariantDist x y := by
  apply le_antisymm
  · apply invariantDist_le
    intro p
    simpa [translateDist,mul_assoc] using translateDist_le x y (p.1,k*p.2)
  · apply invariantDist_le
    intro p
    simpa [translateDist,mul_assoc] using translateDist_le (x*k) (y*k) (p.1,k⁻¹*p.2)

@[instance_reducible]
def invariantMetric : MetricSpace K :=
  MetricSpace.ofDistTopology invariantDist invariantDist_self invariantDist_comm invariantDist_triangle
    (by
      intro s
      constructor
      · intro os x hx
        obtain ⟨ε,pos,ball⟩ := Metric.isOpen_iff.mp os x hx
        exact ⟨ε,pos,fun y hy => ball (by
          rw [Metric.mem_ball,dist_comm]
          exact (dist_le_invariantDist x y).trans_lt hy)⟩
      · intro h
        rw [isOpen_iff_mem_nhds]
        intro x hx
        obtain ⟨ε,pos,ball⟩ := h x hx
        let D := fun y : K => invariantDist x y
        have cd : Continuous D := invariantDist_continuous.comp (continuous_const.prodMk continuous_id)
        have openBall : IsOpen (D ⁻¹' Iio ε) := isOpen_Iio.preimage cd
        have xIn : x ∈ D ⁻¹' Iio ε := by simpa [D,invariantDist_self] using pos
        exact Filter.mem_of_superset (openBall.mem_nhds xIn) (fun _ hy => ball _ hy))
    (fun x y h => eq_of_dist_eq_zero (le_antisymm ((dist_le_invariantDist x y).trans_eq h) dist_nonneg))

theorem invariantMetric_isometric :
    letI := invariantMetric (K := K)
    IsIsometricSMul K K ∧ IsIsometricSMul Kᵐᵒᵖ K := by
  have left := invariantDist_left (K := K)
  have right := invariantDist_right (K := K)
  let := invariantMetric (K := K)
  exact ⟨⟨fun k => Isometry.of_dist_eq (left k)⟩,
    ⟨fun k => Isometry.of_dist_eq (right k.unop)⟩⟩

end CompactLascar
