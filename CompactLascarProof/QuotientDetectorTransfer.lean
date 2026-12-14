module

public import CompactLascarProof.ClosedNormalQuotientPool

@[expose] public section


/-! A detecting map into any compact metrizable quotient contributes
the canonical quotient by its kernel to the pool. -/
noncomputable section
open scoped Classical Topology
open Set TopologicalSpace
namespace CompactLascar

universe u v
variable {G : Type u} {H : Type v}
variable [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
variable [Group H] [TopologicalSpace H] [T2Space H] [MetrizableSpace H] [IsTopologicalGroup H]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem transfer_metric_detector (q : G →* H) (cq : Continuous q)
    (surj : Function.Surjective q) (openH : IsOpen (connectedComponent (1 : H)))
    (N : Subgroup G) (conn : IsConnected (N : Set G))
    (moved : ∃ x ∈ N, q x ≠ 1)
    (onto : ∀ y ∈ connectedComponent (1 : H), ∃ x ∈ N, q x = y) :
    ∃ i : MetricQuotientIndex G, (∃ x ∈ N, i.projection x ≠ 1) ∧
      ∀ y ∈ connectedComponent (1 : i.target), ∃ x ∈ N, i.projection x = y := by
  let K := q.ker
  let e := QuotientGroup.quotientKerEquivOfSurjective q surj
  have eq (x : G) : e (QuotientGroup.mk x) = q x := rfl
  have ce : Continuous e :=
    (QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr cq
  let f : G ⧸ K ≃ₜ H := ce.homeoOfEquivCompactToT2
  have fone : f 1 = 1 := map_one e
  have fine : f.symm (1 : H) = 1 := by rw [← fone,f.symm_apply_apply]
  have comps : f ⁻¹' connectedComponent (1 : H) = connectedComponent (1 : G ⧸ K) := by
    ext x
    constructor
    · intro hx
      have h := f.symm.continuous.image_connectedComponent_subset (1 : H) ⟨f x,hx,f.symm_apply_apply x⟩
      rwa [fine] at h
    · intro hx
      change f x ∈ connectedComponent (1 : H)
      rw [← fone]
      exact f.continuous.image_connectedComponent_subset 1 ⟨x,hx,rfl⟩
  obtain ⟨d,hd,hne⟩ := moved
  have qd : q d ∈ connectedComponent (1 : H) := by
    rw [← map_one q]
    exact cq.image_connectedComponent_subset 1 ⟨d,conn.2.subset_connectedComponent N.one_mem hd,rfl⟩
  have hk : (QuotientGroup.mk d : G ⧸ K) ≠ 1 := fun h =>
    hne ((congrArg f h).trans fone)
  let i : MetricQuotientIndex G :=
    {kernel := K
     normal := inferInstance
     closed := isClosed_eq cq continuous_const
     metric := f.isEmbedding.metrizableSpace
     openComponent := comps ▸ openH.preimage f.continuous
     nontrivialComponent := ⟨QuotientGroup.mk d,comps ▸ qd,hk⟩}
  refine ⟨i,⟨d,hd,hk⟩,?_⟩
  intro y hy
  have fhy : f y ∈ connectedComponent (1 : H) := (Set.ext_iff.mp comps y).mpr hy
  obtain ⟨x,hx,hq⟩ := onto (f y) fhy
  exact ⟨x,hx,f.injective hq⟩

end CompactLascar
