module

public import CompactLascarProof.DiagramLanguage
public import CompactLascarProof.PhaseLimit

@[expose] public section


/-! Clopen predicates commute with phase limits and stabilized labels. -/
noncomputable section
open Filter Topology
namespace CompactLascar

variable {ι G I : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [TopologicalSpace G]
variable [∀ j, Group (H j)] [∀ j, MetricSpace (H j)]
variable {g : FamilyNets M H} {π : Maps G H}

omit [Group G] [∀ j, Group (H j)] in
theorem pairCode_tendsto (F : Filter ι) (p : ι → Word H × G) (q : Word H × G)
    (labels : ∀ j n, ∀ᶠ i in F, (p i).1 j n = q.1 j n)
    (phase : Tendsto (fun i => (p i).2) F (𝓝 q.2)) : Tendsto p F (𝓝 q) := by
  have table : Tendsto (fun i => (p i).1) F (𝓝 q.1) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_pi_nhds.mpr
    intro n
    exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (labels j n))
  exact table.prodMk_nhds phase

theorem holds_limit_iff (F : Filter ι) [F.NeBot] (p : ι → Word H × G) (q : Word H × G)
    (hp : ∀ i, p i ∈ Y g π) (hq : q ∈ Y g π)
    (lim : Tendsto p F (𝓝 q)) (c : Marker g π) :
    (∀ᶠ i in F, Holds c (p i)) ↔ Holds c q := by
  let h (i : ι) : Y g π := ⟨p i,hp i⟩
  let x : Y g π := ⟨q,hq⟩
  have cv : Tendsto h F (𝓝 x) := tendsto_subtype_rng.mpr lim
  rw [holds_at c hq]
  constructor
  · intro yes
    by_contra no
    have hn : c.valᶜ ∈ 𝓝 x := c.property.isClosed.isOpen_compl.mem_nhds no
    have ev : ∀ᶠ i in F, h i ∈ c.valᶜ := cv hn
    obtain ⟨i,hi,hni⟩ := (yes.and ev).exists
    exact hni ((holds_at c (hp i)).mp hi)
  · intro yes
    have hn : c.val ∈ 𝓝 x := c.property.isOpen.mem_nhds yes
    have ev : ∀ᶠ i in F, h i ∈ c.val := cv hn
    exact ev.mono (fun i hi => (holds_at c (hp i)).mpr hi)

end CompactLascar
