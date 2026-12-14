module

public import CompactLascarProof.PadOldDiagram

@[expose] public section


/-! Align phases on an overlap using equality of ordered differences. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V G : Type*} [Group G]

theorem alignPhases (D : V → Prop) (t z : V → G)
    (agree : ∀ x y, D x → D y → ratio z x y = ratio t x y) :
    ∃ b : G, ∀ x, D x → move b z x = t x := by
  by_cases h : ∃ x, D x
  · obtain ⟨a,ha⟩ := h
    refine ⟨t a * (z a)⁻¹,fun x hx => ?_⟩
    have eq := congrArg (fun v => t a * v) (agree a x ha hx)
    simpa [move,ratio,mul_assoc] using eq
  · exact ⟨1,fun x hx => (h ⟨x,hx⟩).elim⟩

variable {I : Type*} {H : I → Type*} {M : Mesh}
variable [LinearOrder V] [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {X : V → Prop} {d j : Functions V} {A B : Many V H} {o z : V → G}

theorem Extends.align (e : Extends X d A o j B z) (m : Diagram g π whole j B z) :
    ∃ z' : V → G, Diagram g π whole j B z' ∧
      (∀ x, old X x → z' x = o x) ∧ (∀ x y, ratio z' x y = ratio z x y) := by
  have agree : ∀ x y, old X x → old X y → ratio z x y = ratio o x y := by
    intro x y hx hy
    exact congrArg Prod.snd (e.pairs x y hx hy)
  obtain ⟨b,hb⟩ := alignPhases (old X) o z agree
  exact ⟨move b z,m.translate b,hb,fun x y => by simp [move,ratio,mul_assoc]⟩

end CompactLascar
