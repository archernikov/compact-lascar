module

public import CompactLascarProof.CompactLascar

@[expose] public section


/-! The bound in a scale is a proof parameter. Changing it preserves
the language and all admissibility conditions. -/
noncomputable section
open scoped Classical
namespace CompactLascar

def Scale.rebound (s : Scale) (l : ℕ) : Scale := { s with l := l }

def Mesh.rebound (M : Mesh) (l : ℕ) : Mesh where
  level := fun n => (M.level n).rebound l
  next := M.next
  thin := M.thin
  tol := M.tol

def Mesh.Rapid (M : Mesh) : Prop :=
  ∀ c : ℝ, ∃ N : ℕ, ∀ n, N ≤ n →
    c*(M.level n).s ≤ (M.level n).δ ∧ c*(M.level n).δ ≤ (M.level n).r

theorem Mesh.Rapid.regular {M : Mesh} (h : M.Rapid) (l : ℕ) :
    Regular (M.rebound l) l := ⟨fun _ => rfl,h⟩

def Nets.rebound {M : Mesh} {H : Type*} [Group H] [MetricSpace H]
    (g : Nets M H) (l : ℕ) : Nets (M.rebound l) H :=
  ⟨g.alphabet,g.one,g.inv,g.cover⟩

section Patterns
variable {V H : Type*} [LinearOrder V] [Group H] [MetricSpace H]
variable {s : Scale} {X : V → Prop} {U A : Table V H}

omit [LinearOrder V] in
theorem good_rebound (l : ℕ) (P : Edges V) (v : V → H) :
    (testData (s.rebound l) X U A).Good P v ↔ (testData s X U A).Good P v := by
  induction P using Finset.strongInductionOn generalizing v with
  | _ P ih =>
    rw [Data.Good,Data.Good]
    constructor
    · rintro ⟨err,bd,near⟩
      refine ⟨err,bd,?_⟩
      intro Q sub conn
      obtain ⟨u,good,dist⟩ := near Q sub conn
      exact ⟨u,(ih Q sub u).mp good,dist⟩
    · rintro ⟨err,bd,near⟩
      refine ⟨err,bd,?_⟩
      intro Q sub conn
      obtain ⟨u,good,dist⟩ := near Q sub conn
      exact ⟨u,(ih Q sub u).mpr good,dist⟩

theorem rule_rebound {Z : V → Prop} {F : Relation V} (l : ℕ) :
    Rule (s.rebound l) Z F U A ↔ Rule s Z F U A := by
  constructor
  · intro h
    refine ⟨h.pair,?_⟩
    intro X P legal conn
    obtain ⟨v,good,near⟩ := h.patterns X P legal conn
    exact ⟨v,(good_rebound l P v).mp good,near⟩
  · intro h
    refine ⟨h.pair,?_⟩
    intro X P legal conn
    obtain ⟨v,good,near⟩ := h.patterns X P legal conn
    exact ⟨v,(good_rebound l P v).mpr good,near⟩
end Patterns

section Diagrams
variable {G I V : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [LinearOrder V] [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {Z : V → Prop} {f : Functions V} {U : Many V H} {t : V → G}

theorem diagram_rebound (l : ℕ) :
    Diagram (fun i => (g i).rebound l) π Z f U t ↔ Diagram g π Z f U t := by
  constructor
  · intro h
    exact ⟨fun i => ⟨(h.valid i).norm,fun n => (rule_rebound l).mp ((h.valid i).rules n),
      (h.valid i).approx⟩,h.mem⟩
  · intro h
    exact ⟨fun i => ⟨(h.valid i).norm,fun n => (rule_rebound l).mpr ((h.valid i).rules n),
      (h.valid i).approx⟩,h.mem⟩

end Diagrams

section Extension
variable {G I V : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
variable [LinearOrder V] [Fintype V]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {X : V → Prop} {f : Functions V} {U : Many V H} {t : V → G}

theorem lemma_5_1_rapid (reg : M.Rapid)
    (hc : ∀ i, Continuous (π i)) (ker : IsTotallyDisconnected {u | ∀ i, π i u = 1})
    (op : OpenProjections π)
    (m : Diagram g π whole f U t) (hf : Keeps X f) (E : Prefix I (Marker g π)) :
    ∃ E' : Prefix I (Marker g π), E'.Refines E ∧
      ∀ d A o, Keeps X d → Diagram g π (old X) d A o → Agree E' (old X) f U t d A o →
        ∃ j B z, Diagram g π whole j B z ∧ Extends X d A o j B z ∧
          Agree E whole f U t j B z := by
  let l := budget (Fintype.card V)
  let g' : FamilyNets (M.rebound l) H := fun i => (g i).rebound l
  have m' : Diagram g' π whole f U t := (diagram_rebound l).mpr m
  let E₀ : Prefix I (Marker g' π) := E
  obtain ⟨E',refines,ext⟩ := lemma_5_1 (reg.regular l) hc ker op m' hf E₀
  let E₁ : Prefix I (Marker g π) := E'
  refine ⟨E₁,refines,?_⟩
  intro d A o keep oldModel agree
  have a' : Agree (g := g') E' (old X) f U t d A o := ⟨agree.funcs,agree.labels,agree.tests⟩
  obtain ⟨j,B,z,good,extend,same⟩ := ext d A o keep (diagram_rebound l |>.mpr oldModel) a'
  exact ⟨j,B,z,(diagram_rebound l).mp good,extend,⟨same.funcs,same.labels,same.tests⟩⟩

end Extension
end CompactLascar
