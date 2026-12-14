module

public import CompactLascarProof.AdjoinVertices

@[expose] public section


/-! The unreduced unary function equations are retained in the trace.
This matters when an old vertex happens to be a fixed point. -/
noncomputable section
open FirstOrder
namespace CompactLascar

variable {V W G I α J : Type*} {H : I → Type*} {M : Mesh}
variable [Fintype α] [Fintype J] [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {f : Functions V} {U : Many V H} {t : V → G}
variable {d : Functions W} {A : Many W H} {o : W → G}

theorem traceFunction_transport (E : DiagramPrefix g π)
    (τ : J → (diagramLanguage g π).Term α) (a : α → V) (b : α → W)
    (sat : letI := diagramStructure g π f U t
           letI := diagramStructure g π d A o
           (traceCondition E τ a).Realize b)
    (n : ℕ) (hn : n ≤ E.level) (k : Fin n) (x y : J) :
    (f n k (interpretedTerms f U t τ a x) = interpretedTerms f U t τ a y) ↔
      (d n k (interpretedTerms d A o τ b x) = interpretedTerms d A o τ b y) := by
  let := diagramStructure g π f U t
  let := diagramStructure g π d A o
  have obs := (traceCondition_iff E τ a b).mp sat
    (.inr (.inr (.inl (⟨⟨n,Nat.lt_succ_of_le hn⟩,k⟩,x,y))))
  change ((Language.Functions.apply₁
    (show (diagramLanguage g π).Functions 1 from ⟨n,k⟩) (τ x)).equal (τ y)).Realize b ↔
    ((Language.Functions.apply₁
    (show (diagramLanguage g π).Functions 1 from ⟨n,k⟩) (τ x)).equal (τ y)).Realize a at obs
  rw [Language.Formula.realize_equal,Language.Formula.realize_equal] at obs
  exact obs.symm

end CompactLascar
