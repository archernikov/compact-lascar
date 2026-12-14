module

public import CompactLascarProof.ParameterCondition
public import CompactLascarProof.FormulaPrefix

@[expose] public section


/-! Finite atomic observations for a prefix of the old vertices. -/
noncomputable section
open scoped Classical
open FirstOrder
namespace CompactLascar

variable {M : Mesh} {G I α J : Type*} {H : I → Type*}
variable [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}

abbrev TraceFunctions (E : DiagramPrefix g π) :=
  Σ n : Fin (E.level + 1), Fin n.val

abbrev TraceLabels (E : DiagramPrefix g π) :=
  Σ i : ↥E.active, Σ n : Fin (E.level + 1), ↥((g i.val).alphabet n.val)

abbrev TraceTests (E : DiagramPrefix g π) (J α : Type*) :=
  (J × J) ⊕ ((α × J) ⊕ ((TraceFunctions E × J × J) ⊕
    ((TraceLabels E × J × J) ⊕ (↥E.tests × J × J))))

def traceAtom (E : DiagramPrefix g π) (τ : J → (diagramLanguage g π).Term α) :
    TraceTests E J α → (diagramLanguage g π).Formula α
  | .inl (x,y) => (τ x).equal (τ y)
  | .inr (.inl (i,x)) => (Language.Term.var i).equal (τ x)
  | .inr (.inr (.inl (⟨n,j⟩,x,y))) =>
      let f : (diagramLanguage g π).Functions 1 := ⟨n.val,j⟩
      (f.apply₁ (τ x)).equal (τ y)
  | .inr (.inr (.inr (.inl (⟨i,n,h⟩,x,y)))) =>
      let r : (diagramLanguage g π).Relations 2 := .inl ⟨i.val,n.val,h⟩
      r.formula₂ (τ x) (τ y)
  | .inr (.inr (.inr (.inr (c,x,y)))) =>
      let r : (diagramLanguage g π).Relations 2 := .inr c.val
      r.formula₂ (τ x) (τ y)

theorem traceAtom_qf (E : DiagramPrefix g π) (τ : J → (diagramLanguage g π).Term α)
    (p : TraceTests E J α) : QuantifierFree (traceAtom E τ p) := by
  rcases p with ⟨x,y⟩ | ⟨i,x⟩ | ⟨⟨n,j⟩,x,y⟩ | ⟨⟨i,n,h⟩,x,y⟩ | ⟨c,x,y⟩ <;> exact trivial

def traceObservations [Fintype J] [Fintype α] (E : DiagramPrefix g π)
    (τ : J → (diagramLanguage g π).Term α) : List ((diagramLanguage g π).Formula α) :=
  (Finset.univ : Finset (TraceTests E J α)).toList.map (traceAtom E τ)

variable {V W : Type*} [(diagramLanguage g π).Structure V] [(diagramLanguage g π).Structure W]
variable [Fintype J] [Fintype α]

def traceCondition (E : DiagramPrefix g π) (τ : J → (diagramLanguage g π).Term α)
    (a : α → V) : (diagramLanguage g π).Formula α :=
  parameterCondition a (traceObservations E τ)

theorem traceCondition_qf (E : DiagramPrefix g π) (τ : J → (diagramLanguage g π).Term α)
    (a : α → V) : QuantifierFree (traceCondition E τ a) := by
  apply parameterCondition_qf
  intro φ h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact traceAtom_qf E τ p

theorem traceCondition_iff (E : DiagramPrefix g π) (τ : J → (diagramLanguage g π).Term α)
    (a : α → V) (b : α → W) :
    (traceCondition E τ a).Realize b ↔
      ∀ p : TraceTests E J α, ((traceAtom E τ p).Realize b ↔ (traceAtom E τ p).Realize a) := by
  rw [traceCondition,parameterCondition_realize]
  constructor
  · intro h p
    exact h _ (List.mem_map.mpr ⟨p,by simp,rfl⟩)
  · intro h φ hm
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hm
    exact h p

/-- The terms for distinct old vertices remain distinct at any
realization of the parameter condition. -/
theorem traceCondition_injective (E : DiagramPrefix g π) (τ : J → (diagramLanguage g π).Term α)
    {a : α → V} {b : α → W} (hinj : Function.Injective fun j => (τ j).realize a)
    (sat : (traceCondition E τ a).Realize b) :
    Function.Injective fun j => (τ j).realize b := by
  intro x y eq
  apply hinj
  have h := (traceCondition_iff E τ a b).mp sat (.inl (x,y))
  exact Language.Formula.realize_equal.mp (h.mp (Language.Formula.realize_equal.mpr eq))

theorem traceCondition_parameter (E : DiagramPrefix g π) (τ : J → (diagramLanguage g π).Term α)
    {a : α → V} {b : α → W} (sat : (traceCondition E τ a).Realize b)
    (i : α) (j : J) (eq : a i = (τ j).realize a) :
    b i = (τ j).realize b := by
  have h := (traceCondition_iff E τ a b).mp sat (.inr (.inl (i,j)))
  exact Language.Formula.realize_equal.mp (h.mpr (Language.Formula.realize_equal.mpr eq))

end CompactLascar
