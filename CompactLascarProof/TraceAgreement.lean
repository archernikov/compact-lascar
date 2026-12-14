module

public import CompactLascarProof.ParameterTrace

@[expose] public section


/-! Reconstructing the prefix on the named old vertices from atomic
observations. Unary functions leaving the named domain are reset. -/
noncomputable section
open scoped Classical
open FirstOrder
namespace CompactLascar

variable {M : Mesh} {G I α J V W : Type*} {H : I → Type*}
variable [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}

def resetAlong (e : J → V) (f : Functions V) : Functions J :=
  fun n k x => if h : ∃ y, f n k (e x) = e y then h.choose else x

theorem resetAlong_comm (e : J → V) (f : Functions V)
    (n : ℕ) (k : Fin n) (x : J) :
    e (resetAlong e f n k x) = resetFunctions (fun z => z ∈ Set.range e) f n k (e x) := by
  have iffRange : (∃ y, f n k (e x) = e y) ↔ f n k (e x) ∈ Set.range e :=
    ⟨fun ⟨y,hy⟩ => ⟨y,hy.symm⟩, fun ⟨y,hy⟩ => ⟨y,hy.symm⟩⟩
  unfold resetFunctions
  by_cases h : ∃ y, f n k (e x) = e y
  · rw [resetAlong, dite_eq_left h, ite_eq_left (iffRange.mp h)]
    exact h.choose_spec.symm
  · rw [resetAlong, dite_eq_right h, ite_eq_right (fun hp => h (iffRange.mpr hp))]

theorem resetAlong_agree {e : J → V} {e' : J → W}
    (_inj : Function.Injective e) (inj' : Function.Injective e')
    {f : Functions V} {d : Functions W} {n : ℕ} {k : Fin n} {x : J}
    (h : ∀ y, f n k (e x) = e y ↔ d n k (e' x) = e' y) :
    resetAlong e' d n k x = resetAlong e f n k x := by
  by_cases hf : ∃ y, f n k (e x) = e y
  · have hd : ∃ y, d n k (e' x) = e' y := ⟨hf.choose,(h _).mp hf.choose_spec⟩
    rw [resetAlong, dite_eq_left hd, resetAlong, dite_eq_left hf]
    exact inj' (hd.choose_spec.symm.trans ((h _).mp hf.choose_spec))
  · have hd : ¬∃ y, d n k (e' x) = e' y := fun hh => hf ⟨hh.choose,(h _).mpr hh.choose_spec⟩
    simp [resetAlong,hf,hd]

variable [Fintype J] [Fintype α]
variable {f : Functions V} {d : Functions W} {U : Many V H} {A : Many W H}
variable {t : V → G} {o : W → G}

abbrev interpretedTerms (f : Functions V) (U : Many V H) (t : V → G)
    (τ : J → (diagramLanguage g π).Term α) (a : α → V) : J → V :=
  fun j => termAt f U t a (τ j)

theorem trace_agrees_functions (E : DiagramPrefix g π) (τ : J → (diagramLanguage g π).Term α)
    (a : α → V) (b : α → W)
    (inj : Function.Injective (interpretedTerms f U t τ a))
    (sat : letI := diagramStructure g π f U t
           letI := diagramStructure g π d A o
           (traceCondition E τ a).Realize b) :
    ∀ n, n ≤ E.level → ∀ k x,
      resetAlong (interpretedTerms d A o τ b) d n k x =
        resetAlong (interpretedTerms f U t τ a) f n k x := by
  let := diagramStructure g π f U t
  let := diagramStructure g π d A o
  have inj' := traceCondition_injective E τ inj sat
  intro n hn k x
  apply resetAlong_agree inj inj'
  intro y
  have obs := (traceCondition_iff E τ a b).mp sat
    (.inr (.inr (.inl (⟨⟨n,Nat.lt_succ_of_le hn⟩,k⟩,x,y))))
  change ((Language.Functions.apply₁
    (show (diagramLanguage g π).Functions 1 from ⟨n,k⟩) (τ x)).equal (τ y)).Realize b ↔
    ((Language.Functions.apply₁
    (show (diagramLanguage g π).Functions 1 from ⟨n,k⟩) (τ x)).equal (τ y)).Realize a at obs
  rw [Language.Formula.realize_equal,Language.Formula.realize_equal] at obs
  exact obs.symm

/-- All restrictions in the finite prefix are determined by the
parameter condition. -/
theorem trace_agrees [LinearOrder V] (m : Diagram g π whole f U t)
    (E : DiagramPrefix g π) (τ : J → (diagramLanguage g π).Term α)
    (a : α → V) (b : α → W)
    (inj : Function.Injective (interpretedTerms f U t τ a))
    (sat : letI := diagramStructure g π f U t
           letI := diagramStructure g π d A o
           (traceCondition E τ a).Realize b) :
    let e := interpretedTerms f U t τ a
    let e' := interpretedTerms d A o τ b
    Agree E whole (resetAlong e f) (fun i n x y => U i n (e x) (e y)) (t ∘ e)
      (resetAlong e' d) (fun i n x y => A i n (e' x) (e' y)) (o ∘ e') := by
  let := diagramStructure g π f U t
  let := diagramStructure g π d A o
  let e := interpretedTerms f U t τ a
  let e' := interpretedTerms d A o τ b
  have tr := (traceCondition_iff E τ a b).mp sat
  refine ⟨fun n hn k x _ => trace_agrees_functions E τ a b inj sat n hn k x, ?_, ?_⟩
  · intro i hi n hn x y _ _
    let s : TraceLabels E := ⟨⟨i,hi⟩,⟨n,Nat.lt_succ_of_le hn⟩,
      ⟨U i n (e x) (e y),m.mem i n _ _ trivial trivial⟩⟩
    have obs := tr (.inr (.inr (.inr (.inl (s,x,y)))))
    let r : (diagramLanguage g π).Relations 2 := .inl ⟨i,n,s.2.2⟩
    change (r.formula₂ (τ x) (τ y)).Realize b ↔ (r.formula₂ (τ x) (τ y)).Realize a at obs
    rw [Language.Formula.realize_rel₂,Language.Formula.realize_rel₂] at obs
    exact obs.mpr rfl
  · intro c hc x y _ _
    have obs := tr (.inr (.inr (.inr (.inr (⟨c,hc⟩,x,y)))))
    let r : (diagramLanguage g π).Relations 2 := .inr c
    change (r.formula₂ (τ x) (τ y)).Realize b ↔ (r.formula₂ (τ x) (τ y)).Realize a at obs
    rw [Language.Formula.realize_rel₂,Language.Formula.realize_rel₂] at obs
    exact obs

end CompactLascar
