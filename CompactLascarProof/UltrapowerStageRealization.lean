module

public import CompactLascarProof.FiniteTypeRealization
public import CompactLascarProof.TypeArity
public import CompactLascarProof.NamedFormulaMap

@[expose] public section


/-! Once all named parameters lie in a stage, a request ultrapower
of adequate tuple arity realizes any complete type from an
elementary extension of the final model. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe u v w
variable {L : Language.{u,v}} {V S W P : Type (max u v w)}
variable [L.Structure V] [L.Structure S] [L.Structure W] [Nonempty S]

set_option maxHeartbeats 1000000 in
theorem realize_type_from_stage
    (stage : S ↪ₑ[L] V)
    (step : Ultrapower S (requestFilter L S S) ↪ₑ[L] V)
    (coherent : ∀ x, step (ultrapowerDiagonal (L := L) (requestFilter L S S) x) = stage x)
    (ext : V ↪ₑ[L] W) (A : Set V) (names : A → S) (named : ∀ a, stage (names a) = a.val)
    (arity : P ↪ S) (b : P → W) :
    ∃ a : P → V, ∀ φ : L[[A]].Formula P,
      φ.Realize a ↔ φ.Realize (show P → ext.toEmbedding.withConstants A from b) := by
  let B : Set S := Set.univ
  let n (a : A) : B := ⟨names a,trivial⟩
  let enc (φ : L[[A]].Formula P) : L[[B]].Formula P := (L.lhomWithConstantsMap n).onFormula φ
  let original : Set (L[[A]].Formula P) :=
    {φ | φ.Realize (show P → ext.toEmbedding.withConstants A from b)}
  let outside := (ext.comp stage).toEmbedding.withConstants B
  let given := ext.toEmbedding.withConstants A
  have transferOutside (φ : L[[A]].Formula P) :
      (enc φ).Realize (show P → outside from b) ↔
        φ.Realize (show P → given from b) := by
    let denom (a : A) := ext a.val
    let num (x : B) := ext (stage x.val)
    have eq : num ∘ n = denom := funext fun a => congrArg ext (named a)
    exact realize_named_formula_map n denom num eq φ b
  let req : TupleTypeRequest L S P :=
    {parameters := B
     formulas := enc '' original
     finite := by
       intro s hs
       apply elementary_finiteType (ext.comp stage) B s b
       intro ψ hp
       obtain ⟨φ,yes,rfl⟩ := hs hp
       exact (transferOutside φ).mpr yes }
  let e : S ↪ₑ[L] Ultrapower S (requestFilter L S S) := ultrapowerDiagonal (requestFilter L S S)
  have all : RealizesRequests e S := realize_in_requestUltrapower L S S
  obtain ⟨w,hw⟩ := realizesRequests_of_embedding e arity all req
  let a : P → V := step ∘ w
  have liftTrue (φ : L[[A]].Formula P) :
      (enc φ).Realize (show P → e.toEmbedding.withConstants B from w) ↔ (enc φ).Realize
        (show P → (step.comp e).toEmbedding.withConstants B from a) := by
    let src := e.toEmbedding.withConstants B
    let dst := (step.comp e).toEmbedding.withConstants B
    let ψ : L.Formula (B ⊕ P) := BoundedFormula.constantsVarsEquiv (enc φ)
    have h := step.map_formula ψ
      (Sum.elim (fun x : B => e x.val) w)
    have lh : (enc φ).Realize (show P → src from w) ↔
        ψ.Realize
          (Sum.elim (fun x : B => e x.val) w) :=
      by
        change (enc φ).Realize (show P → src from w) ↔
          ψ.Realize (show B ⊕ P → src from Sum.elim (fun x : B => e x.val) w)
        exact (BoundedFormula.realize_constantsVarsEquiv
          (φ := enc φ) (v := (show P → src from w)) (xs := default)).symm
    have rh : ψ.Realize
          (Sum.elim (fun x : B => step (e x.val)) a) ↔
        (enc φ).Realize (show P → dst from a) :=
      by
        change ψ.Realize (show B ⊕ P → dst from Sum.elim (fun x : B => step (e x.val)) a) ↔
          (enc φ).Realize (show P → dst from a)
        exact BoundedFormula.realize_constantsVarsEquiv
          (φ := enc φ) (v := (show P → dst from a)) (xs := default)
    rw [Sum.comp_elim] at h
    exact lh.trans (h.symm.trans rh)
  have transferInside (φ : L[[A]].Formula P) :
      (enc φ).Realize (show P → (step.comp e).toEmbedding.withConstants B from a) ↔ φ.Realize a := by
    let num (x : B) := step (e x.val)
    have eq : num ∘ n = Subtype.val := by
      funext x
      exact (coherent (names x)).trans (named x)
    exact realize_named_formula_map n Subtype.val num eq φ a
  have forwards (φ : L[[A]].Formula P) : φ ∈ original → φ.Realize a := by
    intro hv
    exact (transferInside φ).mp ((liftTrue φ).mp (hw (enc φ) ⟨φ,hv,rfl⟩))
  refine ⟨a,fun φ => ⟨?_,forwards φ⟩⟩
  intro h
  by_contra hn
  have neg : φ.not ∈ original := Formula.realize_not.mpr hn
  exact (Formula.realize_not.mp (forwards φ.not neg)) h

end CompactLascar
