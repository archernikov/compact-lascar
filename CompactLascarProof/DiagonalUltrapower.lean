module

public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.ModelTheory.ElementaryMaps

@[expose] public section


/-! The diagonal of an ultrapower is elementary. Named parameters
can be passed through Łoś's theorem by treating them as variables. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language Filter
namespace CompactLascar

variable {L : Language} {V ι : Type*} [L.Structure V] [Nonempty V]
variable (F : Ultrafilter ι)

abbrev Ultrapower (V : Type*) (F : Ultrafilter ι) :=
  (F : Filter ι).Product (fun _ => V)

def ultrapowerDiagonal : V ↪ₑ[L] Ultrapower V F where
  toFun x := ((fun _ : ι => x) : Ultrapower V F)
  map_formula' := by
    intro n φ a
    change φ.Realize (fun i => ((fun _ : ι => a i) : Ultrapower V F)) ↔ φ.Realize a
    simpa only [Filter.eventually_const,Function.comp_def] using
      Language.Ultraproduct.realize_formula_cast (u := F) (M := fun _ => V) φ
        (fun i _ => a i)

theorem ultrapower_realize_withParameters {α : Type*} (A : Set V)
    (φ : L[[A]].Formula α) (a : α → ι → V) :
    φ.Realize (fun i => (show (ultrapowerDiagonal (L := L) F).toEmbedding.withConstants A from (a i : Ultrapower V F))) ↔
      ∀ᶠ j in F, φ.Realize (fun i => a i j) := by
  let e := ultrapowerDiagonal (L := L) (V := V) F
  let N := e.toEmbedding.withConstants A
  let ψ : L.Formula (A ⊕ α) := BoundedFormula.constantsVarsEquiv φ
  let vals : (A ⊕ α) → ι → V := Sum.elim (fun x _ => x.val) a
  have first : φ.Realize (fun i => (show N from (a i : Ultrapower V F))) ↔ ψ.Realize (fun i => (vals i : Ultrapower V F)) := by
    have Eq : (fun i => (vals i : Ultrapower V F)) =
        Sum.elim (fun x : A => ((L.con x : (L[[A]]).Constants) : N)) (fun i => (show N from (a i : Ultrapower V F))) := by
      funext i
      cases i <;> rfl
    change φ.Realize (fun i => (show N from (a i : Ultrapower V F))) ↔ ψ.Realize (fun i => (show N from (vals i : Ultrapower V F)))
    rw [Eq]
    exact BoundedFormula.realize_constantsVarsEquiv.symm
  exact first.trans ((Language.Ultraproduct.realize_formula_cast (u := F) ψ vals).trans
    (Filter.eventually_congr (Filter.Eventually.of_forall fun j => by
      have Eq : (fun i => vals i j) = Sum.elim (fun x : A => ((L.con x : (L[[A]]).Constants) : V))
          (fun i => a i j) := by funext i; cases i <;> rfl
      rw [Eq]
      exact BoundedFormula.realize_constantsVarsEquiv)))

end CompactLascar
