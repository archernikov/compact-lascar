module

public import Mathlib.ModelTheory.Semantics

@[expose] public section


/-! A type synonym carrying a prescribed interpretation of a set
of new constants. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

variable {L : Language} {V A P : Type*} [L.Structure V]

@[nolint unusedArguments]
def AssignedConstants (_a : A → V) : Type _ := V

instance assignedBase (a : A → V) : L.Structure (AssignedConstants a) :=
  inferInstanceAs (L.Structure V)

instance assignedNamed (a : A → V) : (constantsOn A).Structure (AssignedConstants a) :=
  constantsOn.structure a

theorem assignedConstants_eval (a : A → V) (φ : L[[A]].Formula P) (b : P → V) :
    φ.Realize (show P → AssignedConstants a from b) ↔
      (show L.Formula (A ⊕ P) from BoundedFormula.constantsVarsEquiv φ).Realize (Sum.elim a b) := by
  change φ.Realize (show P → AssignedConstants a from b) ↔
    (show L.Formula (A ⊕ P) from BoundedFormula.constantsVarsEquiv φ).Realize
      (show A ⊕ P → AssignedConstants a from Sum.elim a b)
  exact (BoundedFormula.realize_constantsVarsEquiv (φ := φ)
    (v := (show P → AssignedConstants a from b)) (xs := default)).symm

end CompactLascar
