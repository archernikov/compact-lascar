module

public import CompactLascarProof.Statement
public import CompactLascarProof.DiagramAutomorphisms
public import Mathlib.ModelTheory.Semantics

@[expose] public section


/-! Hyperimaginary sorts are quotients of small real tuple spaces by
parameter-free type-definable equivalence relations. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language Set
namespace CompactLascar

universe u v w l
variable (L : Language.{u,v}) (V : Type w) [L.Structure V]

@[simp]
theorem Hyperimaginary.smul_mk (σ : languageAutomorphisms L V)
    (S : HyperimaginarySort.{u,v,w,l} L V) (a : S.Arity → V) :
    σ • Hyperimaginary.mk L V S a = Hyperimaginary.mk L V S (fun i => σ • a i) := rfl

theorem Hyperimaginary.mk_eq_iff (S : HyperimaginarySort.{u,v,w,l} L V)
    (a b : S.Arity → V) :
    Hyperimaginary.mk L V S a = Hyperimaginary.mk L V S b ↔ sameHyperClass L V S.formulas a b := by
  constructor
  · intro eq
    exact Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp eq).2)
  · intro h
    exact congrArg (Sigma.mk S) (Quotient.sound h)

end CompactLascar
