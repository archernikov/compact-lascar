module

public import CompactLascarProof.SimultaneousTypes
public import CompactLascarProof.SmallSyntax

@[expose] public section


/-! The request ultrapower stays small when its carrier, tuple arity,
and language symbols are small. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe s w
variable {L : Language} {V α : Type w} [L.Structure V] [Nonempty V]
variable [Small.{s} V] [Small.{s} α]
variable [Small.{s} (Σ n, L.Functions n)] [Small.{s} (Σ n, L.Relations n)]

instance small_requestFormula (A : Set V) : Small.{s} (L[[A]].Formula α) := by
  let := small_functionsWithConstants (L := L) (α := A)
  let := small_relationsWithConstants (L := L) (α := A)
  exact small_formulas

instance small_tupleRequests : Small.{s} (TupleTypeRequest L V α) := by
  let encode (r : TupleTypeRequest L V α) :
      Σ A : Set V, Set (L[[A]].Formula α) := ⟨r.parameters,r.formulas⟩
  apply small_of_injective (f := encode)
  rintro ⟨A,p,hp⟩ ⟨B,q,hq⟩ eq
  have e : A = B := congrArg Sigma.fst eq
  subst B
  obtain rfl : p = q := eq_of_heq (Sigma.mk.inj eq).2
  rfl

instance small_requestClause : Small.{s} (RequestClause L V α) := inferInstance

omit [Nonempty V] in
theorem small_requestUltrapower : Small.{s} (Ultrapower V (requestFilter L V α)) := by
  let Q := RequestClause L V α
  let J := Finset Q
  let : Small.{s} J :=
    small_of_injective (f := fun x : J => (x : Set Q)) Finset.coe_injective
  let F := requestFilter L V α
  change Small.{s} ((F : Filter J).Product (fun _ => V))
  unfold Filter.Product
  infer_instance

end CompactLascar
