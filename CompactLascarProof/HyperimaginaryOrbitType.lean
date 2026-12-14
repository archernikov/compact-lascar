module

public import CompactLascarProof.Statement
public import CompactLascarProof.Hyperimaginaries
public import CompactLascarProof.SmallTupleHomogeneity
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup

@[expose] public section


/-! A small real tuple's orbit under the stabilizer of specified
hyperimaginary classes is type-definable over real representatives
of those classes. -/
noncomputable section
open scoped Classical FirstOrder
open Set FirstOrder Language
namespace CompactLascar

universe u v w l
variable {L : Language.{u,v}} {V : Type (max u v w+1)} [L.Structure V] [Nonempty V]
variable {P : Type (max u v w+1)}

namespace HyperClassConstraint

variable (C : HyperClassConstraint.{u,v,max u v w+1,l,_} L V P)

def tests (A : Set V) (includes : ∀ j, C.representative j ∈ A)
    (φ : L.Formula (C.sort.Arity ⊕ C.sort.Arity)) : L[[A]].Formula P :=
  BoundedFormula.constantsVarsEquiv.symm (φ.relabel
    (Sum.map (fun j => ⟨C.representative j,includes j⟩) C.positions))

omit [Nonempty V] in
theorem realize_tests {A : Set V} (includes : ∀ j, C.representative j ∈ A)
    (φ : L.Formula (C.sort.Arity ⊕ C.sort.Arity)) (x : P → V) :
    (C.tests A includes φ).Realize x ↔ φ.Realize (Sum.elim C.representative (x ∘ C.positions)) := by
  rw [show (C.tests A includes φ).Realize x ↔ _ from
    assignedConstants_eval (Subtype.val : A → V) (C.tests A includes φ) x]
  unfold tests
  rw [Equiv.apply_symm_apply,Formula.realize_relabel]
  have eq : Sum.elim (Subtype.val : A → V) x ∘
      Sum.map (fun j => ⟨C.representative j,includes j⟩) C.positions =
      Sum.elim C.representative (x ∘ C.positions) := by
    funext i
    cases i <;> rfl
  rw [eq]

end HyperClassConstraint

set_option maxHeartbeats 1500000 in
theorem exists_type_for_hyperimaginary_orbit
    (sat : TupleSaturated L V requestCardinal.{max u v w})
    (card : Cardinal.mk V = requestCardinal.{max u v w})
    (small : Small.{max u v w} P) (a : P → V)
    {J : Type*} (C : J → HyperClassConstraint.{u,v,max u v w+1,l,_} L V P)
    (source : ∀ i j, (C i).representative j = a ((C i).positions j))
    (A : Set V) (includes : ∀ i j, (C i).representative j ∈ A) :
    let H := fixingSubgroup (languageAutomorphisms L V) (Set.range (fun i => (C i).point))
    ∃ type : Set (L[[A]].Formula P), ∀ b : P → V,
      (∀ φ ∈ type, (φ : L[[A]].Formula P).Realize b) ↔
        ∃ σ : H, b = fun i => σ.val • a i := by
  let H := fixingSubgroup (languageAutomorphisms L V) (Set.range (fun i => (C i).point))
  let inc := L.lhomWithConstants A
  let first := inc.onFormula '' {φ : L.Formula P | φ.Realize a}
  let rest : Set (L[[A]].Formula P) := ⋃ i, (C i).tests A (includes i) '' (C i).sort.formulas
  refine ⟨first ∪ rest,fun b => ?_⟩
  constructor
  · intro yes
    have imp (φ : L.Formula P) (h : φ.Realize a) : φ.Realize b :=
      (inc.realize_onFormula φ).mp (yes (inc.onFormula φ) (.inl ⟨φ,h,rfl⟩))
    have same (φ : L.Formula P) : φ.Realize a ↔ φ.Realize b :=
      ⟨imp φ,fun h => by
        by_contra no
        exact Formula.realize_not.mp (imp φ.not (Formula.realize_not.mpr no)) h⟩
    obtain ⟨σ,hσ⟩ := smallTupleHomogeneous_of_requestCardinal.{u,v,w} sat card small a b same
    have fix : σ ∈ H := (mem_fixingSubgroup_iff _).mpr (by
      rintro _ ⟨i,rfl⟩
      change σ • Hyperimaginary.mk _ _ (C i).sort (C i).representative = _
      rw [Hyperimaginary.smul_mk]
      apply (Hyperimaginary.mk_eq_iff _ _ (C i).sort _ _).mpr
      apply (C i).sort.equivalent.symm
      intro φ hφ
      have e : (fun j => σ • (C i).representative j) = b ∘ (C i).positions :=
        funext fun j => (congrArg (fun x => σ • x) (source i j)).trans (hσ _)
      rw [e]
      exact ((C i).realize_tests (includes i) φ b).mp
        (yes ((C i).tests A (includes i) φ) (.inr (mem_iUnion.mpr ⟨i,⟨φ,hφ,rfl⟩⟩))))
    exact ⟨⟨σ,fix⟩,funext fun i => (hσ i).symm⟩
  · rintro ⟨σ,rfl⟩ φ (hφ | hφ)
    · obtain ⟨θ,hθ,rfl⟩ := hφ
      apply (inc.realize_onFormula θ).mpr
      let f := languageAutomorphismEquiv L V σ.val
      have eq : f ∘ a = fun i => σ.val • a i := funext fun i =>
        languageAutomorphismEquiv_apply L V σ.val (a i)
      rw [← eq]
      exact (StrongHomClass.realize_formula f θ (v := a)).mpr hθ
    · obtain ⟨i,⟨θ,hθ,rfl⟩⟩ := mem_iUnion.mp hφ
      apply ((C i).realize_tests (includes i) θ _).mpr
      have fix := (mem_fixingSubgroup_iff _).mp σ.property ((C i).point)
        (Set.mem_range_self i)
      change σ.val • Hyperimaginary.mk _ _ (C i).sort (C i).representative = _ at fix
      rw [Hyperimaginary.smul_mk] at fix
      have e := (Hyperimaginary.mk_eq_iff _ _ (C i).sort _ _).mp fix
      have h := (C i).sort.equivalent.symm e θ hθ
      convert h using 1
      funext j
      cases j with
      | inl j => rfl
      | inr j => exact congrArg (fun x => σ.val • x) (source i j).symm

end CompactLascar
