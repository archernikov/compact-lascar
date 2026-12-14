module

public import CompactLascarProof.DiagramRestriction
public import Mathlib.ModelTheory.Semantics

@[expose] public section


/-! Finitely many term values suffice for evaluation in reset diagrams. -/
noncomputable section
open scoped Classical
open FirstOrder
namespace CompactLascar

variable {M : Mesh} {G I V α : Type*} {H : I → Type*}
variable [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable (f : Functions V) (U : Many V H) (t : V → G) (a : α → V)

def termValues : (diagramLanguage g π).Term α → Finset V
  | .var x => {a x}
  | .func s ts =>
      insert (@FirstOrder.Language.Term.realize _ V (diagramStructure g π f U t) _ a (.func s ts))
        (Finset.univ.biUnion fun i => termValues (ts i))

theorem term_realize_reset (D : V → Prop) (w : (diagramLanguage g π).Term α)
    (h : ∀ x ∈ termValues f U t a w, D x) :
    @FirstOrder.Language.Term.realize _ V
      (diagramStructure g π (resetFunctions D f) U t) _ a w =
    @FirstOrder.Language.Term.realize _ V (diagramStructure g π f U t) _ a w := by
  induction w with
  | var => rfl
  | @func n s ts ih =>
    have hval := h _ (Finset.mem_insert_self _ _)
    have harg : ∀ i, @FirstOrder.Language.Term.realize _ V
        (diagramStructure g π (resetFunctions D f) U t) _ a (ts i) =
        @FirstOrder.Language.Term.realize _ V (diagramStructure g π f U t) _ a (ts i) :=
      fun i => ih i (fun x hx => h x (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)))
    cases n with
    | zero => exact Empty.elim s
    | succ n =>
      cases n with
      | zero =>
        change D (f s.1 s.2 (@FirstOrder.Language.Term.realize _ V
          (diagramStructure g π f U t) _ a (ts 0))) at hval
        change resetFunctions D f s.1 s.2 (@FirstOrder.Language.Term.realize _ V
          (diagramStructure g π (resetFunctions D f) U t) _ a (ts 0)) = _
        rw [harg 0]
        exact ite_eq_left hval
      | succ n => exact Empty.elim s

end CompactLascar
