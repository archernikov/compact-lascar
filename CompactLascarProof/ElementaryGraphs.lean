module

public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.DirectLimit
public import Mathlib.Data.Fintype.Sigma

@[expose] public section


/-! Partial elementary maps represented by their graphs. Their
behavior on tuples is preserved when taking directed unions. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language Set
namespace CompactLascar

universe w
variable (L : Language) (V : Type w) [L.Structure V]

structure ElementaryGraph where
  graph : Set (V × V)
  functional : ∀ {x y z}, (x,y) ∈ graph → (x,z) ∈ graph → y = z
  leftUnique : ∀ {x y z}, (x,z) ∈ graph → (y,z) ∈ graph → x = y
  preserves : ∀ (α : Type w) (a b : α → V), (∀ i, (a i,b i) ∈ graph) →
    ∀ φ : L.Formula α, φ.Realize a ↔ φ.Realize b

variable {L V}

def ElementaryGraph.swap (D : ElementaryGraph L V) : ElementaryGraph L V where
  graph := Prod.swap ⁻¹' D.graph
  functional := D.leftUnique
  leftUnique := D.functional
  preserves := fun α a b hab φ => (D.preserves α b a hab φ).symm

theorem elementaryGraph_realize_restrict {α : Type w} (φ : L.Formula α) (a : α → V) :
    (φ.restrictFreeVar id).Realize (a ∘ (Subtype.val : φ.freeVarFinset → α)) (default : Fin 0 → V) ↔ φ.Realize a :=
  BoundedFormula.realize_restrictFreeVar (v := a ∘ Subtype.val) (v' := a) (fun _ => rfl)

def ElementaryGraph.directedUnion {J : Type*} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    (D : J → ElementaryGraph L V) (mono : ∀ j k, j ≤ k → (D j).graph ⊆ (D k).graph) :
    ElementaryGraph L V where
  graph := ⋃ j, (D j).graph
  functional := by
    intro x y z hi hj
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hi
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hj
    obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
    exact (D k).functional (mono i k hik hi) (mono j k hjk hj)
  leftUnique := by
    intro x y z hi hj
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hi
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hj
    obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
    exact (D k).leftUnique (mono i k hik hi) (mono j k hjk hj)
  preserves := by
    intro α a b hab φ
    have hx (i : φ.freeVarFinset) : ∃ j, (a i.val,b i.val) ∈ (D j).graph :=
      Set.mem_iUnion.mp (hab i.val)
    choose atStage present using hx
    obtain ⟨j,upper⟩ := Finite.bddAbove_range atStage
    have h := (D j).preserves φ.freeVarFinset (a ∘ Subtype.val) (b ∘ Subtype.val)
      (fun i => mono _ _ (upper (Set.mem_range_self i)) (present i)) (φ.restrictFreeVar id)
    exact (elementaryGraph_realize_restrict φ a).symm.trans
      (h.trans (elementaryGraph_realize_restrict φ b))

end CompactLascar
