module

public import CompactLascarProof.SimultaneousTypes
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section


/-! The request ultrapower of an infinite structure contains a point
outside the diagonal copy. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe u v w
variable {L : Language.{u,v}} {V α : Type (max u v w)}
variable [L.Structure V] [Nonempty V] [Infinite V]

theorem requestUltrapower_fresh_point (i : α) :
    ∃ y : Ultrapower V (requestFilter L V α),
      ∀ x : V, y ≠ ultrapowerDiagonal (L := L) (requestFilter L V α) x := by
  let A : Set V := Set.univ
  let φ (x : V) : L[[A]].Formula α := ((Term.var i).equal ((L.con ⟨x,trivial⟩).term)).not
  let r : TupleTypeRequest L V α :=
    { parameters := A
      formulas := Set.range φ
      finite := by
        intro s hs
        choose value eq using fun ψ : s => hs ψ.property
        obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset (s.attach.image value)
        refine ⟨fun _ => y,?_⟩
        intro ψ hψ
        let p : s := ⟨ψ,hψ⟩
        have name : φ (value p) = ψ := eq p
        rw [← name]
        have no : y ≠ value p := fun h => hy (h ▸ Finset.mem_image_of_mem _ (Finset.mem_attach _ p))
        change ¬ y = value p
        exact no }
  obtain ⟨a,h⟩ := realize_in_requestUltrapower L V α r
  refine ⟨a i,fun x => ?_⟩
  have yes := h (φ x) (Set.mem_range_self x)
  change ¬ a i = ultrapowerDiagonal (L := L) (requestFilter L V α) x at yes
  exact yes

end CompactLascar
