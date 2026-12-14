module

public import CompactLascarProof.AdmissibleTheory

@[expose] public section


/-! Diagrams with identity functions and constant labels give
models of the universal theory in every nonempty size. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe uG uI uH w
variable {G : Type uG} {I : Type uI} {H : I → Type uH} {M : Mesh}
variable [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
variable [∀ j, Group (H j)] [∀ j, MetricSpace (H j)]
variable [∀ j, IsIsometricSMul (H j) (H j)] [∀ j, IsIsometricSMul (H j)ᵐᵒᵖ (H j)]
variable {g : FamilyNets M H} {π : Maps G H}

omit [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [∀ j, IsIsometricSMul (H j) (H j)] [∀ j, IsIsometricSMul (H j)ᵐᵒᵖ (H j)] in
theorem constant_diagram (V : Type w) [LinearOrder V] :
    Diagram g π (whole : V → Prop) (fun _ _ x => x) (fun _ _ _ _ => 1) (fun _ => 1) := by
  refine ⟨fun i => ⟨?_,?_,?_⟩,fun i k _ _ _ _ => (g i).one k⟩
  · intro k
    exact ⟨fun _ _ => rfl,fun _ _ _ _ => (inv_one : (1 : H i)⁻¹ = 1).symm⟩
  · intro k
    constructor
    · intro x y hx hy ne
      have p : 0 ≤ price (names (fun _ _ (x : V) => x) k) x y := by unfold price bit; split <;> split <;> norm_num
      simpa using mul_nonneg p (M.level k).rp.le
    · intro Y P legal conn
      obtain ⟨⟨x,y⟩, he⟩ := conn.1
      have h := legal (x,y) he
      obtain ⟨j,eq⟩ := h.2.2.2.2.1
      exact (h.2.2.1 eq).elim
  · intro k x y hx hy
    simpa [coord, ratio] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (M.level k).rp.le

theorem admissible_satisfiable (hc : ∀ j, Continuous (π j)) :
    (admissibleTheory.{uG,uI,uH,w} g π).IsSatisfiable := by
  let V := PUnit.{max uG uI uH w + 1}
  let ord : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
  let := ord
  let s := diagramStructure g π (fun _ _ (x : V) => x) (fun _ _ _ _ => 1) (fun _ => 1)
  let := s
  have hm := (admissibleTheory_iff.{uG,uI,uH,w} g π hc V).mpr
    ⟨ord,_,_,_,constant_diagram (g := g) (π := π) V,rfl⟩
  let := hm
  exact Theory.Model.isSatisfiable V

end CompactLascar
