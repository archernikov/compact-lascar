module

public import CompactLascarProof.AdmissibleCompletionIn
public import CompactLascarProof.UltrapowerIteration
public import Mathlib.ModelTheory.Skolem

@[expose] public section


/-! The admissible companion has an infinite model. Completeness
then makes every model infinite, and downward Löwenheim–Skolem
provides a small starting model for the request iteration. -/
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

theorem admissibleCompanion_infinite_model (hc : ∀ j, Continuous (π j)) :
    ∃ X : WideElementaryModel.{0,max uG uI uH,max uG uI uH w}
      (admissibleCompanionIn.{uG,uI,uH,max uG uI uH w+1} g π), Infinite X := by
  let V := ULift.{max uG uI uH w+1} ℕ
  let ord : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
  let := ord
  let s := diagramStructure g π (fun _ _ (x : V) => x) (fun _ _ _ _ => 1) (fun _ => 1)
  let := s
  let T := admissibleTheory.{uG,uI,uH,max uG uI uH w+1} g π
  have m : V ⊨ T := (admissibleTheory_iff.{uG,uI,uH,max uG uI uH w+1} g π hc V).mpr
    ⟨ord,_,_,_,constant_diagram (g := g) (π := π) V,rfl⟩
  let V₀ : T.ModelType.{0,max uG uI uH,max uG uI uH w+1} :=
    {Carrier := V, struc := s, is_model := m}
  obtain ⟨X,⟨e⟩⟩ := model_embeds_ec_axioms.{0,max uG uI uH,max uG uI uH w+1} V₀
  have : Infinite V₀ := inferInstanceAs (Infinite V)
  exact ⟨X,Infinite.of_injective e e.injective⟩

theorem admissibleCompanion_small_start (hc : ∀ j, Continuous (π j))
    (complete : (admissibleCompanionIn.{uG,uI,uH,max uG uI uH w+1} g π).IsComplete) :
    let T := admissibleCompanionIn.{uG,uI,uH,max uG uI uH w+1} g π
    (∃ X : WideElementaryModel.{0,max uG uI uH,max uG uI uH w} T, Small.{max uG uI uH w} X) ∧
      (∀ Y : WideElementaryModel.{0,max uG uI uH,max uG uI uH w} T, Infinite Y) := by
  let L := diagramLanguage g π
  obtain ⟨X,hX⟩ := admissibleCompanion_infinite_model.{uG,uI,uH,w} (g := g) hc
  constructor
  · obtain ⟨S,hS⟩ := exists_small_elementarySubstructure L X
    let := hS
    let T := admissibleCompanionIn.{uG,uI,uH,max uG uI uH w+1} g π
    let X' : WideElementaryModel.{0,max uG uI uH,max uG uI uH w} T :=
      {Carrier := S,is_model := (S.theory_model_iff T).mpr X.is_model}
    exact ⟨X',(small_lift.{_,w,max uG uI uH} (↥S))⟩
  · intro Y
    let := X.is_model
    let := Y.is_model
    have h : X ≅[L] Y := (complete.eq_complete_theory X).symm.trans (complete.eq_complete_theory Y)
    exact h.infinite_iff.mp hX

end CompactLascar
