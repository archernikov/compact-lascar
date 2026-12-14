module

public import CompactLascarProof.Statement
public import CompactLascarProof.HyperimaginaryRepresentatives
public import CompactLascarProof.GeneratedNonforkingExtension

@[expose] public section


/-! Real witnesses for one-basedness. For each pair of small families of
hyperimaginaries, representatives are independent over a small real set
whose elements are bounded over each family. In a simple theory this
implies independence over the intersection of the two bounded closures:
take bounded closures, increase the base, and restrict the sides. -/
noncomputable section
open scoped Classical FirstOrder
open Set FirstOrder Language
namespace CompactLascar

universe u

variable {G I : Type u} {H : I → Type u} {M : Mesh}
variable [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
variable [∀ j, Group (H j)] [∀ j, MetricSpace (H j)]
variable [∀ j, IsIsometricSMul (H j) (H j)] [∀ j, IsIsometricSMul (H j)ᵐᵒᵖ (H j)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {V : Type (u+1)} [LinearOrder V] [Nonempty V]
variable {f : Functions V} {U : Many V H} {t : V → G}

set_option maxHeartbeats 2000000 in
theorem diagram_hasOneBasedRealWitnesses
    (reg : M.Rapid) (hc : ∀ i, Continuous (π i))
    (ker : IsTotallyDisconnected {x | ∀ i, π i x = 1}) (op : OpenProjections π)
    (m : Diagram g π whole f U t)
    (model : @Theory.Model _ V (diagramStructure g π f U t)
      (admissibleCompanionIn.{u,u,u,u+1} g π))
    (sat : @TupleSaturated (diagramLanguage g π) V (diagramStructure g π f U t)
      requestCardinal.{u}) (card : Cardinal.mk V = requestCardinal.{u}) :
    @HasOneBasedRealWitnesses (diagramLanguage g π) (admissibleCompanionIn.{u,u,u,u+1} g π)
      V (diagramStructure g π f U t) := by
  let := diagramStructure g π f U t
  let := model
  have qe := admissibleCompanionIn_qe.{u,u,u,u+1} (g := g) reg hc ker op
  intro P Q a b smallP smallQ J₁ J₂ E F srcE srcF
  obtain ⟨σ,τ,intersection⟩ :=
    exists_hyperRepresentatives_intersection hc qe m model sat card smallP smallQ a b E F srcE srcF
  let a' (i : P) := σ.val • a i
  let b' (j : Q) := τ.val • b j
  let D := {x : V | GeneratedBy f a' x ∧ GeneratedBy f b' x}
  let := smallP
  let := small_generatedBy f a'
  have smallD : Small.{u} D := small_subset (s := {z | GeneratedBy f a' z}) (fun _ h => h.1)
  refine ⟨σ,τ,D,smallD,fun z h => intersection z h.1 h.2,?_⟩
  intro n pick
  apply admissibleCompanion_nondividing_of_generated.{u,u,u,u+1} (g := g) reg hc ker op
  intro ord f' U' t' diagram eq
  have functions : f' = f := by
    funext n k x
    exact congrArg (fun s : (diagramLanguage g π).Structure V =>
      s.funMap (n := 1) ⟨n,k⟩ (fun _ => x)) eq.symm
  subst f'
  intro x ga gb
  refine GeneratedBy.parameter (f := f) (a := (Subtype.val : D → V)) ⟨x,⟨?_,?_⟩⟩
  · exact generatedBy_least ga (fun i => .parameter (pick i)) (fun n k _ h => .apply h n k)
  · apply generatedBy_least gb _ (fun n k _ h => .apply h n k)
    rintro ⟨y,hy | hy⟩
    · obtain ⟨j,rfl⟩ := hy
      exact .parameter j
    · exact hy.2

end CompactLascar
