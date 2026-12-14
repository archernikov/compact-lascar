module

public import CompactLascarProof.Statement
public import CompactLascarProof.DiagramAutomorphisms
public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.SetTheory.Cardinal.Basic

@[expose] public section


/-! Generate the Lascar subgroup using pointwise stabilizers of
small elementary substructures, and compare it with the phase kernel. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe w

section Diagrams
variable {G I : Type*} {V : Type w} {H : I → Type*} {M : Mesh}
variable [Group G] [TopologicalSpace G] [T2Space G] [LinearOrder V] [Nonempty V]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable [CompactSpace (Y g π)] [TotallyDisconnectedSpace (Y g π)]
variable {f : Functions V} {U : Many V H} {t : V → G}

theorem diagramTranslation_lascarStabilizers_le
    (m : Diagram g π whole f U t) (a : V) (κ : Cardinal.{w}) :
    @lascarStabilizers (diagramLanguage g π) V (diagramStructure g π f U t) κ ≤
      (diagramTranslation m a).ker := by
  let := diagramStructure g π f U t
  apply (Subgroup.closure_le _).mpr
  rintro σ ⟨S,fix⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty S.val)
  have hfix := fix x.val x.property
  have phase := translation_smul t a (diagramAutomorphism_preservesRatio m) σ x.val
  rw [hfix] at phase
  exact MonoidHom.mem_ker.mpr (by
    change translation t a (diagramAutomorphism_preservesRatio m) σ = 1
    exact mul_right_cancel (phase.symm.trans (one_mul _).symm))

end Diagrams
end CompactLascar
