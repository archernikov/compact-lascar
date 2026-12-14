module

public import CompactLascarProof.AdmissibleEC
public import CompactLascarProof.FiniteBlockRelabel
public import CompactLascarProof.LargeModelCover
public import CompactLascarProof.ModelCompletionCore
public import CompactLascarProof.JointEmbedding
public import CompactLascarProof.ConstantDiagram

@[expose] public section


/-! Elimination in any chosen model universe. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe uG uI uH w
variable {G : Type uG} {I : Type uI} {H : I → Type uH} {M : Mesh}
variable [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
variable [∀ j, Group (H j)] [∀ j, MetricSpace (H j)]
variable [∀ j, IsIsometricSMul (H j) (H j)] [∀ j, IsIsometricSMul (H j)ᵐᵒᵖ (H j)]
variable {g : FamilyNets M H} {π : Maps G H}

abbrev admissibleCompanionIn (g : FamilyNets M H) (π : Maps G H) : (diagramLanguage g π).Theory :=
  ECAxioms.{0,max uG uI uH,w} (admissibleTheory.{uG,uI,uH,w} g π)

theorem admissibleCompanionIn_qe
    (reg : M.Rapid) (hc : ∀ j, Continuous (π j))
    (ker : IsTotallyDisconnected {u | ∀ j, π j u = 1}) (op : OpenProjections π) :
    QuantifierElimination.{0,max uG uI uH,max uG uI uH w,0} (admissibleCompanionIn.{uG,uI,uH,w} g π) := by
  apply qe_of_finite_block
  apply blockElim_of_fin
  intro k n φ hq
  apply ec_eliminate_block_large_cover (admissibleTheory.{uG,uI,uH,w} g π) φ hq
  intro V s hn model a yes
  obtain ⟨b,hb⟩ := yes
  have hbase : V ⊨ admissibleTheory.{uG,uI,uH,w} g π :=
    Theory.Model.mono model Set.subset_union_left
  have ext : canRealizeInExtension.{0,max uG uI uH,w}
      (admissibleTheory.{uG,uI,uH,w} g π) φ a :=
    ⟨V,s,hn,hbase,Language.Embedding.refl (diagramLanguage g π) V,b,hb⟩
  exact admissible_local_condition.{uG,uI,uH,w} reg hc ker op V hq a ext

theorem admissibleCompanionIn_complete
    (reg : M.Rapid) (hc : ∀ j, Continuous (π j))
    (ker : IsTotallyDisconnected {u | ∀ j, π j u = 1}) (op : OpenProjections π) :
    (admissibleCompanionIn.{uG,uI,uH,w} g π).IsComplete :=
  complete_ecAxioms_in.{0,max uG uI uH,w} (admissible_satisfiable.{uG,uI,uH,w} hc)
    (admissible_joint_embedding.{uG,uI,uH,w} hc)
    (admissibleCompanionIn_qe reg hc ker op)

end CompactLascar
