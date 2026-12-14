module

public import CompactLascarProof.CompactLascar
public import Mathlib.ModelTheory.Topology.Types

@[expose] public section


/-! When clopen tests on codes are named by first-order predicates,
the code evaluated on a complete type varies continuously. -/
noncomputable section
open scoped Classical FirstOrder Topology
open FirstOrder Language Theory CompleteType Set TopologicalSpace
namespace CompactLascar

variable {L : Language} {T : L.Theory} {α Y : Type*}
variable [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]

/-- Compactness of the Stone space, proved by taking the sentences whose
clopens belong to the ultrafilter. Adapted from Jonas van der Schaaf and
Anish Rajeev's proof in Mathlib's `Mathlib.ModelTheory.Topology.Types`
(Apache-2.0). -/
theorem completeType_compactSpace : CompactSpace (T.CompleteType α) := by
  constructor
  rw [isCompact_iff_ultrafilter_le_nhds]
  intros F _
  refine ⟨⟨{φ | T.typesWith φ ∈ F}, ?_, ?_⟩, ?_⟩
  · intro φ x
    exact F.mem_of_superset Filter.univ_mem (fun p _ ↦ p.subset x)
  · rw [Theory.IsMaximal, Theory.isSatisfiable_iff_isFinitelySatisfiable]
    refine ⟨?_, ?_⟩
    · rw[Theory.IsFinitelySatisfiable]
      intro x hx
      have : ∀ φ ∈ x, T.typesWith φ ∈ F.toFilter := by intro φ hφ; exact hx hφ
      rw [← Filter.biInter_finset_mem x] at this
      obtain ⟨T, T_inter⟩ := F.neBot.nonempty_of_mem this
      have subset : (x : Set _) ⊆ T.toTheory := by rwa [Set.mem_iInter₂] at T_inter
      exact T.isMaximal.1.mono subset
    · intro φ
      simp only [mem_ofPred_eq, typesWith_not]
      exact Ultrafilter.mem_or_compl_mem F (T.typesWith φ)
  · refine ⟨mem_univ _, ?_⟩
    rw [nhds_generateFrom]
    apply le_iInf₂
    rintro _ ⟨hφ, φ, rfl⟩
    rw [Filter.le_principal_iff]
    exact hφ


theorem typeCode_continuous (S : Set (T.CompleteType α)) (codeOf : S → Y)
    (tests : ∀ C : Set Y, IsClopen C → ∃ σ : L[[α]].Sentence,
      ∀ p : S, codeOf p ∈ C ↔ σ ∈ p.val) :
    Continuous codeOf := by
  apply isTopologicalBasis_isClopen.continuous_iff.mpr
  intro C hC
  obtain ⟨σ,hs⟩ := tests C hC
  have eq : codeOf ⁻¹' C = Subtype.val ⁻¹' (T.typesWith σ) := by
    ext p
    exact hs p
  rw [eq]
  exact (CompleteType.isOpen_typesWith σ).preimage continuous_subtype_val

theorem typeSpace_closed_requirements (requirements : Set L[[α]].Sentence) :
    IsClosed {p : T.CompleteType α | ∀ σ ∈ requirements, σ ∈ p} := by
  have eq : {p : T.CompleteType α | ∀ σ ∈ requirements, σ ∈ p} = ⋂ σ ∈ requirements, T.typesWith σ := by
    ext p
    change (∀ σ ∈ requirements, σ ∈ p) ↔ _
    simp only [Set.mem_iInter]
    rfl
  rw [eq]
  exact isClosed_iInter fun σ => isClosed_iInter fun _ => CompleteType.isClosed_typesWith σ

end CompactLascar
