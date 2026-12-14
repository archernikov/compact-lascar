module

public import CompactLascarProof.ExistentialAxioms
public import CompactLascarProof.FormulaSubtype

@[expose] public section


/-! Finitely many requests whose sufficient conditions hold can be
realized together in one extension. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe u v w
variable {L : Language.{u,v}} {T : L.Theory}

structure WitnessRequest (V : Type (max u v w)) [L.Structure V] (T : L.Theory) where
  k : ℕ
  n : ℕ
  parameters : Fin k → V
  formula : L.BoundedFormula (Fin k) n
  qf : QuantifierFree formula
  condition : L.Formula (Fin k)
  sufficient : sufficientCondition.{u,v,w} T condition formula
  holds : condition.Realize parameters

variable {V W N : Type (max u v w)} [L.Structure V] [L.Structure W] [L.Structure N]

def WitnessRequest.fulfilled (r : WitnessRequest V T) (e : V ↪[L] W) : Prop :=
  ∃ b : Fin r.n → W, r.formula.Realize (e ∘ r.parameters) b

theorem WitnessRequest.fulfilled_comp (r : WitnessRequest V T) (e : V ↪[L] W)
    (f : W ↪[L] N) (h : r.fulfilled e) : r.fulfilled (f.comp e) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨f ∘ b,(embedding_realize_qf f r.qf (e ∘ r.parameters) b).mpr hb⟩

theorem WitnessRequest.extend [Nonempty W] [W ⊨ T] (r : WitnessRequest V T) (e : V ↪[L] W) :
    ∃ N : T.ModelType.{u,v,max u v w}, ∃ f : W ↪[L] N, r.fulfilled (f.comp e) := by
  have yes : r.condition.Realize (e ∘ r.parameters) := by
    have h := (embedding_realize_qf e r.sufficient.1 r.parameters (Fin.elim0)).mpr r.holds
    rw [show (⇑e ∘ Fin.elim0) = (default : Fin 0 → W) from Subsingleton.elim _ _] at h
    exact h
  obtain ⟨N,struct,inh,model,f,b,hb⟩ := r.sufficient.2 W (e ∘ r.parameters) yes
  let P : T.ModelType.{u,v,max u v w} := { Carrier := N, struc := struct, is_model := model, nonempty' := inh }
  exact ⟨P,f,b,hb⟩

theorem finite_requests (V : T.ModelType.{u,v,max u v w})
    (R : Finset (WitnessRequest V T)) :
    ∃ W : T.ModelType.{u,v,max u v w}, ∃ e : V ↪[L] W, ∀ r ∈ R, r.fulfilled e := by
  induction R using Finset.induction_on with
  | empty => exact ⟨V,Language.Embedding.refl L _,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert r R _ ih =>
    obtain ⟨W,e,he⟩ := ih
    obtain ⟨N,f,hf⟩ := r.extend e
    refine ⟨N,f.comp e,fun s hs => ?_⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hf
    · exact s.fulfilled_comp e f (he s hs)

end CompactLascar
