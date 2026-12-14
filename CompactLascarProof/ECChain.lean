module

public import CompactLascarProof.UniversalDirectLimit
public import CompactLascarProof.RequestExtension

@[expose] public section


/-! Iterate simultaneous witness extensions, then pass to the direct
limit to realize all existential closure axioms. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe u v w
variable {L : Language.{u,v}} {T : L.Theory}

def requestSuccessor (V : T.ModelType.{u,v,max u v w}) : T.ModelType.{u,v,max u v w} :=
  (realize_all_requests V).choose

def requestStep (V : T.ModelType.{u,v,max u v w}) : V ↪[L] requestSuccessor V :=
  (realize_all_requests V).choose_spec.choose

theorem requestStep_fulfills (V : T.ModelType.{u,v,max u v w}) (r : WitnessRequest V T) :
    r.fulfilled (requestStep V) :=
  (realize_all_requests V).choose_spec.choose_spec r

def requestStage (V : T.ModelType.{u,v,max u v w}) : ℕ → T.ModelType.{u,v,max u v w}
  | 0 => V
  | n + 1 => requestSuccessor (requestStage V n)

theorem model_embeds_ec_axioms [T.IsUniversal] (V : T.ModelType.{u,v,max u v w}) :
    ∃ W : (ECAxioms.{u,v,w} T).ModelType.{u,v,max u v w}, Nonempty (V ↪[L] W) := by
  let G (n : ℕ) := requestStage V n
  let step (n : ℕ) : G n ↪[L] G (n+1) := requestStep (requestStage V n)
  let f := Language.DirectedSystem.natLERec step
  let W := Language.DirectLimit (fun i => (G i).Carrier) f
  let e (i : ℕ) : G i ↪[L] W := DirectLimit.of L ℕ (fun i => (G i).Carrier) f i
  let : Nonempty W := ⟨e 0 (Classical.choice V.nonempty')⟩
  let base : W ⊨ T := universal_directLimit_model f T
  have full : W ⊨ ECAxioms.{u,v,w} T := by
    apply (ECAxioms.{u,v,w} T).model_iff.mpr
    intro σ hσ
    rcases hσ with h | h
    · exact T.realize_sentence_of_mem h
    · obtain ⟨k,n,θ,φ,hq,hs,rfl⟩ := h
      apply (universalClosure_realize _ W).mpr
      intro a
      rw [Formula.realize_imp,BoundedFormula.realize_exs]
      intro yes
      obtain ⟨i,b,eq⟩ := DirectLimit.exists_quotient_mk'_sigma_mk'_eq (G := fun i => (G i).Carrier) (f := f) a
      change a = e i ∘ b at eq
      rw [eq] at yes ⊢
      have back := embedding_realize_qf (e i) hs.1 b (default : Fin 0 → G i)
      rw [show ⇑(e i) ∘ (default : Fin 0 → G i) = (default : Fin 0 → W) from
        Subsingleton.elim _ _] at back
      have y0 := back.mp yes
      let r : WitnessRequest (G i) T := ⟨k,n,b,φ,hq,θ,hs,y0⟩
      obtain ⟨c,hc⟩ := requestStep_fulfills (G i) r
      have hc' := (embedding_realize_qf (e (i+1)) hq (step i ∘ b) c).mpr hc
      refine ⟨e (i+1) ∘ c,?_⟩
      have co : e (i+1) ∘ (step i ∘ b) = e i ∘ b := by
        funext k
        have h := DirectLimit.of_f (L := L) (f := f) (hij := Nat.le_succ i) (x := b k)
        have rec_eq : f i (i+1) (Nat.le_succ i) (b k) = step i (b k) := by
          change (Language.DirectedSystem.natLERec step i (i+1) (Nat.le_succ i)) (b k) = _
          unfold Language.DirectedSystem.natLERec
          rw [Nat.leRecOn_succ (Nat.le_refl i), Nat.leRecOn_self]
          rfl
        change e (i+1) (f i (i+1) (Nat.le_succ i) (b k)) = e i (b k) at h
        rwa [rec_eq] at h
      exact co ▸ hc'
  let P : (ECAxioms.{u,v,w} T).ModelType.{u,v,max u v w} := { Carrier := W, is_model := full }
  exact ⟨P,⟨e 0⟩⟩

end CompactLascar
