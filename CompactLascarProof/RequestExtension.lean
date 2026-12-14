module

public import CompactLascarProof.WitnessRequests
public import CompactLascarProof.AtomicUltraproduct

@[expose] public section


/-! An ultraproduct realizes all requests over a fixed model
simultaneously. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language Filter
namespace CompactLascar

universe u v w
variable {L : Language.{u,v}} {T : L.Theory}

theorem atomic_quantifierFree {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (h : φ.IsAtomic) : QuantifierFree φ := by
  cases h <;> exact trivial

theorem realize_all_requests (V : T.ModelType.{u,v,max u v w}) :
    ∃ W : T.ModelType.{u,v,max u v w}, ∃ e : V ↪[L] W,
      ∀ r : WitnessRequest V T, r.fulfilled e := by
  let ι := Finset (WitnessRequest V T)
  let F := Ultrafilter.of (atTop : Filter ι)
  choose W e he using (fun s : ι => finite_requests V s)
  let P := (F : Filter ι).Product (fun i => (W i).Carrier)
  let a (i : ι) : V → W i := e i
  let emb : V ↪[L] P := atomEmbedding F a (fun φ hs =>
    Eventually.of_forall fun i => by
      have hh := embedding_realize_qf (e i) (atomic_quantifierFree hs) id default
      rw [show (⇑(e i) ∘ (default : Fin 0 → V)) = default from Subsingleton.elim _ _] at hh
      exact hh)
  have model : P ⊨ T := ⟨fun φ hφ =>
    (Language.Ultraproduct.sentence_realize (u := F) φ).mpr
      (Eventually.of_forall fun i => T.realize_sentence_of_mem (M := W i) hφ)⟩
  let P' : T.ModelType.{u,v,max u v w} := { Carrier := P, is_model := model }
  refine ⟨P',emb,?_⟩
  intro r
  have ev : ∀ᶠ i in (F : Filter ι), ({r} : ι) ≤ i :=
    (Ultrafilter.of_le (atTop : Filter ι)) (eventually_ge_atTop _)
  have sat : ∀ᶠ i in (F : Filter ι), r.formula.exs.Realize (e i ∘ r.parameters) :=
    ev.mono (fun i hi => BoundedFormula.realize_exs.mpr (he i r (hi (Finset.mem_singleton_self r))))
  have real := (Language.Ultraproduct.realize_formula_cast (u := F) r.formula.exs
    (fun j i => a i (r.parameters j))).mpr sat
  exact BoundedFormula.realize_exs.mp real

end CompactLascar
