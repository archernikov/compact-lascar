module

public import CompactLascarProof.TraceReplacement
public import CompactLascarProof.AmalgamData

@[expose] public section


/-! The underlying set obtained by adjoining the new vertices of a
finite diagram to a target model. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V W : Type*} (X : V → Prop)

abbrev Adjoined := W ⊕ {x : V // X x}

def targetInclusion : W ↪ Adjoined (W := W) X := ⟨Sum.inl,Sum.inl_injective⟩

def witnessMap (e : {x // old X x} → W) (x : V) : Adjoined (W := W) X :=
  if h : X x then Sum.inr ⟨x,h⟩ else Sum.inl (e ⟨x,h⟩)

theorem witnessMap_old (e : {x // old X x} → W) (x : V) (hx : old X x) :
    witnessMap X e x = Sum.inl (e ⟨x,hx⟩) := by
  unfold witnessMap
  rw [dite_eq_right hx]

theorem witnessMap_new (e : {x // old X x} → W) (x : V) (hx : X x) :
    witnessMap X e x = Sum.inr ⟨x,hx⟩ := by
  unfold witnessMap
  rw [dite_eq_left hx]

theorem witnessMap_injective {e : {x // old X x} → W} (inj : Function.Injective e) :
    Function.Injective (witnessMap X e) := by
  intro x y eq
  by_cases hx : X x <;> by_cases hy : X y
  · rw [witnessMap_new X e x hx,witnessMap_new X e y hy] at eq
    exact congrArg Subtype.val (Sum.inr_injective eq)
  · rw [witnessMap_new X e x hx,witnessMap_old X e y hy] at eq
    cases eq
  · rw [witnessMap_old X e x hx,witnessMap_new X e y hy] at eq
    cases eq
  · rw [witnessMap_old X e x hx,witnessMap_old X e y hy] at eq
    exact congrArg Subtype.val (inj (Sum.inl_injective eq))

def witnessInclusion (e : {x // old X x} ↪ W) : V ↪ Adjoined (W := W) X :=
  ⟨witnessMap X e,witnessMap_injective X e.injective⟩

theorem witnessInclusion_mem_target (e : {x // old X x} ↪ W) (x : V) :
    witnessInclusion X e x ∈ Set.range (targetInclusion (W := W) X) ↔ old X x := by
  constructor
  · rintro ⟨y,hy⟩ hx
    change Sum.inl y = witnessMap X e x at hy
    rw [witnessMap_new X e x hx] at hy
    cases hy
  · intro hx
    exact ⟨e ⟨x,hx⟩,(witnessMap_old X e x hx).symm⟩

theorem adjoined_cover (e : {x // old X x} ↪ W) (x : Adjoined (W := W) X) :
    x ∈ Set.range (targetInclusion (W := W) X) ∨ x ∈ Set.range (witnessInclusion X e) := by
  cases x with
  | inl a => exact .inl ⟨a,rfl⟩
  | inr a => exact .inr ⟨a.val,witnessMap_new X e _ a.property⟩

theorem adjoin_names (e : {x // old X x} ↪ W) (d : Functions W) (j : Functions V)
    (agrees : ∀ n k x, ∀ hx : old X x,
      j n k x = (resetAlong e d n k ⟨x,hx⟩).val)
    (n : ℕ) (x y : V) (ne : x ≠ y) :
    (names (amalgamFunctions (targetInclusion X) (witnessInclusion X e) d j) n
      (witnessInclusion X e x) (witnessInclusion X e y) ↔ names j n x y) := by
  let l : W ↪ Adjoined (W := W) X := targetInclusion X
  let r := witnessInclusion X e
  have edge (k : Fin n) : amalgamFunctions l r d j n k (r x) = r y ↔ j n k x = y := by
    by_cases hx : X x
    · rw [amalgamFunctions_right_new l r d j n k x
        (fun h => ((witnessInclusion_mem_target X e x).mp h) hx)]
      exact r.injective.eq_iff
    · rw [show r x = l (e ⟨x,hx⟩) from witnessMap_old X e x hx,amalgamFunctions_left]
      rw [agrees n k x hx]
      by_cases hy : X y
      · rw [show r y = Sum.inr ⟨y,hy⟩ from witnessMap_new X e y hy]
        constructor
        · intro h
          cases h
        · intro h
          exact (resetAlong e d n k ⟨x,hx⟩).property (h.symm ▸ hy) |>.elim
      · rw [show r y = l (e ⟨y,hy⟩) from witnessMap_old X e y hy]
        rw [l.injective.eq_iff]
        constructor
        · intro hd
          have hh : ∃ a, d n k (e ⟨x,hx⟩) = e a := ⟨⟨y,hy⟩,hd⟩
          rw [resetAlong,dite_eq_left hh]
          exact congrArg Subtype.val (e.injective (hh.choose_spec.symm.trans hd))
        · intro he
          unfold resetAlong at he
          split at he
          · rename_i hh
            exact hh.choose_spec.trans (congrArg e (Subtype.ext he))
          · exact (ne he).elim
  exact ⟨fun ⟨k,hk⟩ => ⟨k,(edge k).mp hk⟩,fun ⟨k,hk⟩ => ⟨k,(edge k).mpr hk⟩⟩

end CompactLascar
