module

public import Mathlib.ModelTheory.Encoding
public import Mathlib.Logic.Small.List

@[expose] public section


/-! First-order syntax is small whenever the symbols and the
variable type are small. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe s
variable {L : Language} {α : Type*}

theorem small_terms [Small.{s} α] [Small.{s} (Σ n, L.Functions n)] : Small.{s} (L.Term α) :=
  small_of_injective Term.listEncode_injective

theorem small_formulas [Small.{s} α] [Small.{s} (Σ n, L.Functions n)]
    [Small.{s} (Σ n, L.Relations n)] : Small.{s} (L.Formula α) := by
  let inst (n : ℕ) : Small.{s} (L.Term (α ⊕ Fin n)) := small_terms
  let := inst
  let e (φ : L.Formula α) :=
    (BoundedFormula.encoding (L := L) (α := α)).encode ⟨0,φ⟩
  apply small_of_injective (f := e)
  intro p q h
  have eq := (BoundedFormula.encoding (L := L) (α := α)).encode_injective h
  exact eq_of_heq (Sigma.mk.inj eq).2

theorem small_functionsWithConstants [Small.{s} α] [Small.{s} (Σ n, L.Functions n)] :
    Small.{s} (Σ n, (L[[α]]).Functions n) := by
  let f : (Σ n, (L[[α]]).Functions n) → (Σ n, L.Functions n) ⊕ α
    | ⟨n,.inl r⟩ => .inl ⟨n,r⟩
    | ⟨0,.inr a⟩ => .inr a
    | ⟨_+1,.inr r⟩ => isEmptyElim r
  apply small_of_injective (f := f)
  rintro ⟨n,r | r⟩ ⟨m,t | t⟩ h
  · have eq : (⟨n,r⟩ : Σ n, L.Functions n) = ⟨m,t⟩ := Sum.inl_injective h
    cases eq
    rfl
  · cases m with
    | zero => cases h
    | succ m => exact isEmptyElim t
  · cases n with
    | zero => cases h
    | succ n => exact isEmptyElim r
  · cases n with
    | succ n => exact isEmptyElim r
    | zero =>
      cases m with
      | succ m => exact isEmptyElim t
      | zero =>
        have e : r = t := Sum.inr_injective h
        cases e
        rfl

theorem small_relationsWithConstants [Small.{s} (Σ n, L.Relations n)] :
    Small.{s} (Σ n, (L[[α]]).Relations n) := by
  let f : (Σ n, (L[[α]]).Relations n) → (Σ n, L.Relations n)
    | ⟨n,.inl r⟩ => ⟨n,r⟩
    | ⟨_,.inr r⟩ => isEmptyElim r
  apply small_of_injective (f := f)
  rintro ⟨n,r | r⟩ ⟨m,t | t⟩ h
  · change (⟨n,r⟩ : Σ n, L.Relations n) = ⟨m,t⟩ at h
    cases h
    rfl
  · exact isEmptyElim t
  · exact isEmptyElim r
  · exact isEmptyElim r

end CompactLascar
