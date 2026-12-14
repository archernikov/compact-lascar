module

public import CompactLascarProof.FormulaDomain

@[expose] public section


/-! A finite list of atomic observations can be recorded by one
quantifier-free condition on the parameter tuple. -/
noncomputable section
open scoped Classical
open FirstOrder
namespace CompactLascar

variable {L : Language} {V W α : Type*}
variable [L.Structure V] [L.Structure W]

def signedObservation (a : α → V) (φ : L.Formula α) : L.Formula α :=
  if φ.Realize a then φ else φ.not

theorem signedObservation_realize (a : α → V) (b : α → W) (φ : L.Formula α) :
    (signedObservation a φ).Realize b ↔ (φ.Realize b ↔ φ.Realize a) := by
  by_cases h : φ.Realize a
  · simp [signedObservation,h]
  · simp [signedObservation,h]

theorem QuantifierFree.negate {n : ℕ} {φ : L.BoundedFormula α n}
    (h : QuantifierFree φ) : QuantifierFree φ.not :=
  ⟨h, trivial⟩

theorem QuantifierFree.conj {n : ℕ} {φ ψ : L.BoundedFormula α n}
    (h : QuantifierFree φ) (h' : QuantifierFree ψ) : QuantifierFree (φ ⊓ ψ) :=
  ⟨⟨h, ⟨h',trivial⟩⟩,trivial⟩

theorem signedObservation_qf (a : α → V) (φ : L.Formula α) (h : QuantifierFree φ) :
    QuantifierFree (signedObservation a φ) := by
  unfold signedObservation
  split
  · exact h
  · exact h.negate

def parameterCondition (a : α → V) (obs : List (L.Formula α)) : L.Formula α :=
  (obs.map (signedObservation a)).foldr (· ⊓ ·) ⊤

theorem parameterCondition_qf (a : α → V) (obs : List (L.Formula α))
    (h : ∀ φ ∈ obs, QuantifierFree φ) : QuantifierFree (parameterCondition a obs) := by
  induction obs with
  | nil => exact ⟨trivial,trivial⟩
  | cons φ rest ih =>
    exact (signedObservation_qf a φ (h φ List.mem_cons_self)).conj
      (ih (fun ψ hp => h ψ (List.mem_cons_of_mem _ hp)))

theorem parameterCondition_realize (a : α → V) (b : α → W) (obs : List (L.Formula α)) :
    (parameterCondition a obs).Realize b ↔
      ∀ φ ∈ obs, (φ.Realize b ↔ φ.Realize a) := by
  unfold parameterCondition Language.Formula.Realize
  rw [Language.BoundedFormula.realize_foldr_inf]
  constructor
  · intro h φ hm
    exact (signedObservation_realize a b φ).mp
      (h _ (List.mem_map.mpr ⟨φ,hm,rfl⟩))
  · intro h χ hm
    obtain ⟨φ,hφ,rfl⟩ := List.mem_map.mp hm
    exact (signedObservation_realize a b φ).mpr (h φ hφ)

theorem parameterCondition_self (a : α → V) (obs : List (L.Formula α)) :
    (parameterCondition a obs).Realize a :=
  (parameterCondition_realize a a obs).mpr (fun _ _ => Iff.rfl)

end CompactLascar
