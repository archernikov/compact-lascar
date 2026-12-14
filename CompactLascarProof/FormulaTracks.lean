module

public import CompactLascarProof.FormulaDomain

@[expose] public section


/-! Quantifier-free truth under a map that preserves precisely the
function applications and atomic relations used by the formula. -/
noncomputable section
open FirstOrder
namespace CompactLascar

variable {L : Language} {V W α : Type*} [L.Structure V] [L.Structure W]
variable (e : V → W) (a : α → V)

def TermTracks : L.Term α → Prop
  | .var _ => True
  | .func f ts =>
    (∀ i, TermTracks (ts i)) ∧
    e (Language.Structure.funMap f fun i => (ts i).realize a) =
      Language.Structure.funMap f fun i => e ((ts i).realize a)

theorem TermTracks.realize {s : L.Term α} (h : TermTracks e a s) :
    s.realize (e ∘ a) = e (s.realize a) := by
  induction s with
  | var => rfl
  | func f ts ih =>
    have h' (i : _) := ih i (h.1 i)
    rw [Language.Term.realize_func,Language.Term.realize_func,funext h']
    exact h.2.symm

def FormulaTracks {α : Type*} (a : α → V) :
    ∀ {n}, L.BoundedFormula α n → (Fin n → V) → Prop
  | _, .falsum, _ => True
  | _, .equal s t, b => TermTracks e (Sum.elim a b) s ∧ TermTracks e (Sum.elim a b) t
  | _, .rel r ts, b =>
    (∀ i, TermTracks e (Sum.elim a b) (ts i)) ∧
      (Language.Structure.RelMap r (fun i => e ((ts i).realize (Sum.elim a b))) ↔
       Language.Structure.RelMap r (fun i => (ts i).realize (Sum.elim a b)))
  | _, .imp p q, b => FormulaTracks a p b ∧ FormulaTracks a q b
  | _, .all _, _ => False

theorem FormulaTracks.realize (inj : Function.Injective e)
    {n : ℕ} {φ : L.BoundedFormula α n} (a : α → V) (b : Fin n → V)
    (h : FormulaTracks e a φ b) :
    φ.Realize (e ∘ a) (e ∘ b) ↔ φ.Realize a b := by
  induction φ with
  | falsum => rfl
  | equal s t =>
    have hs := TermTracks.realize e (Sum.elim a b) h.1
    have ht := TermTracks.realize e (Sum.elim a b) h.2
    simp only [Language.BoundedFormula.Realize, ← Sum.comp_elim, hs, ht, inj.eq_iff]
  | rel r ts =>
    have he (i : _) := TermTracks.realize e (Sum.elim a b) (h.1 i)
    simp only [Language.BoundedFormula.Realize, ← Sum.comp_elim, he]
    exact h.2
  | imp p q ihp ihq => exact imp_congr (ihp b h.1) (ihq b h.2)
  | all => exact False.elim h

end CompactLascar
