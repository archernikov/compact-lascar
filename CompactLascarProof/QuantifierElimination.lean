module

public import CompactLascarProof.Statement
public import CompactLascarProof.ECElimination
public import CompactLascarProof.UniversalDirectLimit

@[expose] public section


/-! Eliminating an existential block over a finite tuple gives full
quantifier elimination and elementary embeddings. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe u v w a
variable {L : Language.{u,v}} {T : L.Theory}

def FiniteBlockElimination (T : L.Theory) : Prop :=
  ∀ (α : Type a) [Finite α] (n : ℕ) (φ : L.BoundedFormula α n),
    QuantifierFree φ → ∃ θ : L.Formula α, QuantifierFree θ ∧
      ∀ (V : Type w) [L.Structure V] [Nonempty V] [V ⊨ T] (x : α → V),
        θ.Realize x ↔ ∃ b, φ.Realize x b

def markLast {α : Type*} (n : ℕ) :
    (α ⊕ Fin (n+1)) → (α ⊕ Fin n) ⊕ Fin 1 :=
  Sum.elim (fun a => .inl (.inl a)) (Fin.lastCases (.inr 0) fun i => .inl (.inr i))

theorem markLast_eval {α V : Type*} {n : ℕ} (a : α → V) (b : Fin n → V) (x : V) :
    Sum.elim (Sum.elim a b) (fun _ : Fin 1 => x) ∘ markLast n =
      Sum.elim a (Fin.snoc b x) := by
  funext i
  rcases i with i | i
  · rfl
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [markLast]
    · simp [markLast]

theorem QuantifierFree.toFormula {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (h : QuantifierFree φ) :
    QuantifierFree φ.toFormula := by
  induction φ with
  | falsum => exact trivial
  | equal => exact trivial
  | rel => exact trivial
  | imp _ _ ihp ihq => exact ⟨ihp h.1,ihq h.2⟩
  | all => exact False.elim h

theorem qe_of_finite_block (elim : FiniteBlockElimination.{u,v,w,a} T) :
    QuantifierElimination.{u,v,w,a} T := by
  intro α finite n φ
  induction φ with
  | falsum => exact ⟨⊥,trivial,fun _ _ _ _ _ _ => Iff.rfl⟩
  | equal s t => exact ⟨s.bdEqual t,trivial,fun _ _ _ _ _ _ => Iff.rfl⟩
  | rel r ts => exact ⟨r.boundedFormula ts,trivial,fun _ _ _ _ _ _ => Iff.rfl⟩
  | imp p q ihp ihq =>
    obtain ⟨p',hp,ep⟩ := ihp
    obtain ⟨q',hq,eq⟩ := ihq
    exact ⟨p'.imp q',⟨hp,hq⟩,fun V _ _ _ x b => imp_congr (ep V x b) (eq V x b)⟩
  | @all n ψ ih =>
    obtain ⟨ψ',hq,eq⟩ := ih
    let source := ψ'.toFormula.not
    let φ' : L.BoundedFormula (α ⊕ Fin n) 1 := BoundedFormula.relabel (markLast n) source
    have srcQF : source.IsQF := hq.toFormula.negate.isQF
    obtain ⟨θ,hθ,eθ⟩ := elim (α ⊕ Fin n) 1 φ' (quantifierFree_of_isQF (srcQF.relabel _))
    let result : L.BoundedFormula α n := BoundedFormula.relabel id θ.not
    refine ⟨result,quantifierFree_of_isQF (hθ.negate.isQF.relabel _),?_⟩
    intro V inst hn model a b
    have key (x : V) :
        φ'.Realize (Sum.elim a b) (fun _ => x) ↔ ¬ ψ.Realize a (Fin.snoc b x) := by
      unfold φ'
      rw [BoundedFormula.realize_relabel]
      rw [show (fun _ : Fin 1 => x) ∘ Fin.castAdd 0 = (fun _ : Fin 1 => x) from rfl]
      rw [show (fun _ : Fin 1 => x) ∘ Fin.natAdd 1 = (default : Fin 0 → V) from Subsingleton.elim _ _]
      change ¬ ψ'.toFormula.Realize ((Sum.elim (Sum.elim a b) (fun _ : Fin 1 => x)) ∘ markLast n) ↔ _
      rw [markLast_eval,BoundedFormula.realize_toFormula]
      exact not_congr (eq V a (Fin.snoc b x))
    have existsEq :
        (∃ c : Fin 1 → V, φ'.Realize (Sum.elim a b) c) ↔
          ∃ x : V, ¬ ψ.Realize a (Fin.snoc b x) := by
      constructor
      · rintro ⟨c,hc⟩
        have ce : c = fun _ => c 0 := funext fun i => congrArg c (Fin.eq_zero i)
        exact ⟨c 0,(key _).mp (ce ▸ hc)⟩
      · rintro ⟨x,hx⟩
        exact ⟨fun _ => x,(key x).mpr hx⟩
    have allEq := not_congr ((eθ V (Sum.elim a b)).trans existsEq)
    rw [not_exists] at allEq
    change result.Realize a b ↔ ∀ x, ψ.Realize a (Fin.snoc b x)
    unfold result
    rw [BoundedFormula.realize_relabel]
    rw [show b ∘ Fin.natAdd n = (default : Fin 0 → V) from Subsingleton.elim _ _]
    simpa [Formula.realize_not, Formula.Realize] using allEq

def elementary_of_quantifierElimination
    (qe : QuantifierElimination.{u,v,w,0} T)
    {V W : Type w} [L.Structure V] [L.Structure W] [Nonempty V] [Nonempty W]
    [V ⊨ T] [W ⊨ T] (e : V ↪[L] W) : V ↪ₑ[L] W where
  toFun := e
  map_formula' := by
    intro n φ x
    obtain ⟨θ,hθ,eq⟩ := qe (Fin n) 0 φ
    have back := embedding_realize_qf e hθ x (default : Fin 0 → V)
    rw [show (⇑e ∘ (default : Fin 0 → V)) = (default : Fin 0 → W) from Subsingleton.elim _ _] at back
    exact (eq W (e ∘ x) default).symm.trans (back.trans (eq V x default))

end CompactLascar
