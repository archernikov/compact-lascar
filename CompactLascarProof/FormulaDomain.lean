module

public import CompactLascarProof.Statement
public import CompactLascarProof.TermDomain

@[expose] public section


/-! Quantifier-free formulas depend on their finite sets of term values. -/
noncomputable section
open scoped Classical
open FirstOrder
namespace CompactLascar

variable {M : Mesh} {G I V α : Type*} {H : I → Type*}
variable [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable (f : Functions V) (U : Many V H) (t : V → G) (a : α → V)

def formulaValues : ∀ {n}, (diagramLanguage g π).BoundedFormula α n → (Fin n → V) → Finset V
  | _, .falsum, _ => ∅
  | _, .equal s w, b => termValues f U t (Sum.elim a b) s ∪ termValues f U t (Sum.elim a b) w
  | _, .rel _ ws, b => Finset.univ.biUnion fun i => termValues f U t (Sum.elim a b) (ws i)
  | _, .imp ψ χ, b => formulaValues ψ b ∪ formulaValues χ b
  | _, .all _, _ => ∅

theorem formula_realize_reset {n : ℕ} {φ : (diagramLanguage g π).BoundedFormula α n}
    (hq : QuantifierFree φ) (b : Fin n → V) (D : V → Prop)
    (h : ∀ x ∈ formulaValues f U t a φ b, D x) :
    @FirstOrder.Language.BoundedFormula.Realize _ V
      (diagramStructure g π (resetFunctions D f) U t) _ n φ a b ↔
    @FirstOrder.Language.BoundedFormula.Realize _ V
      (diagramStructure g π f U t) _ n φ a b := by
  induction φ with
  | falsum => rfl
  | equal s w =>
      have hs := term_realize_reset f U t (Sum.elim a b) D s
        (fun x hx => h x (Finset.mem_union_left _ hx))
      have hw := term_realize_reset f U t (Sum.elim a b) D w
        (fun x hx => h x (Finset.mem_union_right _ hx))
      unfold FirstOrder.Language.BoundedFormula.Realize
      rw [hs,hw]
  | @rel _ l r ws =>
      have he (i : _) := term_realize_reset f U t (Sum.elim a b) D (ws i)
        (fun x hx => h x (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩))
      unfold FirstOrder.Language.BoundedFormula.Realize
      have eq := funext he
      rw [eq]
      rcases l with (_ | _ | _ | l) <;> rfl
  | imp ψ χ ihψ ihχ =>
    have eψ := ihψ hq.1 b (fun x hx => h x (Finset.mem_union_left _ hx))
    have eχ := ihχ hq.2 b (fun x hx => h x (Finset.mem_union_right _ hx))
    exact imp_congr eψ eχ
  | all => exact False.elim hq

end CompactLascar
