module

public import CompactLascarProof.DiagramLanguage
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section


/-! Count function and relation symbols from the coordinate index
and the clopen tests. -/
noncomputable section
open scoped Classical FirstOrder
namespace CompactLascar

universe u
variable {G I : Type u} {H : I → Type u} {M : Mesh}
variable [Group G] [TopologicalSpace G] [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}

theorem labelSymbol_card_bound {κ : Cardinal.{u}} (infinite : Cardinal.aleph0 ≤ κ)
    (coordinates : Cardinal.mk I ≤ κ) : Cardinal.mk (LabelSymbol g) ≤ κ := by
  choose code inject using fun i n => exists_injective_nat {h : H i // h ∈ (g i).alphabet n}
  let map : LabelSymbol g → I × (ℕ × ℕ) := fun s => (s.1,s.2.1,code s.1 s.2.1 s.2.2)
  have inj : Function.Injective map := by
    rintro ⟨i,n,a⟩ ⟨j,m,b⟩ e
    have hi := congrArg Prod.fst e
    change i = j at hi
    subst j
    have hn := congrArg (fun p : I × (ℕ × ℕ) => p.2.1) e
    change n = m at hn
    subst m
    have hcode := congrArg (fun p : I × (ℕ × ℕ) => p.2.2) e
    obtain rfl := inject i n hcode
    rfl
  apply (Cardinal.mk_le_of_injective inj).trans
  rw [Cardinal.mk_prod,Cardinal.lift_id',Cardinal.mk_prod,Cardinal.mk_nat,
    Cardinal.lift_mul,Cardinal.lift_aleph0,Cardinal.lift_aleph0]
  simpa only [Cardinal.mul_eq_max infinite infinite,max_self] using
    mul_le_mul' coordinates (mul_le_mul' infinite infinite)

theorem diagramFunction_countable : Countable (Σ n, DiagramFunction n) := by
  have inst (n : ℕ) : Countable (DiagramFunction n) := by
    rcases n with _ | _ | n
    · exact inferInstanceAs (Countable Empty)
    · exact inferInstanceAs (Countable (Σ k : ℕ, Fin k))
    · exact inferInstanceAs (Countable Empty)
  let := inst
  infer_instance

def diagramRelationSymbolEmbedding :
    (Σ n, DiagramRelation g π n) ↪ LabelSymbol g ⊕ Marker g π where
  toFun
    | ⟨0,s⟩ => s.elim
    | ⟨1,s⟩ => s.elim
    | ⟨2,s⟩ => s
    | ⟨_+3,s⟩ => s.elim
  inj' := by
    have arity {n : ℕ} (s : DiagramRelation g π n) : n = 2 := by
      rcases n with _ | _ | _ | n
      · exact s.elim
      · exact s.elim
      · rfl
      · exact s.elim
    rintro ⟨n,s⟩ ⟨m,t⟩ eq
    obtain rfl := arity s
    obtain rfl := arity t
    change s = t at eq
    exact congrArg (Sigma.mk 2) eq

theorem diagramLanguage_card_bound {κ : Cardinal.{u}} (infinite : Cardinal.aleph0 ≤ κ)
    (coordinates : Cardinal.mk I ≤ κ) (markers : Cardinal.mk (Marker g π) ≤ κ) :
    (diagramLanguage g π).card ≤ κ := by
  let := diagramFunction_countable
  unfold FirstOrder.Language.card
  rw [Cardinal.mk_sum]
  have fs : Cardinal.lift.{u,0} (Cardinal.mk (Σ n, DiagramFunction n)) ≤ κ :=
    ((Cardinal.lift_le.mpr Cardinal.mk_le_aleph0).trans_eq Cardinal.lift_aleph0).trans infinite
  have rs : Cardinal.mk (Σ n, DiagramRelation g π n) ≤ κ := by
    apply (Cardinal.mk_le_of_injective (diagramRelationSymbolEmbedding (g := g) (π := π)).injective).trans
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact (add_le_add (labelSymbol_card_bound infinite coordinates) markers).trans_eq
      ((Cardinal.add_eq_max infinite).trans (max_self κ))
  change Cardinal.lift.{u,0} (Cardinal.mk (Σ n, DiagramFunction n)) +
    Cardinal.lift.{0,u} (Cardinal.mk (Σ n, DiagramRelation g π n)) ≤ κ
  rw [Cardinal.lift_id']
  exact (add_le_add fs rs).trans_eq ((Cardinal.add_eq_max infinite).trans (max_self κ))

end CompactLascar
