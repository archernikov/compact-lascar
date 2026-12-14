module

public import CompactLascarProof.ElementaryGraphs

@[expose] public section


/-! Inserting a pair into a partial elementary graph is valid
when the one-point types over the existing graph agree. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language Set
namespace CompactLascar

universe w
variable {L : Language} {V : Type w} [L.Structure V]

namespace ElementaryGraph
def target (D : ElementaryGraph L V) : Set V := {y | ∃ x, (x,y) ∈ D.graph}

def sourceAt (D : ElementaryGraph L V) (y : D.target) : V := y.property.choose

theorem sourceAt_spec (D : ElementaryGraph L V) (y : D.target) :
    (D.sourceAt y,y.val) ∈ D.graph := y.property.choose_spec

theorem sourceAt_eq (D : ElementaryGraph L V) {x y : V} (h : (x,y) ∈ D.graph) :
    D.sourceAt ⟨y,⟨x,h⟩⟩ = x := D.leftUnique (D.sourceAt_spec ⟨y,⟨x,h⟩⟩) h

def insertPair (D : ElementaryGraph L V) (x y : V)
    (fresh : ∀ z, (x,z) ∉ D.graph)
    (types : ∀ φ : L.Formula (D.target ⊕ Unit),
      φ.Realize (Sum.elim D.sourceAt (fun _ => x)) ↔
        φ.Realize (Sum.elim Subtype.val (fun _ => y))) : ElementaryGraph L V where
  graph := insert (x,y) D.graph
  functional := by
    intro a b c hb hc
    rcases hb with hb | hb <;> rcases hc with hc | hc
    · exact congrArg Prod.snd (hb.trans hc.symm)
    · have ha : a = x := congrArg Prod.fst hb
      exact (fresh c (ha ▸ hc)).elim
    · have ha : a = x := congrArg Prod.fst hc
      exact (fresh b (ha ▸ hb)).elim
    · exact D.functional hb hc
  leftUnique := by
    have absent : ∀ z, (z,y) ∉ D.graph := by
      intro z hz
      let v : D.target := ⟨y,⟨z,hz⟩⟩
      have h := types ((Term.var (.inr ())).equal (Term.var (.inl v)))
      rw [Formula.realize_equal,Formula.realize_equal,Term.realize_var,Term.realize_var,
        Term.realize_var,Term.realize_var] at h
      have eq : x = D.sourceAt v := h.mpr rfl
      exact fresh y (eq.symm ▸ D.sourceAt_spec v)
    intro a b c ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact congrArg Prod.fst (ha.trans hb.symm)
    · have hc : c = y := congrArg Prod.snd ha
      exact (absent b (hc ▸ hb)).elim
    · have hc : c = y := congrArg Prod.snd hb
      exact (absent a (hc ▸ ha)).elim
    · exact D.leftUnique ha hb
  preserves := by
    intro α a b ab φ
    let choose (i : α) : D.target ⊕ Unit :=
      if h : (a i,b i) ∈ D.graph then .inl ⟨b i,⟨a i,h⟩⟩ else .inr ()
    have l : Sum.elim D.sourceAt (fun _ : Unit => x) ∘ choose = a := by
      funext i
      by_cases h : (a i,b i) ∈ D.graph
      · change Sum.elim D.sourceAt (fun _ : Unit => x)
          (if h : (a i,b i) ∈ D.graph then .inl ⟨b i,⟨a i,h⟩⟩ else .inr ()) = _
        rw [dite_eq_left h]
        exact D.sourceAt_eq h
      · have eq := (ab i).resolve_right h
        change Sum.elim D.sourceAt (fun _ : Unit => x)
          (if h : (a i,b i) ∈ D.graph then .inl ⟨b i,⟨a i,h⟩⟩ else .inr ()) = _
        rw [dite_eq_right h]
        exact (congrArg Prod.fst eq).symm
    have r : Sum.elim (Subtype.val : D.target → V) (fun _ : Unit => y) ∘ choose = b := by
      funext i
      by_cases h : (a i,b i) ∈ D.graph
      · change Sum.elim (Subtype.val : D.target → V) (fun _ : Unit => y)
          (if h : (a i,b i) ∈ D.graph then .inl ⟨b i,⟨a i,h⟩⟩ else .inr ()) = _
        rw [dite_eq_left h]
        rfl
      · have eq := (ab i).resolve_right h
        change Sum.elim (Subtype.val : D.target → V) (fun _ : Unit => y)
          (if h : (a i,b i) ∈ D.graph then .inl ⟨b i,⟨a i,h⟩⟩ else .inr ()) = _
        rw [dite_eq_right h]
        exact (congrArg Prod.snd eq).symm
    have h := types (Formula.relabel choose φ)
    rw [Formula.realize_relabel,Formula.realize_relabel,l,r] at h
    exact h

end ElementaryGraph
end CompactLascar
