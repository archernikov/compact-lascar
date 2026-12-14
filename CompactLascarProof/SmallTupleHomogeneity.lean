module

public import CompactLascarProof.RequestHomogeneity
public import CompactLascarProof.AssignedConstants

@[expose] public section


/-! Maps between small tuples of the same complete type extend to
automorphisms of the saturated request model. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language Set
namespace CompactLascar

universe u v w
variable {L : Language.{u,v}} {V : Type (max u v w + 1)} [L.Structure V] [Nonempty V]

def elementaryGraphOfTuples {P : Type (max u v w + 1)} (a b : P → V)
    (same : ∀ φ : L.Formula P, φ.Realize a ↔ φ.Realize b) :
    ElementaryGraph L V where
  graph := Set.range (fun i => (a i,b i))
  functional := by
    rintro x y z ⟨i,hi⟩ ⟨j,hj⟩
    have e := (congrArg Prod.fst hi).trans (congrArg Prod.fst hj).symm
    have h := (same ((Term.var i).equal (Term.var j))).mp
      (Formula.realize_equal.mpr e)
    have eq : b i = b j := Formula.realize_equal.mp h
    exact (congrArg Prod.snd hi).symm.trans (eq.trans (congrArg Prod.snd hj))
  leftUnique := by
    rintro x y z ⟨i,hi⟩ ⟨j,hj⟩
    have e := (congrArg Prod.snd hi).trans (congrArg Prod.snd hj).symm
    have h := (same ((Term.var i).equal (Term.var j))).mpr
      (Formula.realize_equal.mpr e)
    have eq : a i = a j := Formula.realize_equal.mp h
    exact (congrArg Prod.fst hi).symm.trans (eq.trans (congrArg Prod.fst hj))
  preserves := by
    intro α x y hxy φ
    choose k hk using hxy
    have ex : a ∘ k = x := funext fun i => congrArg Prod.fst (hk i)
    have ey : b ∘ k = y := funext fun i => congrArg Prod.snd (hk i)
    have h := same (φ.relabel k)
    rwa [Formula.realize_relabel,Formula.realize_relabel,ex,ey] at h

theorem smallGraphAutomorphism_of_requestCardinal
    (sat : TupleSaturated L V requestCardinal.{max u v w})
    (card : Cardinal.mk V = requestCardinal.{max u v w})
    (D : ElementaryGraph L V) (small : Small.{max u v w} D.graph) :
    ∃ σ : languageAutomorphisms L V, ∀ {x y : V}, (x,y) ∈ D.graph → σ • x = y := by
  have eq : Cardinal.mk Ordinal.{max u v w} = Cardinal.mk V := Cardinal.mk_ordinal.trans card.symm
  let ord := (Cardinal.eq.mp eq).some
  obtain ⟨E,sub,dom,ran⟩ := D.exists_total_graph ord
    (fun Q h x => Q.small_advance sat h x) small ord.surjective
  let σ := E.toAutomorphism dom ran
  exact ⟨⟨σ.toEquiv,σ,rfl⟩,fun {_ _} h => E.toAutomorphism_apply dom ran (sub h)⟩

theorem smallTupleHomogeneous_of_requestCardinal
    (sat : TupleSaturated L V requestCardinal.{max u v w})
    (card : Cardinal.mk V = requestCardinal.{max u v w})
    {P : Type (max u v w + 1)} (small : Small.{max u v w} P) (a b : P → V)
    (same : ∀ φ : L.Formula P, φ.Realize a ↔ φ.Realize b) :
    ∃ σ : languageAutomorphisms L V, ∀ i, σ • a i = b i := by
  let D := elementaryGraphOfTuples a b same
  let := small
  have hd : Small.{max u v w} D.graph := small_range _
  obtain ⟨σ,hσ⟩ := smallGraphAutomorphism_of_requestCardinal.{u,v,w} sat card D hd
  exact ⟨σ,fun i => hσ ⟨i,rfl⟩⟩

theorem smallNamedTupleHomogeneous_of_requestCardinal
    (sat : TupleSaturated L V requestCardinal.{max u v w})
    (card : Cardinal.mk V = requestCardinal.{max u v w})
    (A : Set V) (smallA : Small.{max u v w} A)
    {P : Type (max u v w + 1)} (small : Small.{max u v w} P) (a b : P → V)
    (same : ∀ φ : L[[A]].Formula P, φ.Realize a ↔ φ.Realize b) :
    ∃ σ : languageAutomorphisms L V, (∀ x ∈ A, σ • x = x) ∧ ∀ i, σ • a i = b i := by
  let := small
  let := smallA
  let a' := Sum.elim (Subtype.val : A → V) a
  let b' := Sum.elim (Subtype.val : A → V) b
  have types (ψ : L.Formula (A ⊕ P)) : ψ.Realize a' ↔ ψ.Realize b' := by
    let φ : L[[A]].Formula P := BoundedFormula.constantsVarsEquiv.symm ψ
    have left := assignedConstants_eval (Subtype.val : A → V) φ a
    have right := assignedConstants_eval (Subtype.val : A → V) φ b
    rw [Equiv.apply_symm_apply _ _] at left right
    exact left.symm.trans ((same φ).trans right)
  obtain ⟨σ,hσ⟩ := smallTupleHomogeneous_of_requestCardinal.{u,v,w} sat card
    (inferInstance : Small.{max u v w} (A ⊕ P)) a' b' types
  exact ⟨σ,fun x hx => hσ (.inl ⟨x,hx⟩),fun i => hσ (.inr i)⟩

end CompactLascar
