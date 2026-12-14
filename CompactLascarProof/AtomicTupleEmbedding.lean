module

public import CompactLascarProof.UniversalDirectLimit

@[expose] public section


/-! A tuple with the atomic type of an enumeration determines an
embedding. This also applies after naming parameters in the language. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

variable {L : Language} {V W : Type*} [L.Structure V] [L.Structure W]

def atomicTupleEmbedding (a : V → W)
    (truth : ∀ φ : L.Formula V, QuantifierFree φ → (φ.Realize a ↔ φ.Realize id)) :
    V ↪[L] W where
  toEmbedding := ⟨a,fun x y h => by
    have e := truth ((Term.var x).equal (Term.var y)) trivial
    simpa only [Formula.realize_equal,Term.realize_var,id_eq] using e.mp h⟩
  map_fun' := by
    intro n f x
    let φ : L.Formula V := (Term.var (Structure.funMap f x)).equal
      (Term.func f (fun i => Term.var (x i)))
    have h : φ.Realize id := by
      simp [φ,Formula.realize_equal,Term.realize]
    have ha := (truth φ trivial).mpr h
    simpa [φ,Formula.realize_equal,Term.realize,Function.comp_def] using ha
  map_rel' := by
    intro n r x
    let φ : L.Formula V := r.formula (fun i => Term.var (x i))
    have h := truth φ trivial
    simpa [φ,Formula.realize_rel,Term.realize,Function.comp_def] using h

end CompactLascar
