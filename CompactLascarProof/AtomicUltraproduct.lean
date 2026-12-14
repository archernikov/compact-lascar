module

public import CompactLascarProof.UniversalForbid
public import Mathlib.ModelTheory.Ultraproducts

@[expose] public section


/-! A family realizing each finite atomic trace gives an embedding into
an ultraproduct of the realizing structures. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language Filter
namespace CompactLascar

variable {L : Language} {V ι : Type*} {W : ι → Type*} [L.Structure V]
variable [∀ i, L.Structure (W i)] [∀ i, Nonempty (W i)]
variable (F : Ultrafilter ι) (a : ∀ i, V → W i)

def atomMap (x : V) : (F : Filter ι).Product W := (fun i => a i x : ∀ i, W i)

theorem atomMap_realize (φ : L.Formula V)
    (preserves : (∀ᶠ i in (F : Filter ι), φ.Realize (a i) ↔ φ.Realize id)) :
    φ.Realize (atomMap F a) ↔ φ.Realize id := by
  have he := Language.Ultraproduct.realize_formula_cast (u := F) φ (fun x i => a i x)
  refine he.trans ?_
  constructor
  · intro h
    obtain ⟨i,hp,hq⟩ := (preserves.and h).exists
    exact hp.mp hq
  · intro h
    exact preserves.mono (fun _ hp => hp.mpr h)

def atomEmbedding
    (preserves : ∀ φ : L.Formula V, φ.IsAtomic →
      ∀ᶠ i in (F : Filter ι), φ.Realize (a i) ↔ φ.Realize id) :
    V ↪[L] (F : Filter ι).Product W where
  toEmbedding := ⟨atomMap F a,fun x y eq => by
    let φ : L.Formula V := (Language.Term.var x).equal (Language.Term.var y)
    have h := atomMap_realize F a φ (preserves φ (.equal _ _))
    exact h.mp (Language.Formula.realize_equal.mpr eq)⟩
  map_fun' := by
    intro n f xs
    let φ : L.Formula V := (Language.Term.var (Language.Structure.funMap f xs)).equal
      (.func f (fun j => .var (xs j)))
    have h := atomMap_realize F a φ (preserves φ (.equal _ _))
    apply Language.Formula.realize_equal.mp (h.mpr ?_)
    exact Language.Formula.realize_equal.mpr rfl
  map_rel' := by
    intro n r xs
    let φ : L.Formula V := r.formula (fun j => .var (xs j))
    have h := atomMap_realize F a φ (preserves φ (.rel _ _))
    simpa only [φ,Language.Formula.realize_rel,Language.Term.realize_var,Function.comp_apply,id_eq] using! h

end CompactLascar
