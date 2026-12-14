module

public import Mathlib.ModelTheory.ElementaryMaps

@[expose] public section


/-! Renaming constants preserves truth when their assigned values
match the map between the index sets. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

variable {L : Language} {V A B α : Type*} [L.Structure V]

theorem realize_named_formula_map (f : A → B) (a : A → V) (b : B → V)
    (h : b ∘ f = a) (φ : L[[A]].Formula α) (x : α → V) :
    letI := constantsOn.structure a
    letI := constantsOn.structure b
    (L.lhomWithConstantsMap f |>.onFormula φ).Realize x ↔ φ.Realize x := by
  let := constantsOn.structure a
  let := constantsOn.structure b
  let : (LHom.constantsOnMap f).IsExpansionOn V := constantsOnMap_isExpansionOn h
  let : (L.lhomWithConstantsMap f).IsExpansionOn V := LHom.sumMap_isExpansionOn _ _ _
  exact (L.lhomWithConstantsMap f).realize_onFormula φ

end CompactLascar
