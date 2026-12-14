module

public import CompactLascarProof.ElementaryGraphInsert
public import CompactLascarProof.AssignedConstants
public import CompactLascarProof.FiniteTypeRealization
public import CompactLascarProof.SaturatedEmbedding

@[expose] public section


/-! A sufficiently saturated model extends a small partial elementary
graph to include any specified element in its domain. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language Set
namespace CompactLascar

universe u v w
variable {L : Language.{u,v}} {V : Type (max u v w)} [L.Structure V] [Nonempty V]

namespace ElementaryGraph

set_option maxHeartbeats 1000000 in
theorem forth (D : ElementaryGraph L V)
    {κ : Cardinal.{max u v w}} (sat : TupleSaturated L V κ)
    (smallTarget : Cardinal.mk D.target < κ) (oneSmall : 1 < κ) (x : V) :
    ∃ y : V, ∀ φ : L.Formula (D.target ⊕ Unit),
      φ.Realize (Sum.elim D.sourceAt (fun _ => x)) ↔
        φ.Realize (Sum.elim Subtype.val (fun _ => y)) := by
  let B := D.target
  let One := PUnit.{max u v w + 1}
  let := Classical.decEq One
  let Vsrc := AssignedConstants D.sourceAt
  let : Nonempty Vsrc := ⟨x⟩
  let φs : Set (L[[B]].Formula One) :=
    {φ | φ.Realize (fun _ => (show Vsrc from x))}
  let req : TupleTypeRequest L V One :=
    {parameters := B
     formulas := φs
     finite := by
       intro s hs
       let ψ := formulaConjunction s.toList
       have hx : ψ.Realize (fun _ => (show Vsrc from x)) :=
         (realize_formulaConjunction _ _).mpr (fun φ hφ => hs (Finset.mem_toList.mp hφ))
       have sEx : Vsrc ⊨ ψ.exClosure :=
         (exists_realize_formula_iff_exClosure ψ).mp ⟨_,hx⟩
       let θ : L.Formula (B ⊕ Empty) := BoundedFormula.constantsVarsEquiv ψ.exClosure
       have hsrc : BoundedFormula.Realize ψ.exClosure (Empty.elim : Empty → Vsrc) default := by
         rw [show (Empty.elim : Empty → Vsrc) = default from Subsingleton.elim _ _]
         exact sEx
       have source : θ.Realize (Sum.elim D.sourceAt (Empty.elim : Empty → V)) :=
         (assignedConstants_eval D.sourceAt ψ.exClosure (Empty.elim : Empty → V)).mp hsrc
       have tEq := D.preserves (B ⊕ Empty)
         (Sum.elim D.sourceAt (Empty.elim : Empty → V))
         (Sum.elim Subtype.val (Empty.elim : Empty → V))
         (fun v => by
           cases v with
           | inl b => exact D.sourceAt_spec b
           | inr n => exact n.elim) θ
       let Vdst := AssignedConstants (Subtype.val : B → V)
       let : Nonempty Vdst := ⟨x⟩
       have hdst : BoundedFormula.Realize ψ.exClosure (Empty.elim : Empty → Vdst) default :=
         (assignedConstants_eval (Subtype.val : B → V) ψ.exClosure (Empty.elim : Empty → V)).mpr (tEq.mp source)
       have dstEx : Vdst ⊨ ψ.exClosure := by
         change BoundedFormula.Realize ψ.exClosure (default : Empty → Vdst) default
         rw [show (default : Empty → Vdst) = Empty.elim from Subsingleton.elim _ _]
         exact hdst
       obtain ⟨a,ha⟩ := (exists_realize_formula_iff_exClosure ψ).mpr dstEx
       exact ⟨a,fun φ hφ => (realize_formulaConjunction _ _).mp ha φ (Finset.mem_toList.mpr hφ)⟩ }
  let W := Ultrapower V (requestFilter L V One)
  let e : V ↪ₑ[L] W := ultrapowerDiagonal (requestFilter L V One)
  obtain ⟨t,ht⟩ := realize_in_requestUltrapower L V One req
  have pSmall : Cardinal.mk One < κ := by
    rw [Cardinal.mk_punit]
    exact oneSmall
  obtain ⟨a,agree⟩ := sat W e B smallTarget One pSmall t
  have eq (φ : L[[B]].Formula One) :
      φ.Realize (fun _ => (show Vsrc from x)) ↔ φ.Realize a := by
    have pos (φ : L[[B]].Formula One) :
        φ.Realize (fun _ => (show Vsrc from x)) → φ.Realize a :=
      fun h => (agree φ).mpr (ht φ h)
    exact ⟨pos φ,fun h => by
      by_contra no
      exact Formula.realize_not.mp (pos φ.not (Formula.realize_not.mpr no)) h⟩
  refine ⟨a PUnit.unit,fun ψ => ?_⟩
  let rename : B ⊕ Unit → B ⊕ One := Sum.map id (fun _ => PUnit.unit)
  let ψ' := ψ.relabel rename
  let φ : L[[B]].Formula One := BoundedFormula.constantsVarsEquiv.symm ψ'
  have zero : (BoundedFormula.constantsVarsEquiv φ : L.Formula (B ⊕ One)) = ψ' :=
    Equiv.apply_symm_apply _ _
  have eq₁ := assignedConstants_eval (L := L) D.sourceAt φ (fun _ : One => x)
  have eq₂ := assignedConstants_eval (L := L) (Subtype.val : B → V) φ a
  rw [zero] at eq₁ eq₂
  have ee : ψ'.Realize (Sum.elim D.sourceAt (fun _ : One => x)) ↔
      ψ'.Realize (Sum.elim Subtype.val a) := eq₁.symm.trans ((eq φ).trans eq₂)
  have le : Sum.elim D.sourceAt (fun _ : One => x) ∘ rename =
      Sum.elim D.sourceAt (fun _ : Unit => x) := funext fun i => by cases i <;> rfl
  have re : Sum.elim (Subtype.val : B → V) a ∘ rename =
      Sum.elim Subtype.val (fun _ : Unit => a PUnit.unit) := funext fun i => by cases i <;> rfl
  simpa only [ψ',Formula.realize_relabel,le,re] using ee

theorem extendDomain (D : ElementaryGraph L V)
    {κ : Cardinal.{max u v w}} (sat : TupleSaturated L V κ)
    (smallTarget : Cardinal.mk D.target < κ) (oneSmall : 1 < κ) (x : V) :
    ∃ E : ElementaryGraph L V, D.graph ⊆ E.graph ∧
      (∃ y, (x,y) ∈ E.graph) ∧ ∃ p : V × V, E.graph ⊆ insert p D.graph := by
  by_cases hx : ∃ y, (x,y) ∈ D.graph
  · obtain ⟨y,hy⟩ := hx
    exact ⟨D,Subset.rfl,⟨y,hy⟩,(x,y),subset_insert _ _⟩
  · obtain ⟨y,types⟩ := D.forth sat smallTarget oneSmall x
    exact ⟨D.insertPair x y (fun z h => hx ⟨z,h⟩) types,
      subset_insert _ _,⟨y,mem_insert _ _⟩,(x,y),Subset.rfl⟩

end ElementaryGraph
end CompactLascar
