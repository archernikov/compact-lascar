module

public import CompactLascarProof.FormulaDomain

@[expose] public section


/-! Finite prefixes containing the symbols of first-order formulas. -/
noncomputable section
open scoped Classical
open FirstOrder
namespace CompactLascar

variable {I C : Type*}

def emptyPrefix : Prefix I C := ⟨0, ∅, ∅⟩

def unionPrefix (p q : Prefix I C) : Prefix I C :=
  ⟨max p.level q.level, p.active ∪ q.active, p.tests ∪ q.tests⟩

theorem unionPrefix_left (p q : Prefix I C) : (unionPrefix p q).Refines p :=
  ⟨le_max_left _ _, Finset.subset_union_left, Finset.subset_union_left⟩

theorem unionPrefix_right (p q : Prefix I C) : (unionPrefix p q).Refines q :=
  ⟨le_max_right _ _, Finset.subset_union_right, Finset.subset_union_right⟩

theorem Prefix.Refines.transitive {p q r : Prefix I C}
    (h : p.Refines q) (h' : q.Refines r) : p.Refines r :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

def collectPrefix {ι : Type*} [Fintype ι] (p : ι → Prefix I C) : Prefix I C :=
  ⟨Finset.univ.sup (fun i => (p i).level),
    Finset.univ.biUnion (fun i => (p i).active),
    Finset.univ.biUnion (fun i => (p i).tests)⟩

theorem collectPrefix_refines {ι : Type*} [Fintype ι]
    (p : ι → Prefix I C) (i : ι) : (collectPrefix p).Refines (p i) :=
  ⟨Finset.le_sup (f := fun j => (p j).level) (Finset.mem_univ i),
    fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,h⟩,
    fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,h⟩⟩

variable {M : Mesh} {G α : Type*} {H : I → Type*}
variable [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}

abbrev DiagramPrefix (g : FamilyNets M H) (π : Maps G H) := Prefix I (Marker g π)

def functionPrefix : ∀ {n}, (diagramLanguage g π).Functions n → DiagramPrefix g π
  | 0, f => Empty.elim f
  | 1, f => ⟨f.1, ∅, ∅⟩
  | _+2, f => Empty.elim f

def relationPrefix : ∀ {n}, (diagramLanguage g π).Relations n → DiagramPrefix g π
  | 0, r => PEmpty.elim r
  | 1, r => PEmpty.elim r
  | 2, .inl s => ⟨s.2.1, {s.1}, ∅⟩
  | 2, .inr c => ⟨0, ∅, {c}⟩
  | _+3, r => PEmpty.elim r

def termPrefix : (diagramLanguage g π).Term α → DiagramPrefix g π
  | .var _ => emptyPrefix
  | .func f ts => unionPrefix (functionPrefix f) (collectPrefix fun j => termPrefix (ts j))

def formulaPrefix : ∀ {n}, (diagramLanguage g π).BoundedFormula α n → DiagramPrefix g π
  | _, .falsum => emptyPrefix
  | _, .equal s t => unionPrefix (termPrefix s) (termPrefix t)
  | _, .rel r ts => unionPrefix (relationPrefix r) (collectPrefix fun j => termPrefix (ts j))
  | _, .imp p q => unionPrefix (formulaPrefix p) (formulaPrefix q)
  | _, .all p => formulaPrefix p

variable {V : Type*}
variable {f d : Functions V} {U A : Many V H} {t o : V → G} {D : V → Prop}

theorem Agree.restrictPrefix {P Q : DiagramPrefix g π}
    (h : Agree P D f U t d A o) (hPQ : P.Refines Q) : Agree Q D f U t d A o :=
  ⟨fun n hn => h.funcs n (hn.trans hPQ.1),
    fun i hi n hn => h.labels i (hPQ.2.1 hi) n (hn.trans hPQ.1),
    fun c hc => h.tests c (hPQ.2.2 hc)⟩

abbrev termAt (f : Functions V) (U : Many V H) (t : V → G) (a : α → V)
    (w : (diagramLanguage g π).Term α) : V :=
  @FirstOrder.Language.Term.realize _ V (diagramStructure g π f U t) _ a w

theorem termAt_mem_values (a : α → V) (w : (diagramLanguage g π).Term α) :
    termAt f U t a w ∈ termValues f U t a w := by
  cases w with
  | var => exact Finset.mem_singleton_self _
  | func => exact Finset.mem_insert_self _ _

theorem termAt_agree (a : α → V) (w : (diagramLanguage g π).Term α)
    (h : Agree (termPrefix w) D f U t d A o)
    (hd : ∀ x ∈ termValues f U t a w, D x) :
    termAt d A o a w = termAt f U t a w := by
  induction w with
  | var => rfl
  | @func n s ws ih =>
    have hv (i : Fin n) : ∀ x ∈ termValues f U t a (ws i), D x :=
      fun x hx => hd x (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩))
    have he (i : Fin n) := ih i
      (h.restrictPrefix ((unionPrefix_right _ _).transitive
        (collectPrefix_refines (fun j => termPrefix (ws j)) i))) (hv i)
    have hf := h.restrictPrefix (unionPrefix_left (functionPrefix s)
      (collectPrefix fun j => termPrefix (ws j)))
    cases n with
    | zero => exact Empty.elim s
    | succ n =>
      cases n with
      | zero =>
        change d s.1 s.2 (termAt d A o a (ws 0)) =
          f s.1 s.2 (termAt f U t a (ws 0))
        rw [he 0]
        exact hf.funcs s.1 le_rfl s.2 _ (hv 0 _ (termAt_mem_values a (ws 0)))
      | succ n => exact Empty.elim s

/-- Agreement on the formula prefix and its evaluated subterms preserves
truth of a quantifier-free formula on the given tuple. -/
theorem formula_realize_agree (a : α → V) {n : ℕ}
    {φ : (diagramLanguage g π).BoundedFormula α n} (hq : QuantifierFree φ)
    (b : Fin n → V) (h : Agree (formulaPrefix φ) D f U t d A o)
    (hd : ∀ x ∈ formulaValues f U t a φ b, D x) :
    @FirstOrder.Language.BoundedFormula.Realize _ V
      (diagramStructure g π d A o) _ n φ a b ↔
    @FirstOrder.Language.BoundedFormula.Realize _ V
      (diagramStructure g π f U t) _ n φ a b := by
  induction φ with
  | falsum => rfl
  | equal s w =>
    have hs := termAt_agree (Sum.elim a b) s (h.restrictPrefix (unionPrefix_left _ _))
      (fun x hx => hd x (Finset.mem_union_left _ hx))
    have hw := termAt_agree (Sum.elim a b) w (h.restrictPrefix (unionPrefix_right _ _))
      (fun x hx => hd x (Finset.mem_union_right _ hx))
    change (termAt d A o (Sum.elim a b) s = termAt d A o (Sum.elim a b) w) ↔
      (termAt f U t (Sum.elim a b) s = termAt f U t (Sum.elim a b) w)
    rw [hs,hw]
  | @rel n l r ws =>
    let v := Sum.elim a b
    have hv (j : Fin l) : ∀ x ∈ termValues f U t v (ws j), D x :=
      fun x hx => hd x (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩)
    have he (j : Fin l) := termAt_agree v (ws j)
      (h.restrictPrefix ((unionPrefix_right _ _).transitive
        (collectPrefix_refines (fun i => termPrefix (ws i)) j))) (hv j)
    have hr := h.restrictPrefix (unionPrefix_left (relationPrefix r)
      (collectPrefix fun j => termPrefix (ws j)))
    change (diagramStructure g π d A o).RelMap r (fun j => termAt d A o v (ws j)) ↔
      (diagramStructure g π f U t).RelMap r (fun j => termAt f U t v (ws j))
    rw [funext he]
    match l with
    | 0 => exact PEmpty.elim r
    | 1 => exact PEmpty.elim r
    | 2 =>
      let x := termAt f U t v (ws 0)
      let y := termAt f U t v (ws 1)
      have hx : D x := hv 0 x (termAt_mem_values v (ws 0))
      have hy : D y := hv 1 y (termAt_mem_values v (ws 1))
      change LabelSymbol g ⊕ Marker g π at r
      rcases r with s | c
      · change (A s.1 s.2.1 x y = s.2.2.val) ↔ (U s.1 s.2.1 x y = s.2.2.val)
        rw [hr.labels s.1 (Finset.mem_singleton_self _) s.2.1 le_rfl x y hx hy]
      · exact hr.tests c (Finset.mem_singleton_self _) x y hx hy
    | _+3 => exact PEmpty.elim r
  | imp p q ihp ihq =>
    exact imp_congr
      (ihp hq.1 b (h.restrictPrefix (unionPrefix_left _ _))
        (fun x hx => hd x (Finset.mem_union_left _ hx)))
      (ihq hq.2 b (h.restrictPrefix (unionPrefix_right _ _))
        (fun x hx => hd x (Finset.mem_union_right _ hx)))
  | all => exact False.elim hq

end CompactLascar
