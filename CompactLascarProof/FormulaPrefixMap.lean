module

public import CompactLascarProof.FormulaTracks
public import CompactLascarProof.FormulaPrefix

@[expose] public section


/-! Prefix agreement along an injective map on the evaluated vertices.
A unary equation is needed only when its argument and result occur
in the domain. -/
noncomputable section
open scoped Classical
open FirstOrder
namespace CompactLascar

variable {M : Mesh} {G I V W α : Type*} {H : I → Type*}
variable [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {f : Functions V} {U : Many V H} {t : V → G}
variable {d : Functions W} {A : Many W H} {o : W → G}

structure PrefixMap (P : DiagramPrefix g π) (D : V → Prop) (e : V → W)
    (f : Functions V) (U : Many V H) (t : V → G)
    (d : Functions W) (A : Many W H) (o : W → G) : Prop where
  funcs : ∀ n ≤ P.level, ∀ k x, D x → D (f n k x) → d n k (e x) = e (f n k x)
  labels : ∀ i ∈ P.active, ∀ n ≤ P.level, ∀ x y, D x → D y →
    A i n (e x) (e y) = U i n x y
  tests : ∀ c ∈ P.tests, ∀ x y, D x → D y →
    (Holds c (code A o (e x) (e y)) ↔ Holds c (code U t x y))

variable {D : V → Prop} {e : V → W}

theorem PrefixMap.restrict {P Q : DiagramPrefix g π}
    (h : PrefixMap P D e f U t d A o) (hPQ : P.Refines Q) :
    PrefixMap Q D e f U t d A o :=
  ⟨fun n hn => h.funcs n (hn.trans hPQ.1),
    fun i hi n hn => h.labels i (hPQ.2.1 hi) n (hn.trans hPQ.1),
    fun c hc => h.tests c (hPQ.2.2 hc)⟩

theorem termTracks_prefix (a : α → V) (w : (diagramLanguage g π).Term α)
    (h : PrefixMap (termPrefix w) D e f U t d A o)
    (hd : ∀ x ∈ termValues f U t a w, D x) :
    @TermTracks _ V W α (diagramStructure g π f U t) (diagramStructure g π d A o) e a w := by
  induction w with
  | var => exact trivial
  | @func n s ws ih =>
    have hv (i : Fin n) : ∀ x ∈ termValues f U t a (ws i), D x :=
      fun x hx => hd x (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩))
    refine ⟨fun i => ih i
      (h.restrict ((unionPrefix_right _ _).transitive
        (collectPrefix_refines (fun j => termPrefix (ws j)) i))) (hv i),?_⟩
    have hf := h.restrict (unionPrefix_left (functionPrefix s)
      (collectPrefix fun j => termPrefix (ws j)))
    cases n with
    | zero => exact Empty.elim s
    | succ n =>
      cases n with
      | zero =>
        let x := termAt f U t a (ws 0)
        change e (f s.1 s.2 x) = d s.1 s.2 (e x)
        exact (hf.funcs s.1 le_rfl s.2 x (hv 0 x (termAt_mem_values a (ws 0)))
          (hd _ (Finset.mem_insert_self _ _))).symm
      | succ n => exact Empty.elim s

theorem formulaTracks_prefix (a : α → V) {n : ℕ}
    {φ : (diagramLanguage g π).BoundedFormula α n} (hq : QuantifierFree φ)
    (b : Fin n → V) (h : PrefixMap (formulaPrefix φ) D e f U t d A o)
    (hd : ∀ x ∈ formulaValues f U t a φ b, D x) :
    @FormulaTracks _ V W (diagramStructure g π f U t) (diagramStructure g π d A o) e α a n φ b := by
  induction φ with
  | falsum => exact trivial
  | equal s w =>
    exact ⟨termTracks_prefix (Sum.elim a b) s (h.restrict (unionPrefix_left _ _))
      (fun x hx => hd x (Finset.mem_union_left _ hx)),
      termTracks_prefix (Sum.elim a b) w (h.restrict (unionPrefix_right _ _))
      (fun x hx => hd x (Finset.mem_union_right _ hx))⟩
  | @rel _ l r ws =>
    let v := Sum.elim a b
    have hv (j : Fin l) : ∀ x ∈ termValues f U t v (ws j), D x :=
      fun x hx => hd x (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩)
    refine ⟨fun j => termTracks_prefix v (ws j)
      (h.restrict ((unionPrefix_right _ _).transitive
        (collectPrefix_refines (fun i => termPrefix (ws i)) j))) (hv j),?_⟩
    have hr := h.restrict (unionPrefix_left (relationPrefix r)
      (collectPrefix fun j => termPrefix (ws j)))
    match l with
    | 0 => exact PEmpty.elim r
    | 1 => exact PEmpty.elim r
    | 2 =>
      let x := termAt f U t v (ws 0)
      let y := termAt f U t v (ws 1)
      have hx := hv 0 x (termAt_mem_values v (ws 0))
      have hy := hv 1 y (termAt_mem_values v (ws 1))
      change LabelSymbol g ⊕ Marker g π at r
      rcases r with s | c
      · change (A s.1 s.2.1 (e x) (e y) = s.2.2.val) ↔ (U s.1 s.2.1 x y = s.2.2.val)
        rw [hr.labels s.1 (Finset.mem_singleton_self _) s.2.1 le_rfl x y hx hy]
      · exact hr.tests c (Finset.mem_singleton_self _) x y hx hy
    | _+3 => exact PEmpty.elim r
  | imp p q ihp ihq =>
    exact ⟨ihp hq.1 b (h.restrict (unionPrefix_left _ _))
        (fun x hx => hd x (Finset.mem_union_left _ hx)),
      ihq hq.2 b (h.restrict (unionPrefix_right _ _))
        (fun x hx => hd x (Finset.mem_union_right _ hx))⟩
  | all => exact False.elim hq

theorem formula_realize_prefixMap (a : α → V) {n : ℕ}
    {φ : (diagramLanguage g π).BoundedFormula α n} (hq : QuantifierFree φ)
    (b : Fin n → V) (h : PrefixMap (formulaPrefix φ) D e f U t d A o)
    (hd : ∀ x ∈ formulaValues f U t a φ b, D x) (inj : Set.InjOn e {x | D x}) :
    @Language.BoundedFormula.Realize _ W (diagramStructure g π d A o) _ n φ (e ∘ a) (e ∘ b) ↔
    @Language.BoundedFormula.Realize _ V (diagramStructure g π f U t) _ n φ a b := by
  let := diagramStructure g π f U t
  let := diagramStructure g π d A o
  induction φ with
  | falsum => rfl
  | equal s w =>
    have hsD (x) (hx : x ∈ termValues f U t (Sum.elim a b) s) :=
      hd x (Finset.mem_union_left _ hx)
    have hwD (x) (hx : x ∈ termValues f U t (Sum.elim a b) w) :=
      hd x (Finset.mem_union_right _ hx)
    have hs := termTracks_prefix (Sum.elim a b) s (h.restrict (unionPrefix_left _ _)) hsD
    have hw := termTracks_prefix (Sum.elim a b) w (h.restrict (unionPrefix_right _ _)) hwD
    simp only [Language.BoundedFormula.Realize, ← Sum.comp_elim,
      TermTracks.realize _ _ hs,TermTracks.realize _ _ hw]
    exact ⟨fun eq => inj (hsD _ (termAt_mem_values _ s)) (hwD _ (termAt_mem_values _ w)) eq,
      congrArg e⟩
  | rel r ws =>
    have ht := formulaTracks_prefix a hq b h hd
    have he (i : _) := TermTracks.realize _ _ (ht.1 i)
    simp only [Language.BoundedFormula.Realize, ← Sum.comp_elim,he]
    exact ht.2
  | imp p q ihp ihq =>
    exact imp_congr
      (ihp hq.1 b (h.restrict (unionPrefix_left _ _)) (fun x hx => hd x (Finset.mem_union_left _ hx)))
      (ihq hq.2 b (h.restrict (unionPrefix_right _ _)) (fun x hx => hd x (Finset.mem_union_right _ hx)))
  | all => exact False.elim hq

end CompactLascar
