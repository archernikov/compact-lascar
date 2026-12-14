module

public import CompactLascarProof.ReboundMesh
public import CompactLascarProof.AmbientOld
public import CompactLascarProof.ParameterTerms
public import CompactLascarProof.TraceFunction

@[expose] public section


/-! The quantifier-free extension condition for arbitrary admissible
target diagrams, as in the formula extension lemma of the manuscript. -/
noncomputable section
open scoped Classical
open FirstOrder
namespace CompactLascar

universe u v
variable {V : Type u} {G I α : Type*} {H : I → Type*} {M : Mesh}
variable [LinearOrder V] [Fintype α]
variable [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {f : Functions V} {U : Many V H} {t : V → G}

abbrev realizes (f : Functions V) (U : Many V H) (t : V → G)
    {n : ℕ} (φ : (diagramLanguage g π).BoundedFormula α n) (a : α → V) (b : Fin n → V) :=
  @Language.BoundedFormula.Realize _ V (diagramStructure g π f U t) _ n φ a b

abbrev realizesCondition (f : Functions V) (U : Many V H) (t : V → G)
    (θ : (diagramLanguage g π).Formula α) (a : α → V) :=
  @Language.Formula.Realize _ V (diagramStructure g π f U t) _ θ a

theorem extend_anywhere (reg : M.Rapid)
    (hc : ∀ i, Continuous (π i)) (ker : IsTotallyDisconnected {u | ∀ i, π i u = 1})
    (op : OpenProjections π) (m : Diagram g π whole f U t)
    {n : ℕ} {φ : (diagramLanguage g π).BoundedFormula α n} (hq : QuantifierFree φ)
    (a : α → V) (b : Fin n → V) (sat : realizes f U t φ a b) :
    ∃ θ : (diagramLanguage g π).Formula α, QuantifierFree θ ∧ realizesCondition f U t θ a ∧
      ∀ (W : Type v) [LinearOrder W] [Nonempty W] (d : Functions W) (A : Many W H) (o : W → G) (a' : α → W),
        Diagram g π whole d A o → realizesCondition d A o θ a' →
        ∃ (N : Type (max u v)) (ord : LinearOrder N) (F : Functions N) (C : Many N H) (q : N → G),
          (@Diagram N G I H M _ _ _ ord g π whole F C q) ∧
          ∃ e : @Language.Embedding (diagramLanguage g π) W N
            (diagramStructure g π d A o) (diagramStructure g π F C q),
            ∃ b' : Fin n → N,
              letI := diagramStructure g π d A o
              letI := diagramStructure g π F C q
              realizes F C q φ (e.toEmbedding ∘ a') b' := by
  let : DecidableEq V := Classical.decEq V
  let := diagramStructure g π f U t
  let D : V → Prop := fun x => x ∈ finiteFormulaDomain (f := f) (U := U) (t := t) φ a b
  let S := GeneratedBy f a
  let X := newVertex (D := D) S
  let J := OldFormulaVertices D S
  let vf := resetOnSubtype D f
  let vU : Many (FormulaVertices D) H := fun i k x y => U i k x.val y.val
  let vt : FormulaVertices D → G := fun x => t x.val
  let : Fintype (FormulaVertices D) := inferInstanceAs (Fintype ↥(finiteFormulaDomain (f := f) (U := U) (t := t) φ a b))
  let : Fintype J := Fintype.ofFinite J
  have closed : ∀ k j x, S x → S (f k j x) := fun k j _ h => .apply h k j
  have mf : Diagram g π whole vf vU vt := m.onSubtype D (fun _ _ => trivial)
  have cf : Keeps X vf := resetOnSubtype_keeps D S f closed
  have reps (x : J) : ∃ w : (diagramLanguage g π).Term α, termAt f U t a w = x.val.val :=
    (generatedBy_iff_term (g := g) (π := π) (U := U) (t := t) _).mp
      (Classical.byContradiction x.property)
  choose τ name using reps
  obtain ⟨E,refines,extend⟩ := lemma_5_1_rapid reg hc ker op mf cf (formulaPrefix φ)
  refine ⟨traceCondition E τ a, traceCondition_qf E τ a, parameterCondition_self _ _, ?_⟩
  intro W orderW nonemptyW d A o a' target holds
  let := diagramStructure g π d A o
  let e' := interpretedTerms d A o τ a'
  have inj : Function.Injective (interpretedTerms f U t τ a) := by
    intro x y h
    exact Subtype.ext (Subtype.ext ((name x).symm.trans (h.trans (name y))))
  let e : J ↪ W := ⟨e',traceCondition_injective E τ inj holds⟩
  obtain ⟨keep,oldModel,agree⟩ := ambient_trace_replacement D S f m target closed E τ a a' name holds
  obtain ⟨j,B,z,good,ext,pre⟩ := extend _ _ _ keep oldModel agree
  let N := Adjoined (W := W) X
  let ord : LinearOrder N := WellOrderingRel.isWellOrder.linearOrder
  let := ord
  obtain ⟨F,C,q,adm,leftFunc,leftCode,rightCode,rightFunc⟩ := adjoinTrace target good e ext
  let l : W ↪ N := targetInclusion X
  let r : FormulaVertices D ↪ N := witnessInclusion X e
  let map := formulaVertexMap r (l (Classical.choice ‹Nonempty W›))
  have oldFunc : ∀ k ≤ (formulaPrefix φ).level, ∀ j (x y : FormulaVertices D)
      (hx : old X x) (hy : old X y),
      f k j x.val = y.val → d k j (e ⟨x,hx⟩) = e ⟨y,hy⟩ := by
    intro k hk j x y hx hy eq
    apply (traceFunction_transport E τ a a' holds k (hk.trans refines.1) j ⟨x,hx⟩ ⟨y,hy⟩).mp
    exact (congrArg (f k j) (name ⟨x,hx⟩)).trans (eq.trans (name ⟨y,hy⟩).symm)
  have pref := adjoined_prefixMap (formulaPrefix φ) e (l (Classical.choice ‹Nonempty W›))
    closed pre oldFunc leftFunc rightFunc rightCode
  have sat' := (formula_realize_prefixMap a hq b pref
    (fun x hx => Finset.mem_union_right _ hx)
    (formulaVertexMap_injOn r (l (Classical.choice ‹Nonempty W›)))).mpr sat
  let emb := diagramEmbedding (g := g) (π := π) (f := d) (U := A) (t := o)
    l F C q (fun n k x => (leftFunc n k x).symm) leftCode
  let := diagramStructure g π F C q
  have par : map ∘ a = emb.toEmbedding ∘ a' := by
    funext i
    have hx : D (a i) := Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))
    let x : FormulaVertices D := ⟨a i,hx⟩
    have hs : old X x := not_not_intro (.parameter i)
    have eq := traceCondition_parameter E τ holds i ⟨x,hs⟩ (name ⟨x,hs⟩).symm
    change formulaVertexMap r (l (Classical.choice ‹Nonempty W›)) x.val = l (a' i)
    rw [formulaVertexMap_apply]
    exact (witnessMap_old X e x hs).trans (congrArg l eq.symm)
  change realizes F C q φ (map ∘ a) (map ∘ b) at sat'
  rw [par] at sat'
  exact ⟨N,ord,F,C,q,adm,emb,map ∘ b,sat'⟩

end CompactLascar
