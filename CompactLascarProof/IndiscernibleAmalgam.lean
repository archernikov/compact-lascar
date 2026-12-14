module

public import CompactLascarProof.IndiscernibleGenerated
public import CompactLascarProof.SharedCopiesAmalgam
public import CompactLascarProof.ClosedDiagramPiece

@[expose] public section


/-! An indiscernible row can share a single copy of a generated
tuple when its intersection with the first row lies in the base. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe w
variable {G I α : Type*} {V : Type w} {H : I → Type*} {M : Mesh}
variable [Group G] [TopologicalSpace G] [T2Space G] [LinearOrder V]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {f : Functions V} {U : Many V H} {t : V → G}
variable [CompactSpace (Y g π)] [TotallyDisconnectedSpace (Y g π)]
variable {β : Type} [Finite β] {C : Set V} {b : ℕ → β → V} {a : α → V}

set_option maxHeartbeats 1500000 in
theorem indisc_row_amalgam (m : Diagram g π whole f U t)
    (row : DiagramRow (g := g) (π := π) f U t C b)
    (overBase : ∀ x, GeneratedBy f a x → GeneratedBy f (b 0) x →
      GeneratedBy f (Subtype.val : C → V) x) :
    ∃ (N : Type w) (ord : LinearOrder N) (F : Functions N) (B : Many N H) (z : N → G),
      @Diagram N G I H M _ _ _ ord g π whole F B z ∧
      ∃ l : @Language.Embedding (diagramLanguage g π) V N
        (diagramStructure g π f U t) (diagramStructure g π F B z),
      ∃ a' : α → N, ∀ i (φ : (diagramLanguage g π).Formula (α ⊕ β)),
        QuantifierFree φ →
        (@Formula.Realize _ V (diagramStructure g π f U t) _ φ (Sum.elim a (b 0)) ↔
          @Formula.Realize _ N (diagramStructure g π F B z) _ φ (Sum.elim a' (l ∘ b i))) := by
  let := diagramStructure g π f U t
  let S : Set V := {x | GeneratedBy f a x ∨ GeneratedBy f (b 0) x}
  let X (x : S) : Prop := ¬ GeneratedBy f (b 0) x.val
  let N := Adjoined (W := V) X
  let ord : LinearOrder N := WellOrderingRel.isWellOrder.linearOrder
  let := ord
  have closed n k x (hx : x ∈ S) : f n k x ∈ S :=
    hx.elim (fun h => .inl (.apply h n k)) (fun h => .inr (.apply h n k))
  let d := closedPieceFunctions S closed
  let A := closedPieceLabels S U
  let o := closedPiecePhases S t
  have sub := diagram_closedPiece m S closed
  let rgen (x : {x // old X x}) : {y // GeneratedBy f (b 0) y} :=
    ⟨x.val.val,Classical.byContradiction x.property⟩
  let e (i : ℕ) : {x // old X x} ↪ V :=
    ⟨fun x => generatedTransport (g := g) (π := π) (U := U) (t := t) (b 0) (b i) (rgen x),
     fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : {y // GeneratedBy f (b 0) y} => z.val)
       (generatedTransport_injective (row.single 0 i) h)))⟩
  have oc : Keeps X d := fun n k x hx => not_not_intro (.apply (Classical.byContradiction hx) n k)
  have fs (i n) (k : Fin n) (x : {x // old X x}) :
      f n k (e i x) = e i ⟨d n k x.val,oc n k x.val x.property⟩ :=
    (generatedTransport_fun (row.single 0 i) (rgen x) n k).symm
  have labs (j i n) (x y : {x // old X x}) :
      A i n x.val y.val = U i n (e j x) (e j y) :=
    congrArg (fun c : Word H × G => c.1 i n) (generatedTransport_pairCode m (row.single 0 j) (rgen x) (rgen y))
  have ph (j : ℕ) (x : {x // old X x}) : o x.val = t (e j x) := by
    have h := indiscTerm_phase m row (generatedTerm (g := g) (π := π) (U := U) (t := t) (b 0) (rgen x)) j
    rw [generatedTerm_eval] at h
    exact h.symm
  have inter (i j : ℕ) (x y : {x // old X x}) (h : e i x = e j y) : x.val = y.val := by
    apply Subtype.ext
    have h' := indiscTerm_overlap row i j (generatedTerm (g := g) (π := π) (U := U) (t := t) (b 0) (rgen x))
      (generatedTerm (g := g) (π := π) (U := U) (t := t) (b 0) (rgen y)) h
    rw [generatedTerm_eval,generatedTerm_eval] at h'
    exact h'
  have baseFixed (j : ℕ) (x : {x // old X x}) (ha : GeneratedBy f a x.val.val) :
      e j x = x.val.val := by
    exact indiscTerm_fixes row (overBase _ ha (rgen x).property)
      (generatedTerm (g := g) (π := π) (U := U) (t := t) (b 0) (rgen x)) (generatedTerm_eval _ _) j
  have same (j n) (k : Fin n) (x : S) (hx : X x) (h : old X (d n k x)) :
      e j ⟨d n k x,h⟩ = e 0 ⟨d n k x,h⟩ := by
    have ha : GeneratedBy f a x.val := x.property.resolve_right hx
    exact (baseFixed j ⟨d n k x,h⟩ (.apply ha n k)).trans
      (baseFixed 0 ⟨d n k x,h⟩ (.apply ha n k)).symm
  obtain ⟨F,B,z,good,fl,fr,cl,cr⟩ := shared_copies_amalgam m sub 0 e oc fs labs ph inter same
  let l := targetInclusion (W := V) X
  let r := fun i => witnessInclusion X (e i)
  let sV := diagramStructure g π f U t
  let sS := diagramStructure g π d A o
  let sN := diagramStructure g π F B z
  let := sV
  let := sS
  let := sN
  let lE := diagramEmbedding (g := g) (π := π) l F B z (fun n k x => (fl n k x).symm) cl
  let rE i := diagramEmbedding (g := g) (π := π) (r i) F B z (fun n k x => (fr i n k x).symm) (cr i)
  let incl := closedPieceInclusion (g := g) (π := π) (U := U) (t := t) S closed
  let sa (x : α) : S := ⟨a x,.inl (.parameter x)⟩
  let sb (x : β) : S := ⟨b 0 x,.inr (.parameter x)⟩
  let a' := r 0 ∘ sa
  refine ⟨N,ord,F,B,z,good,lE,a',?_⟩
  intro i φ hq
  have eA : r i ∘ sa = a' := by
    funext x
    by_cases hx : X (sa x)
    · change witnessMap X (e i) (sa x) = witnessMap X (e 0) (sa x)
      rw [witnessMap_new X (e i) _ hx,witnessMap_new X (e 0) _ hx]
    · change witnessMap X (e i) (sa x) = witnessMap X (e 0) (sa x)
      rw [witnessMap_old X (e i) _ hx,witnessMap_old X (e 0) _ hx,
        baseFixed i _ (.parameter x),baseFixed 0 _ (.parameter x)]
  have eB : r i ∘ sb = lE ∘ b i := by
    funext x
    have h : old X (sb x) := not_not_intro (.parameter x)
    change witnessMap X (e i) (sb x) = Sum.inl (b i x)
    rw [witnessMap_old X (e i) _ h]
    exact congrArg Sum.inl (generatedTransport_term (row.single 0 i) _ (.var x) rfl)
  have qf₀ := embedding_realize_qf incl hq (Sum.elim sa sb) default
  have qfᵢ := embedding_realize_qf (rE i) hq (Sum.elim sa sb) default
  have args₀ : ⇑incl ∘ Sum.elim sa sb = Sum.elim a (b 0) := funext fun x => by cases x <;> rfl
  have argsᵢ : ⇑(rE i) ∘ Sum.elim sa sb = Sum.elim a' (lE ∘ b i) := by
    change r i ∘ Sum.elim sa sb = _
    rw [Sum.comp_elim,eA,eB]
  rw [args₀,show ⇑incl ∘ (default : Fin 0 → S) = default from Subsingleton.elim _ _] at qf₀
  rw [argsᵢ,show ⇑(rE i) ∘ (default : Fin 0 → S) = default from Subsingleton.elim _ _] at qfᵢ
  exact qf₀.trans qfᵢ.symm

end CompactLascar
