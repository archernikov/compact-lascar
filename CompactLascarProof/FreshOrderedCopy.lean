module

public import CompactLascarProof.SaturatedDiagramAmalgam
public import CompactLascarProof.OrderedAmalgamMap
public import CompactLascarProof.ClosedDiagramPiece

@[expose] public section


/-! Absorb the disjoint ordered amalgam of a closed subset and a
second diagram, fixing the old subset pointwise. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe uG uI uH w
variable {G : Type uG} {I : Type uI} {H : I → Type uH} {M : Mesh}
variable [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
variable [∀ j, Group (H j)] [∀ j, MetricSpace (H j)]
variable [∀ j, IsIsometricSMul (H j) (H j)] [∀ j, IsIsometricSMul (H j)ᵐᵒᵖ (H j)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {V W : Type (max uG uI uH w)} [LinearOrder V] [Nonempty V] [LinearOrder W]
variable {f : Functions V} {U : Many V H} {t : V → G}
variable {d : Functions W} {A : Many W H} {o : W → G}

theorem saturated_fresh_ordered_copy
    (hc : ∀ j, Continuous (π j))
    (qe : QuantifierElimination.{0,max uG uI uH,max uG uI uH w,0}
      (admissibleCompanionIn.{uG,uI,uH,w} g π))
    (m : Diagram g π whole f U t) (other : Diagram g π whole d A o)
    {κ : Cardinal.{max uG uI uH w}}
    (model : @Theory.Model _ V (diagramStructure g π f U t)
      (admissibleCompanionIn.{uG,uI,uH,w} g π))
    (sat : @TupleSaturated (diagramLanguage g π) V (diagramStructure g π f U t) κ)
    (B : Set V) (closed : ∀ n k x, x ∈ B → f n k x ∈ B)
    (small : Cardinal.mk (B ⊕ W) < κ) :
    ∃ p : OrderedAmalgamData (g := g) (π := π) (closedPieceFunctions B closed)
        (closedPieceLabels B U) (closedPiecePhases B t) d A o,
      ∃ j : @Language.Embedding (diagramLanguage g π) (B ⊕ W) V
        (diagramStructure g π p.functions p.labels (Sum.elim (closedPiecePhases B t) o))
        (diagramStructure g π f U t),
        ∀ b : B, j (.inl b) = b.val := by
  let := sumLinearOrder B W
  obtain ⟨p,good⟩ := canonical_ordered_amalgam (diagram_closedPiece m B closed) other
  let X : B ⊕ W → Prop := fun x => ∃ y : W, x = .inr y
  have left (x : {x // old X x}) : ∃ b : B, x.val = .inl b := by
    rcases h : x.val with b | y
    · exact ⟨b,rfl⟩
    · exact (x.property ⟨y,h⟩).elim
  let point (x : {x // old X x}) := (left x).choose
  have pointEq (x : {x // old X x}) : x.val = .inl (point x) := (left x).choose_spec
  let e : {x // old X x} ↪ V :=
    ⟨fun x => (point x).val,fun x y h => Subtype.ext
      ((pointEq x).trans ((congrArg Sum.inl (Subtype.ext h)).trans (pointEq y).symm))⟩
  have oldClosed : Keeps X p.functions := by
    intro n k x hx
    have he := pointEq ⟨x,hx⟩
    change x = .inl _ at he
    rw [he,p.leftFun]
    rintro ⟨_,h⟩
    cases h
  have funcs (n : ℕ) (k : Fin n) (x : {x // old X x}) :
      f n k (e x) = e ⟨p.functions n k x.val,oldClosed n k x.val x.property⟩ := by
    let y : {x // old X x} := ⟨p.functions n k x.val,oldClosed n k x.val x.property⟩
    change f n k (point x).val = (point y).val
    have h : y.val = .inl (closedPieceFunctions B closed n k (point x)) :=
      (congrArg (p.functions n k) (pointEq x)).trans (p.leftFun n k (point x))
    exact congrArg Subtype.val (Sum.inl_injective (h.symm.trans (pointEq y)))
  have codes (x y : {x // old X x}) :
      code p.labels (Sum.elim (closedPiecePhases B t) o) x.val y.val = code U t (e x) (e y) := by
    rw [pointEq x,pointEq y]
    exact Prod.ext (funext fun i => funext fun n => p.leftLabel i n (point x) (point y)) rfl
  obtain ⟨j,hj⟩ := saturated_diagram_amalgam hc qe m good small model sat e oldClosed funcs codes
  refine ⟨p,j,fun b => ?_⟩
  have hx : old X (.inl b) := by rintro ⟨_,h⟩; cases h
  exact (hj (.inl b) hx).trans (congrArg Subtype.val
    (Sum.inl_injective (pointEq ⟨.inl b,hx⟩)).symm)

end CompactLascar
