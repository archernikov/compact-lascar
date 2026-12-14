module

public import CompactLascarProof.OrderedDisjoint
public import CompactLascarProof.DiagramLanguage
public import Mathlib.Data.Sum.Order

@[expose] public section


/-! Maps of disjoint ordered amalgams preserve mixed pairs when
the two maps preserve the individual phases. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

variable {G I V W V' W' : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable (f : Functions V) (U : Many V H) (t : V → G)
variable (d : Functions W) (A : Many W H) (o : W → G)

structure OrderedAmalgamData where
  functions : Functions (V ⊕ W)
  labels : Many (V ⊕ W) H
  leftFun : ∀ n k x, functions n k (.inl x) = .inl (f n k x)
  rightFun : ∀ n k y, functions n k (.inr y) = .inr (d n k y)
  leftLabel : ∀ i n x y, labels i n (.inl x) (.inl y) = U i n x y
  rightLabel : ∀ i n x y, labels i n (.inr x) (.inr y) = A i n x y
  crossLabel : ∀ i n x y, labels i n (.inl x) (.inr y) = (g i).pick n (π i ((t x)⁻¹ * o y))
  reverseLabel : ∀ i n x y, labels i n (.inr y) (.inl x) = ((g i).pick n (π i ((t x)⁻¹ * o y)))⁻¹

variable {f U t d A o}
variable {f' : Functions V'} {U' : Many V' H} {t' : V' → G}
variable {d' : Functions W'} {A' : Many W' H} {o' : W' → G}

def orderedAmalgamEmbedding
    (p : OrderedAmalgamData (g := g) (π := π) f U t d A o)
    (q : OrderedAmalgamData (g := g) (π := π) f' U' t' d' A' o')
    (l : V ↪ V') (r : W ↪ W')
    (lf : ∀ n k x, l (f n k x) = f' n k (l x)) (rf : ∀ n k x, r (d n k x) = d' n k (r x))
    (lu : ∀ i n x y, U' i n (l x) (l y) = U i n x y)
    (ru : ∀ i n x y, A' i n (r x) (r y) = A i n x y)
    (lt : ∀ x, t' (l x) = t x) (rt : ∀ x, o' (r x) = o x) :
    @Language.Embedding (diagramLanguage g π) (V ⊕ W) (V' ⊕ W')
      (diagramStructure g π p.functions p.labels (Sum.elim t o))
      (diagramStructure g π q.functions q.labels (Sum.elim t' o')) := by
  let m : V ⊕ W ↪ V' ⊕ W' :=
    ⟨Sum.map l r,Sum.map_injective.mpr ⟨l.injective,r.injective⟩⟩
  apply diagramEmbedding m q.functions q.labels (Sum.elim t' o')
  · intro n k x
    cases x with
    | inl x =>
      rw [p.leftFun]
      change Sum.inl (l (f n k x)) = q.functions n k (.inl (l x))
      rw [q.leftFun,lf]
    | inr x =>
      rw [p.rightFun]
      change Sum.inr (r (d n k x)) = q.functions n k (.inr (r x))
      rw [q.rightFun,rf]
  · intro x y
    apply Prod.ext
    · funext i n
      rcases x with x | x <;> rcases y with y | y
      · change q.labels i n (.inl (l x)) (.inl (l y)) = p.labels i n (.inl x) (.inl y)
        rw [p.leftLabel,q.leftLabel,lu]
      · change q.labels i n (.inl (l x)) (.inr (r y)) = p.labels i n (.inl x) (.inr y)
        rw [p.crossLabel,q.crossLabel,lt,rt]
      · change q.labels i n (.inr (r x)) (.inl (l y)) = p.labels i n (.inr x) (.inl y)
        rw [p.reverseLabel,q.reverseLabel,lt,rt]
      · change q.labels i n (.inr (r x)) (.inr (r y)) = p.labels i n (.inr x) (.inr y)
        rw [p.rightLabel,q.rightLabel,ru]
    · have phase (x : V ⊕ W) : Sum.elim t' o' (m x) = Sum.elim t o x := by
        cases x with
        | inl x => exact lt x
        | inr x => exact rt x
      exact congrArg₂ (fun a b : G => a⁻¹ * b) (phase x) (phase y)

@[instance_reducible]
def sumLinearOrder (V W : Type*) [LinearOrder V] [LinearOrder W] : LinearOrder (V ⊕ W) :=
  LinearOrder.lift' (toLex : V ⊕ W → V ⊕ₗ W) toLex.injective

omit [TopologicalSpace G] in
theorem canonical_ordered_amalgam [LinearOrder V] [LinearOrder W]
    [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]
    (left : Diagram g π whole f U t) (right : Diagram g π whole d A o) :
    letI := sumLinearOrder V W
    ∃ p : OrderedAmalgamData (g := g) (π := π) f U t d A o,
      Diagram g π whole p.functions p.labels (Sum.elim t o) := by
  let := sumLinearOrder V W
  obtain ⟨F,C,good,lf,rf,ll,rl,c,rev⟩ := diagram_ordered_disjoint left right Sum.Lex.inl_lt_inr
  exact ⟨⟨F,C,lf,rf,ll,rl,c,rev⟩,good⟩

end CompactLascar
