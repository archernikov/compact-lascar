module

public import CompactLascarProof.FormulaDomain
public import CompactLascarProof.DiagramPullback

@[expose] public section


/-! The finite subtype carries the same quantifier-free facts as the
ambient diagram on the given assignment. -/
noncomputable section
open scoped Classical
open FirstOrder
namespace CompactLascar

theorem embedding_realize_qf {L : Language} {V W α : Type*}
    [L.Structure V] [L.Structure W] (e : V ↪[L] W)
    {n : ℕ} {φ : L.BoundedFormula α n} (hq : QuantifierFree φ)
    (a : α → V) (b : Fin n → V) :
    φ.Realize (e ∘ a) (e ∘ b) ↔ φ.Realize a b := by
  induction φ with
  | falsum => rfl
  | equal =>
    simp only [Language.BoundedFormula.Realize, ← Sum.comp_elim, Language.HomClass.realize_term,
      EmbeddingLike.apply_eq_iff_eq e]
  | rel =>
    simp only [Language.BoundedFormula.Realize, ← Sum.comp_elim, Language.HomClass.realize_term]
    exact Language.StrongHomClass.map_rel e _ _
  | imp p q ihp ihq => exact imp_congr (ihp hq.1 b) (ihq hq.2 b)
  | all => exact False.elim hq

variable {M : Mesh} {G I V α : Type*} {H : I → Type*}
variable [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {f : Functions V} {U : Many V H} {t : V → G}

theorem formula_realize_subtype (D : V → Prop)
    {n : ℕ} {φ : (diagramLanguage g π).BoundedFormula α n} (hq : QuantifierFree φ)
    (a : α → {x // D x}) (b : Fin n → {x // D x})
    (hd : ∀ x ∈ formulaValues f U t (Subtype.val ∘ a) φ (Subtype.val ∘ b), D x) :
    @FirstOrder.Language.BoundedFormula.Realize _ {x // D x}
      (diagramStructure g π (resetOnSubtype D f) (fun i k x y => U i k x.val y.val)
        (fun x => t x.val)) _ n φ a b ↔
    @FirstOrder.Language.BoundedFormula.Realize _ V
      (diagramStructure g π f U t) _ n φ (Subtype.val ∘ a) (Subtype.val ∘ b) := by
  let emb : {x // D x} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let e := diagramEmbedding (g := g) (π := π) (f := resetOnSubtype D f)
    (U := fun i k x y => U i k x.val y.val) (t := fun x => t x.val)
    emb (resetFunctions D f) U t (fun _ _ _ => rfl) (fun _ _ => rfl)
  let := diagramStructure g π (resetOnSubtype D f)
    (fun i k (x y : {x // D x}) => U i k x.val y.val) (fun x => t x.val)
  let := diagramStructure g π (resetFunctions D f) U t
  exact (embedding_realize_qf e hq a b).symm.trans
    (formula_realize_reset f U t (Subtype.val ∘ a) hq (Subtype.val ∘ b) D hd)

/-- The canonical finite domain includes the assignment as well as the
values of every subterm of the quantifier-free formula. -/
def finiteFormulaDomain [Fintype α] {n : ℕ}
    (φ : (diagramLanguage g π).BoundedFormula α n) (a : α → V) (b : Fin n → V) : Finset V :=
  (Finset.univ.image a ∪ Finset.univ.image b) ∪ formulaValues f U t a φ b

theorem finiteFormulaDomain_realize [Fintype α] {n : ℕ}
    {φ : (diagramLanguage g π).BoundedFormula α n} (hq : QuantifierFree φ)
    (a : α → V) (b : Fin n → V) :
    let S := finiteFormulaDomain (f := f) (U := U) (t := t) φ a b
    let D := fun x => x ∈ S
    ∃ a' : α → {x // D x}, ∃ b' : Fin n → {x // D x},
      Subtype.val ∘ a' = a ∧ Subtype.val ∘ b' = b ∧
      (@FirstOrder.Language.BoundedFormula.Realize _ {x // D x}
        (diagramStructure g π (resetOnSubtype D f)
          (fun i k x y => U i k x.val y.val) (fun x => t x.val)) _ n φ a' b' ↔
       @FirstOrder.Language.BoundedFormula.Realize _ V
        (diagramStructure g π f U t) _ n φ a b) := by
  dsimp only
  let S := finiteFormulaDomain (f := f) (U := U) (t := t) φ a b
  let a' (i : α) : {x // x ∈ S} :=
    ⟨a i, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))⟩
  let b' (i : Fin n) : {x // x ∈ S} :=
    ⟨b i, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ i)))⟩
  exact ⟨a',b',rfl,rfl,formula_realize_subtype (fun x => x ∈ S) hq a' b'
    (fun x hx => Finset.mem_union_right _ hx)⟩

/-- A predicate closed under the original functions stays closed on the
reset subtype, in the form required by finite extension. -/
theorem resetOnSubtype_keeps (D S : V → Prop) (f : Functions V)
    (closed : ∀ n j x, S x → S (f n j x)) :
    Keeps (fun x : {x // D x} => ¬ S x.val) (resetOnSubtype D f) := by
  intro n j x hx
  have hs : S x.val := Classical.byContradiction hx
  apply not_not_intro
  change S (resetFunctions D f n j x.val)
  unfold resetFunctions
  split
  · exact closed n j x.val hs
  · exact hs

end CompactLascar
