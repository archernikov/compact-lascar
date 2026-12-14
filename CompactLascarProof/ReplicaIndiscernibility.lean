module

public import CompactLascarProof.ReplicaMaps
public import CompactLascarProof.IndiscernibleRows
public import CompactLascarProof.QuantifierElimination
public import CompactLascarProof.FormulaSubtype

@[expose] public section


/-! The copies in the canonical replica construction form an
indiscernible row over the shared base in any quantifier-eliminating
extension of the replica diagram. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language Set
namespace CompactLascar

universe uG uI uH w
variable {G : Type uG} {I : Type uI} {H : I → Type uH} {M : Mesh}
variable [Group G] [TopologicalSpace G] [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {V W : Type (max uG uI uH w)} [LinearOrder V] [Nonempty W]
variable {f : Functions V} {U : Many V H} {t : V → G}
variable (C : Set V)

@[instance_reducible]
def replicaDiagramStructure : (diagramLanguage g π).Structure (Replicas (J := ℕ) C) :=
  diagramStructure g π (replicaFunctions C f) (replicaLabels (g := g) (π := π) C U t)
    (t ∘ replicaOriginal C)

def replicaDiagramEmbedding (i : ℕ) (closed : ∀ n k (x : C), f n k x.val ∈ C) :
    @Language.Embedding (diagramLanguage g π) V (Replicas (J := ℕ) C)
      (diagramStructure g π f U t) (replicaDiagramStructure (g := g) (π := π) (f := f) (U := U) (t := t) C) := by
  apply diagramEmbedding (replicaEmbedding C i)
  · intro n k x
    exact (replicaFunctions_point C closed i n k x).symm
  · intro x y
    apply Prod.ext
    · exact funext (fun r => funext (fun n => replicaLabels_point C U t i r n x y))
    · change (t (replicaOriginal C (replicaPoint C i x)))⁻¹ *
        t (replicaOriginal C (replicaPoint C i y)) = (t x)⁻¹ * t y
      rw [replicaOriginal_point,replicaOriginal_point]

set_option maxHeartbeats 1000000 in
theorem replicaRow_indiscernible {T : (diagramLanguage g π).Theory}
    (qe : QuantifierElimination.{0,max uG uI uH,max uG uI uH w,0} T)
    (closed : ∀ n k (x : C), f n k x.val ∈ C)
    [s : (diagramLanguage g π).Structure W] [W ⊨ T]
    (e : @Language.Embedding (diagramLanguage g π) (Replicas (J := ℕ) C) W
      (replicaDiagramStructure (g := g) (π := π) (f := f) (U := U) (t := t) C) s)
    {β : Type} (c : β → V) :
    FormulaIndiscernible (diagramLanguage g π)
      (Set.range (fun x : C => e (replicaPoint C 0 x.val)))
      (fun i k => e (replicaPoint C i (c k))) := by
  let L := diagramLanguage g π
  let := replicaDiagramStructure (g := g) (π := π) (f := f) (U := U) (t := t) C
  intro γ inst i j order x y rows φ
  cases isEmpty_or_nonempty γ with
  | inl empty =>
      let := empty
      rw [Subsingleton.elim x y]
  | inr nonempty =>
    let := nonempty
    let J := Set.range i
    let j₀ (z : J) : γ := z.property.choose
    have hi (z : J) : i (j₀ z) = z.val := z.property.choose_spec
    have hinj {p q : γ} (h : i p = i q) : j p = j q := by
      apply le_antisymm
      · exact le_of_not_gt (fun lt => (lt_irrefl (i p)) (h ▸ (order q p).mpr lt))
      · exact le_of_not_gt (fun lt => (lt_irrefl (i q)) (h ▸ (order p q).mpr lt))
    let k₁ : J ↪o ℕ := OrderEmbedding.subtype _
    let k₂ : J ↪o ℕ := OrderEmbedding.ofStrictMono (j ∘ j₀) (fun a b lt =>
      (order (j₀ a) (j₀ b)).mp (by rw [hi,hi]; exact lt))
    have hk (u : γ) : k₂ ⟨i u,Set.mem_range_self u⟩ = j u := hinj (hi _)
    let aL := replicaLanguageEmbedding (g := g) (π := π) (U := U) (t := t) C k₁ closed
    let aR := replicaLanguageEmbedding (g := g) (π := π) (U := U) (t := t) C k₂ closed
    let Q := Replicas (J := J) C
    let : L.Structure Q := diagramStructure g π (replicaFunctions C f)
      (replicaLabels (g := g) (π := π) C U t) (t ∘ replicaOriginal C)
    have represent (u : γ) : ∃ q : Q, e (aL q) = x u ∧ e (aR q) = y u := by
      let z : J := ⟨i u,Set.mem_range_self u⟩
      rcases rows u with ⟨⟨p,eq⟩,same⟩ | ⟨k,hx,hy⟩
      · refine ⟨replicaPoint C z p.val,?_,?_⟩
        · calc
            e (aL (replicaPoint C z p.val)) = e (replicaPoint C (k₁ z) p.val) :=
              congrArg e (replicaMap_point C k₁ z p.val)
            _ = x u := (congrArg e (replicaPoint_base C _ 0 p.property)).trans eq
        · calc
            e (aR (replicaPoint C z p.val)) = e (replicaPoint C (k₂ z) p.val) :=
              congrArg e (replicaMap_point C k₂ z p.val)
            _ = y u := (congrArg e (replicaPoint_base C _ 0 p.property)).trans (eq.trans same.symm)
      · refine ⟨replicaPoint C z (c k),?_,?_⟩
        · exact (congrArg e (replicaMap_point C k₁ z (c k))).trans hx.symm
        · refine (congrArg e (replicaMap_point C k₂ z (c k))).trans ?_
          rw [show k₂ z = j u from hk u]
          exact hy.symm
    choose q hq using represent
    have lx : ⇑(e.comp aL) ∘ q = x := funext (fun u => (hq u).1)
    have ry : ⇑(e.comp aR) ∘ q = y := funext (fun u => (hq u).2)
    obtain ⟨θ,qf,iffφ⟩ := qe γ 0 φ
    have eqL := embedding_realize_qf (e.comp aL) qf q (default : Fin 0 → Q)
    have eqR := embedding_realize_qf (e.comp aR) qf q (default : Fin 0 → Q)
    rw [lx,show ⇑(e.comp aL) ∘ (default : Fin 0 → Q) = (default : Fin 0 → W)
      from Subsingleton.elim _ _] at eqL
    rw [ry,show ⇑(e.comp aR) ∘ (default : Fin 0 → Q) = (default : Fin 0 → W)
      from Subsingleton.elim _ _] at eqR
    exact (iffφ W x default).symm.trans (eqL.trans (eqR.symm.trans (iffφ W y default)))

end CompactLascar
