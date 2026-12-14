module

public import CompactLascarProof.SmallTupleHomogeneity
public import CompactLascarProof.ReplicaIndiscernibility
public import CompactLascarProof.RealNondividing
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup

@[expose] public section


/-! In the request monster every real element with bounded orbit
over a small real set lies in its generated substructure. -/
noncomputable section
open scoped Classical FirstOrder
open Set FirstOrder Language
namespace CompactLascar

universe uG uI uH w
variable {G : Type uG} {I : Type uI} {H : I → Type uH} {M : Mesh}
variable [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
variable [∀ j, Group (H j)] [∀ j, MetricSpace (H j)]
variable [∀ j, IsIsometricSMul (H j) (H j)] [∀ j, IsIsometricSMul (H j)ᵐᵒᵖ (H j)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {V : Type (max uG uI uH w+1)} [LinearOrder V] [Nonempty V]
variable {f : Functions V} {U : Many V H} {t : V → G}

set_option maxHeartbeats 1500000 in
theorem bounded_real_generated
    (hc : ∀ i, Continuous (π i))
    (qe : QuantifierElimination.{0,max uG uI uH,max uG uI uH w+1,0}
      (admissibleCompanionIn.{uG,uI,uH,max uG uI uH w+1} g π))
    (m : Diagram g π whole f U t)
    (model : @Theory.Model _ V (diagramStructure g π f U t)
      (admissibleCompanionIn.{uG,uI,uH,max uG uI uH w+1} g π))
    (sat : @TupleSaturated (diagramLanguage g π) V (diagramStructure g π f U t)
      requestCardinal.{max uG uI uH w})
    (card : Cardinal.mk V = requestCardinal.{max uG uI uH w})
    (A : Set V) (sa : Small.{max uG uI uH w} A) {x : V}
    (hx : letI := diagramStructure g π f U t
      Small.{max uG uI uH w}
        (MulAction.orbit (fixingSubgroup (languageAutomorphisms (diagramLanguage g π) V) A) x)) :
    GeneratedBy f (Subtype.val : A → V) x := by
  let L := diagramLanguage g π
  let T := admissibleTheory.{uG,uI,uH,max uG uI uH w+1} g π
  let := diagramStructure g π f U t
  let := model
  by_contra no
  let D : Set V := {z | GeneratedBy f (Subtype.val : A → V) z}
  have cls : ∀ n k (z : D), f n k z.val ∈ D := fun n k z => .apply z.property n k
  let N := Replicas (J := ℕ) D
  let ord := replicaOrder (J := ℕ) D
  let F := replicaFunctions (J := ℕ) D f
  let Q := replicaLabels (J := ℕ) (g := g) (π := π) D U t
  let o := t ∘ replicaOriginal (J := ℕ) D
  let sn := replicaDiagramStructure.{uG,uI,uH,max uG uI uH w+1} (g := g) (π := π) (f := f) (U := U) (t := t) D
  let := sn
  let r (i : ℕ) := replicaDiagramEmbedding.{uG,uI,uH,max uG uI uH w+1} (g := g) (π := π) (U := U) (t := t) D i cls
  let : Nonempty N := ⟨r 0 x⟩
  have ngood : @Diagram N G I H M _ _ _ ord g π whole F Q o := diagram_replicas D m cls
  have mn : N ⊨ T := (admissibleTheory_iff.{uG,uI,uH,max uG uI uH w+1} g π hc N).mpr
    ⟨ord,F,Q,o,ngood,rfl⟩
  let N₀ : T.ModelType.{0,max uG uI uH,max uG uI uH w+1} := {Carrier := N,is_model := mn}
  obtain ⟨W,⟨l⟩⟩ := model_embeds_ec_axioms.{0,max uG uI uH,max uG uI uH w+1} N₀
  let e : V ↪ₑ[L] W := elementary_of_quantifierElimination qe (l.comp (r 0))
  let j : V ↪ₑ[L] W := elementary_of_quantifierElimination qe (l.comp (r 1))
  have agree (y : A) : j y.val = e y.val := by
    have hD : y.val ∈ D := show GeneratedBy f (Subtype.val : A → V) y.val from .parameter y
    exact congrArg l (replicaPoint_base D 1 0 hD)
  let H := fixingSubgroup (languageAutomorphisms L V) A
  let B := A ∪ MulAction.orbit H x
  let : Small.{max uG uI uH w} A := sa
  let : Small.{max uG uI uH w} (MulAction.orbit H x) := hx
  have sizeB : Cardinal.mk B < requestCardinal.{max uG uI uH w} :=
    ElementaryGraph.small_card_lt (inferInstance : Small.{max uG uI uH w} B)
  let P := A ⊕ PUnit
  let : Small.{max uG uI uH w} P := inferInstance
  let a : P → V := Sum.elim Subtype.val (fun _ => x)
  obtain ⟨b,types⟩ := sat W e B sizeB P (ElementaryGraph.small_card_lt ‹Small.{max uG uI uH w} P›)
    (j ∘ a)
  let inc := L.lhomWithConstants B
  have matchTypes (φ : L.Formula P) : φ.Realize a ↔ φ.Realize b := by
    have h := types (inc.onFormula φ)
    rw [inc.realize_onFormula,inc.realize_onFormula] at h
    exact ((j.map_formula φ a).symm.trans h.symm)
  obtain ⟨σ,eqσ⟩ := smallTupleHomogeneous_of_requestCardinal.{0,max uG uI uH,w}
    sat card (inferInstance : Small.{max uG uI uH w} P) a b matchTypes
  have fix (y : V) (hy : y ∈ A) : σ • y = y := by
    let q : A := ⟨y,hy⟩
    let p : P := .inl q
    let y' : B := ⟨y,.inl hy⟩
    let φ : L[[B]].Formula P := (Term.var p).equal ((L.con y').term)
    have link := types φ
    rw [Formula.realize_equal,Term.realize_var,Term.realize_constants,
      Formula.realize_equal,Term.realize_var,Term.realize_constants] at link
    exact (eqσ p).trans (link.mpr (agree q))
  let σ' : H := ⟨σ,(mem_fixingSubgroup_iff _).mpr fix⟩
  let p : P := .inr PUnit.unit
  let z : B := ⟨σ • x,.inr ⟨σ',rfl⟩⟩
  let φ : L[[B]].Formula P := (Term.var p).equal ((L.con z).term)
  have link := types φ
  rw [Formula.realize_equal,Term.realize_var,Term.realize_constants,
    Formula.realize_equal,Term.realize_var,Term.realize_constants] at link
  have eq : j x = e z.val := link.mp (eqσ p).symm
  have er : replicaPoint D 1 x = replicaPoint D 0 z.val := l.injective eq
  have fn := congrArg (replicaOriginal D) er
  rw [replicaOriginal_point,replicaOriginal_point] at fn
  rw [← fn] at er
  exact replicaPoint_ne D 1 0 (by decide) no er

end CompactLascar
