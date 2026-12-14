module

public import CompactLascarProof.OrbitPhaseTopology
public import CompactLascarProof.DiagonalUltrapower
public import CompactLascarProof.SaturatedEmbedding
public import CompactLascarProof.SaturatedPhaseOrbit
public import Mathlib.Topology.ClusterPt

@[expose] public section


/-! A limit of orbit types is realized in an ultrapower by Łoś,
then in the saturated model. Homogeneity puts it in the same orbit. -/
noncomputable section
open scoped Classical FirstOrder Topology
open FirstOrder Language Set Filter
namespace CompactLascar

universe uG uI uH w
variable {G : Type uG} {I : Type uI} {H : I → Type uH} {M : Mesh}
variable [Group G] [TopologicalSpace G] [∀ j, Group (H j)] [∀ j, MetricSpace (H j)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {V : Type (max uG uI uH w)} [Nonempty V]
variable {f : Functions V} {U : Many V H} {t : V → G}

set_option maxHeartbeats 1000000 in
theorem phaseOrbit_isClosed
    {κ : Cardinal.{max uG uI uH w}}
    (sat : @TupleSaturated (diagramLanguage g π) V (diagramStructure g π f U t) κ)
    (hom : @SmallEmbeddingHomogeneous (diagramLanguage g π) V (diagramStructure g π f U t) κ)
    (S : @Language.Substructure (diagramLanguage g π) V (diagramStructure g π f U t))
    (small : Cardinal.mk S < κ) :
    IsClosed (PhaseOrbit g π f U t (S : Set V)) := by
  let L := diagramLanguage g π
  let sV := diagramStructure g π f U t
  let := sV
  let A : Set V := S
  let : L.Structure A := inferInstanceAs (L.Structure S)
  let O := PhaseOrbit g π f U t A
  let T := parameterTheory (g := g) (π := π) f U t A
  apply isClosed_of_closure_subset
  intro p hp
  let J := ↥O
  let sb := (Filter.comap (Subtype.val : J → T.CompleteType A) (𝓝 p))
  let : sb.NeBot := mem_closure_iff_comap_neBot.mp hp
  let F := Ultrafilter.of sb
  have bound : (F : Filter J) ≤ sb := Ultrafilter.of_le sb
  let σ (i : J) : diagramAutos (g := g) (π := π) f U t := i.property.choose
  let x (a : A) (i : J) : V := σ i • a.val
  let e := ultrapowerDiagonal (L := L) (V := V) F
  let W := Ultrapower V F
  let b (a : A) : W := (x a : W)
  obtain ⟨c,agree⟩ := sat W e A small A small b
  have truth (φ : L[[A]].Formula A) : φ.Realize c ↔ ∀ᶠ i in F, φ.Realize (fun a => x a i) :=
    (agree φ).trans (ultrapower_realize_withParameters F A φ x)
  have clause (φ : L[[A]].Formula A) (i : J) :
      φ.Realize (fun a => x a i) ↔ Formula.equivSentence φ ∈ i.val := by
    have h := (Theory.CompleteType.formula_mem_typeOf
      (T := T) (v := fun a : A => x a i) (φ := φ)).symm
    change φ.Realize (fun a => x a i) ↔ Formula.equivSentence φ ∈ orbitType A (σ i) at h
    rw [(i.property.choose_spec : orbitType A (σ i) = i.val)] at h
    exact h
  have real (φ : L[[A]].Formula A) : φ.Realize c ↔ Formula.equivSentence φ ∈ p := by
    let θ := Formula.equivSentence φ
    have cv := CompleteType.isClopen_typesWith (T := T) θ
    have mem : ∀ U : Set (T.CompleteType A), U ∈ 𝓝 p → ∀ᶠ (i : J) in F, i.val ∈ U :=
      fun U h => bound (Filter.preimage_mem_comap h)
    constructor
    · intro hc
      by_contra nope
      have ev := mem (T.typesWith θ)ᶜ (cv.1.isOpen_compl.mem_nhds nope)
      have both := (truth φ).mp hc |>.and ev
      exact (both.exists).elim fun i hi => hi.2 ((clause φ i).mp hi.1)
    · intro yes
      apply (truth φ).mpr
      exact (mem (T.typesWith θ) (cv.2.mem_nhds yes)).mono (fun (i : J) hi => (clause φ i).mpr hi)
  have plain (φ : L.Formula A) (hq : QuantifierFree φ) :
      φ.Realize c ↔ φ.Realize (id : A → A) := by
    have step := truth ((L.lhomWithConstants A).onFormula φ)
    rw [LHom.realize_onFormula] at step
    have step' := step.trans (Filter.eventually_congr (Filter.Eventually.of_forall fun i =>
      (L.lhomWithConstants A).realize_onFormula φ))
    have fix (i : J) : φ.Realize (fun a => x a i) ↔ φ.Realize (id : A → A) := by
      let auto := languageAutomorphismEquiv L V (σ i)
      have h := StrongHomClass.realize_formula auto φ (v := (Subtype.val : A → V))
      change φ.Realize (auto ∘ (Subtype.val : A → V)) ↔ _ at h
      have tEq : (auto ∘ (Subtype.val : A → V)) = (fun a => x a i) :=
        funext fun a => languageAutomorphismEquiv_apply L V (σ i) a.val
      rw [tEq] at h
      have base := embedding_realize_qf S.subtype hq (id : A → A) default
      rw [show ⇑S.subtype ∘ (default : Fin 0 → A) = (default : Fin 0 → V) from
        Subsingleton.elim _ _] at base
      exact h.trans base
    exact step'.trans ((Filter.eventually_congr (Filter.Eventually.of_forall fix)).trans Filter.eventually_const)
  let j : A ↪[L] V := atomicTupleEmbedding c plain
  obtain ⟨τ,hτ⟩ := hom A small S.subtype j
  refine ⟨τ,?_⟩
  have eq : (fun a : A => τ • a.val) = c := funext hτ
  apply SetLike.ext
  intro θ
  let φ := (Formula.equivSentence (L := L[[A]]) (α := A)).symm θ
  have eθ : Formula.equivSentence φ = θ := Equiv.apply_symm_apply _ _
  rw [← eθ]
  change Formula.equivSentence φ ∈ (T.typeOf (fun a : A => τ • a.val)) ↔ _
  rw [Theory.CompleteType.formula_mem_typeOf,eq]
  exact real φ

end CompactLascar
