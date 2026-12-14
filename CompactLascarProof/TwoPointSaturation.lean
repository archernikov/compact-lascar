module

public import CompactLascarProof.AdmissibleCompletionIn
public import CompactLascarProof.SaturatedUniversalExtension
public import CompactLascarProof.ClosedAmalgam
public import CompactLascarProof.TranslationSurjective

@[expose] public section


/-! A saturated admissible companion realizes the two-point diagram
with any prescribed phase over a singleton substructure. -/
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
variable {V : Type (max uG uI uH w)} [LinearOrder V] [Nonempty V]
variable {f : Functions V} {U : Many V H} {t : V → G}

theorem saturated_twoPoint (hc : ∀ j, Continuous (π j))
    (qe : QuantifierElimination.{0,max uG uI uH,max uG uI uH w,0}
      (admissibleCompanionIn.{uG,uI,uH,w} g π))
    (m : Diagram g π whole f U t)
    (a : V) (fixed : singletonClosed f a)
    {κ : Cardinal.{max uG uI uH w}} (large : Cardinal.aleph0 ≤ κ)
    (model : @Theory.Model _ V (diagramStructure g π f U t)
      (admissibleCompanionIn.{uG,uI,uH,w} g π))
    (sat : @TupleSaturated (diagramLanguage g π) V (diagramStructure g π f U t) κ)
    (u : Bool → G) (A : Many Bool H)
    (pair : Diagram g π whole (fun _ _ x => x) A u) :
    ∃ e : @Language.Embedding (diagramLanguage g π) Bool V
      (diagramStructure g π (fun _ _ x => x) A u) (diagramStructure g π f U t), e false = a := by
  let P := ULift.{max uG uI uH w} Bool
  let b : P ↪ Bool := ⟨ULift.down,ULift.down_injective⟩
  let ordP : LinearOrder P := LinearOrder.lift' b b.injective
  let := ordP
  let P_A : Many P H := fun i n x y => A i n (b x) (b y)
  let P_u : P → G := u ∘ b
  let P_f : Functions P := fun _ _ x => x
  have pD : Diagram g π whole P_f P_A P_u :=
    pair.pull b (fun _ _ => Iff.rfl) (fun _ => trivial) P_f (fun _ _ _ => rfl)
  let X (x : P) := x.down = true
  let N := Adjoined (W := V) X
  let ordN : LinearOrder N := WellOrderingRel.isWellOrder.linearOrder
  let := ordN
  have zero (x : {x // old X x}) : x.val = (⟨false⟩ : P) := by
    apply ULift.down_injective
    have h : x.val.down ≠ true := x.property
    cases hb : x.val.down with
    | false => rfl
    | true => exact (h hb).elim
  let e : {x // old X x} ↪ V :=
    ⟨fun _ => a,fun x y _ => Subtype.ext ((zero x).trans (zero y).symm)⟩
  have keep : Keeps X P_f := fun _ _ _ hx => hx
  have fc : ∀ n k (x : {x // old X x}),
      f n k (e x) = e ⟨P_f n k x.val,keep n k x.val x.property⟩ := fun n k _ => fixed n k
  have pc (x y : {x // old X x}) : code P_A P_u x.val y.val = code U t (e x) (e y) := by
    rw [zero x,zero y]
    apply Prod.ext
    · funext i n
      exact ((pair.valid i).norm n |>.1 false trivial).trans
        (((m.valid i).norm n).1 a trivial).symm
    · change (u false)⁻¹ * u false = (t a)⁻¹ * t a
      simp
  obtain ⟨F,C,z,good,fl,fr,cl,cr,overlap⟩ := closed_amalgam (X := X) m pD e keep fc pc
  let l : V ↪ N := targetInclusion X
  let r : P ↪ N := witnessInclusion X e
  let sV := diagramStructure g π f U t
  let sP := diagramStructure g π P_f P_A P_u
  let sN := diagramStructure g π F C z
  let := sV
  let := sP
  let := sN
  let := model
  let : Nonempty N := ⟨l a⟩
  have hm := (admissibleTheory_iff.{uG,uI,uH,w} g π hc N).mpr ⟨ordN,F,C,z,good,rfl⟩
  let bundle : (admissibleTheory.{uG,uI,uH,w} g π).ModelType.{0,max uG uI uH,max uG uI uH w} :=
    {Carrier := N,struc := sN,is_model := hm}
  let j : P ↪[diagramLanguage g π] bundle :=
    diagramEmbedding r F C z (fun n k x => (fr n k x).symm) cr
  let k : V ↪[diagramLanguage g π] bundle :=
    diagramEmbedding l F C z (fun n k x => (fl n k x).symm) cl
  have pairSmall : Cardinal.mk P < κ :=
    (Cardinal.lt_aleph0_of_finite P).trans_le large
  have aSmall : Cardinal.mk ({a} : Set V) < κ :=
    (Cardinal.lt_aleph0_iff_set_finite.mpr (Set.finite_singleton a)).trans_le large
  obtain ⟨j',align⟩ := saturated_universal_extension qe sat bundle k j {a} aSmall pairSmall
  let := diagramStructure g π (fun _ _ (x : Bool) => x) A u
  let i : @Language.Embedding (diagramLanguage g π) Bool P
      (diagramStructure g π (fun _ _ x => x) A u) sP :=
    diagramEmbedding ⟨ULift.up,ULift.up_injective⟩ P_f P_A P_u (fun _ _ _ => rfl) (fun _ _ => rfl)
  refine ⟨j'.comp i,?_⟩
  have h0 : old X (⟨false⟩ : P) := Bool.false_ne_true
  exact align ⟨false⟩ ⟨a,rfl⟩ (witnessMap_old X e ⟨false⟩ h0)

end CompactLascar
