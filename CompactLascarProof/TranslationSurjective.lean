module

public import CompactLascarProof.DiagramAutomorphisms
public import CompactLascarProof.CentralDiagram

@[expose] public section


/-! A two-point central diagram realizes a prescribed phase for a
vertex whose unary functions are all the identity. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

variable {G I V : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [TopologicalSpace G] [T2Space G] [LinearOrder V]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable [CompactSpace (Y g π)] [TotallyDisconnectedSpace (Y g π)]
variable {f : Functions V} {U : Many V H} {t : V → G}

def singletonClosed (f : Functions V) (a : V) : Prop := ∀ n k, f n k a = a

theorem diagramTranslation_surjective (m : Diagram g π whole f U t)
    (a : V)
    (extend : ∀ (u : Bool → G) (A : Many Bool H),
      u false = t a →
      Diagram g π whole (fun _ _ x => x) A u →
      ∃ e : @Language.Embedding (diagramLanguage g π) Bool V
        (diagramStructure g π (fun _ _ x => x) A u) (diagramStructure g π f U t),
        e false = a)
    (hom : ∀ b, singletonClosed f b →
      ∃ σ : diagramAutos (g := g) (π := π) f U t, σ • a = b) :
    Function.Surjective (diagramTranslation m a) := by
  apply translation_surjective
  intro q
  let u (x : Bool) := if x then q else t a
  let A : Many Bool H := fun i => (g i).center (coord π u i)
  have cm : Diagram g π whole (fun _ _ (x : Bool) => x) A u := central_diagram u
  obtain ⟨e,ea⟩ := extend u A rfl cm
  let := diagramStructure g π (fun _ _ (x : Bool) => x) A u
  let := diagramStructure g π f U t
  have fix : singletonClosed f (e true) := by
    intro n k
    exact (e.map_fun' (n := 1) (show (diagramLanguage g π).Functions 1 from ⟨n,k⟩)
      (fun _ => true)).symm
  have hphase := congrArg Prod.snd (diagramEmbedding_preservesCode cm m e false true)
  change (t (e false))⁻¹ * t (e true) = (t a)⁻¹ * q at hphase
  rw [ea] at hphase
  have target : t (e true) = q := mul_left_cancel hphase
  obtain ⟨σ,hσ⟩ := hom (e true) fix
  exact ⟨σ,(congrArg t hσ).trans target⟩

end CompactLascar
