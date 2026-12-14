module

public import CompactLascarProof.Statement
public import CompactLascarProof.DiagramLanguage
public import CompactLascarProof.LascarAction

@[expose] public section


/-! Automorphisms of the first-order diagram structure preserve phase
differences, so they act on phases by left translation. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

section Diagrams
variable {G I V : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [TopologicalSpace G] [T2Space G] [LinearOrder V]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable [CompactSpace (Y g π)] [TotallyDisconnectedSpace (Y g π)]
variable {f : Functions V} {U : Many V H} {t : V → G}

abbrev diagramAutos (f : Functions V) (U : Many V H) (t : V → G) :=
  @languageAutomorphisms (diagramLanguage g π) V (diagramStructure g π f U t)

omit [T2Space G] [LinearOrder V] [CompactSpace (Y g π)] [TotallyDisconnectedSpace (Y g π)] in
theorem diagramAutomorphism_fun
    (σ : diagramAutos (g := g) (π := π) f U t) (n : ℕ) (k : Fin n) (x : V) :
    σ • f n k x = f n k (σ • x) := by
  let := diagramStructure g π f U t
  let e := languageAutomorphismEquiv (diagramLanguage g π) V σ
  have hf := e.map_fun (n := 1) (show (diagramLanguage g π).Functions 1 from ⟨n,k⟩) (fun _ => x)
  change e (f n k x) = f n k (e x) at hf
  simpa only [e,languageAutomorphismEquiv_apply] using hf

theorem diagramAutomorphism_label (m : Diagram g π whole f U t)
    (σ : diagramAutos (g := g) (π := π) f U t) (i : I) (n : ℕ) (x y : V) :
    U i n (σ • x) (σ • y) = U i n x y := by
  let := diagramStructure g π f U t
  let e := languageAutomorphismEquiv (diagramLanguage g π) V σ
  have h := congrArg (fun c : Word H × G => c.1 i n)
    (diagramEmbedding_preservesCode m m e.toEmbedding x y)
  change U i n (e x) (e y) = U i n x y at h
  simpa only [e,languageAutomorphismEquiv_apply] using h

theorem diagramAutomorphism_preservesRatio (m : Diagram g π whole f U t)
    (σ : diagramAutos (g := g) (π := π) f U t) (x y : V) :
    (t (σ • x))⁻¹ * t (σ • y) = (t x)⁻¹ * t y := by
  let := diagramStructure g π f U t
  let e := languageAutomorphismEquiv (diagramLanguage g π) V σ
  have same := congrArg Prod.snd (diagramEmbedding_preservesCode m m e.toEmbedding x y)
  change (t (e x))⁻¹ * t (e y) = (t x)⁻¹ * t y at same
  simpa only [e,languageAutomorphismEquiv_apply] using same

def diagramTranslation (m : Diagram g π whole f U t) (a : V) :
    diagramAutos (g := g) (π := π) f U t →* G :=
  translation t a (diagramAutomorphism_preservesRatio m)

end Diagrams
end CompactLascar
