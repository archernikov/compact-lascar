module

public import CompactLascarProof.DiagramPiece
public import CompactLascarProof.DiagramLanguage

@[expose] public section


/-! Restrict a diagram to a function-closed subset using its ordinary
induced first-order structure. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

variable {G I V : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [TopologicalSpace G] [LinearOrder V]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {f : Functions V} {U : Many V H} {t : V → G}

def closedPieceFunctions (D : Set V) (closed : ∀ n k x, x ∈ D → f n k x ∈ D) :
    Functions D :=
  fun n k x => ⟨f n k x.val,closed n k x.val x.property⟩

abbrev closedPieceLabels (D : Set V) (U : Many V H) : Many D H :=
  fun i n x y => U i n x.val y.val

abbrev closedPiecePhases (D : Set V) (t : V → G) : D → G :=
  t ∘ Subtype.val

omit [TopologicalSpace G] in
theorem diagram_closedPiece (m : Diagram g π whole f U t)
    (D : Set V) (closed : ∀ n k x, x ∈ D → f n k x ∈ D) :
    Diagram g π whole (closedPieceFunctions D closed) (closedPieceLabels D U) (closedPiecePhases D t) :=
  m.pull (Function.Embedding.subtype (· ∈ D)) (fun _ _ => Iff.rfl) (fun _ => trivial)
    (closedPieceFunctions D closed) (fun _ _ _ => rfl)

def closedPieceInclusion (D : Set V) (closed : ∀ n k x, x ∈ D → f n k x ∈ D) :
    @Language.Embedding (diagramLanguage g π) D V
      (diagramStructure g π (closedPieceFunctions D closed) (closedPieceLabels D U) (closedPiecePhases D t))
      (diagramStructure g π f U t) :=
  diagramEmbedding (Function.Embedding.subtype (· ∈ D)) f U t (fun _ _ _ => rfl) (fun _ _ => rfl)

end CompactLascar
