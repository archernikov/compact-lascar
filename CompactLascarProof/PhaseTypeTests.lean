module

public import CompactLascarProof.DiagramAutomorphisms
public import CompactLascarProof.TypeCodeTopology

@[expose] public section


/-! The pair code of a base point and its image is read from the
complete type of the image of an enumerated parameter set. -/
noncomputable section
open scoped Classical FirstOrder Topology
open FirstOrder Language
namespace CompactLascar

variable {G I V : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [TopologicalSpace G] [T2Space G] [LinearOrder V] [Nonempty V]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {f : Functions V} {U : Many V H} {t : V → G}
variable [CompactSpace (Y g π)] [TotallyDisconnectedSpace (Y g π)]

abbrev parameterTheory
    (f : Functions V) (U : Many V H) (t : V → G) (S : Set V) :
    ((diagramLanguage g π)[[S]]).Theory :=
  letI := diagramStructure g π f U t
  ((diagramLanguage g π)[[S]]).completeTheory V

def orbitType (S : Set V) (σ : diagramAutos (g := g) (π := π) f U t) :
    (parameterTheory (g := g) (π := π) f U t S).CompleteType S :=
  letI := diagramStructure g π f U t
  (parameterTheory (g := g) (π := π) f U t S).typeOf (fun x : S => σ • x.val)

def markerAtParameter (S : Set V) (a : S) (c : Marker g π) :
    ((diagramLanguage g π)[[S]]).Formula S :=
  let L := diagramLanguage g π
  Relations.formula₂ (L := L[[S]]) (Sum.inl (Sum.inr c)) ((L.con a).term) (Term.var a)

omit [T2Space G] [LinearOrder V] [CompactSpace (Y g π)] [TotallyDisconnectedSpace (Y g π)] in
theorem orbitType_marker (S : Set V) (a : S) (c : Marker g π)
    (σ : diagramAutos (g := g) (π := π) f U t) :
    Formula.equivSentence (markerAtParameter S a c) ∈ orbitType S σ ↔
      Holds c (code U t a.val (σ • a.val)) := by
  let := diagramStructure g π f U t
  change Formula.equivSentence (markerAtParameter S a c) ∈
    (parameterTheory (g := g) (π := π) f U t S).typeOf (fun x : S => σ • x.val) ↔ _
  rw [Theory.CompleteType.formula_mem_typeOf]
  rfl

theorem orbitType_same_code (m : Diagram g π whole f U t) (S : Set V) (a : S)
    (σ τ : diagramAutos (g := g) (π := π) f U t) (eq : orbitType S σ = orbitType S τ) :
    code U t a.val (σ • a.val) = code U t a.val (τ • a.val) := by
  apply code_eq_of_markers (m.belongs trivial trivial) (m.belongs trivial trivial)
  intro c
  rw [← orbitType_marker S a c σ,← orbitType_marker S a c τ,eq]

end CompactLascar
