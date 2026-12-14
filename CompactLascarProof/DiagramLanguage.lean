module

public import CompactLascarProof.CompactLascar
public import Mathlib.ModelTheory.Basic
public import Mathlib.Topology.Separation.Profinite

@[expose] public section


/-! The one-sorted first-order language of the simultaneous diagrams. -/
noncomputable section
open FirstOrder Topology
namespace CompactLascar

variable {M : Mesh} {G I : Type*} {H : I → Type*}
variable [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]

abbrev LabelSymbol (g : FamilyNets M H) :=
  Σ i : I, Σ n : ℕ, {h : H i // h ∈ (g i).alphabet n}

def DiagramFunction : ℕ → Type
  | 1 => Σ n : ℕ, Fin n
  | _ => Empty

def DiagramRelation (g : FamilyNets M H) (π : Maps G H) : ℕ → Type _
  | 2 => LabelSymbol g ⊕ Marker g π
  | _ => PEmpty

def diagramLanguage (g : FamilyNets M H) (π : Maps G H) : Language :=
  ⟨DiagramFunction, DiagramRelation g π⟩

@[instance_reducible]
def diagramStructure {V : Type*} (g : FamilyNets M H) (π : Maps G H)
    (f : Functions V) (U : Many V H) (t : V → G) : (diagramLanguage g π).Structure V where
  funMap := fun {n} => match n with
    | 0 => fun s _ => Empty.elim s
    | 1 => fun s a => f s.1 s.2 (a 0)
    | _+2 => fun s _ => Empty.elim s
  RelMap := fun {n} => match n with
    | 0 => fun s _ => PEmpty.elim s
    | 1 => fun s _ => PEmpty.elim s
    | 2 => fun r a => match r with
      | .inl s => U s.1 s.2.1 (a 0) (a 1) = s.2.2.val
      | .inr c => Holds c (code U t (a 0) (a 1))
    | _+3 => fun s _ => PEmpty.elim s

variable {V : Type*} {g : FamilyNets M H} {π : Maps G H}
variable {f : Functions V} {U : Many V H} {t : V → G}

theorem diagram_label_partition [LinearOrder V] (m : Diagram g π whole f U t)
    (i : I) (n : ℕ) (a : Fin 2 → V) :
    ∃! h : {h : H i // h ∈ (g i).alphabet n},
      (diagramStructure g π f U t).RelMap (n := 2) (Sum.inl ⟨i, n, h⟩) a := by
  refine ⟨⟨U i n (a 0) (a 1), m.mem i n _ _ trivial trivial⟩, rfl, ?_⟩
  intro h hh
  exact Subtype.ext (Eq.symm hh)

theorem diagram_marker_semantics [LinearOrder V] (m : Diagram g π whole f U t)
    (c : Marker g π) (a : Fin 2 → V) :
    (diagramStructure g π f U t).RelMap (n := 2) (Sum.inr c) a ↔
      (⟨code U t (a 0) (a 1), m.belongs trivial trivial⟩ : Y g π) ∈ c.val :=
  holds_at c (m.belongs trivial trivial)

/-- A map preserving the unary functions and both parts of every
pair code induces a first-order embedding. -/
def diagramEmbedding {W : Type*} (e : V ↪ W)
    (f' : Functions W) (U' : Many W H) (t' : W → G)
    (hf : ∀ n j x, e (f n j x) = f' n j (e x))
    (hc : ∀ x y, code U' t' (e x) (e y) = code U t x y) :
    @Language.Embedding (diagramLanguage g π) V W (diagramStructure g π f U t)
      (diagramStructure g π f' U' t') := by
  letI := diagramStructure g π f U t
  letI := diagramStructure g π f' U' t'
  exact {
  toEmbedding := e
  map_fun' := fun {n} => match n with
    | 0 => fun s _ => Empty.elim s
    | 1 => fun s a => hf s.1 s.2 (a 0)
    | _+2 => fun s _ => Empty.elim s
  map_rel' := fun {n} => match n with
    | 0 => fun s _ => PEmpty.elim s
    | 1 => fun s _ => PEmpty.elim s
    | 2 => fun r a => match r with
      | .inl s => by
        change (U' s.1 s.2.1 (e (a 0)) (e (a 1)) = s.2.2.val) ↔
          (U s.1 s.2.1 (a 0) (a 1) = s.2.2.val)
        have hlabels : U' s.1 s.2.1 (e (a 0)) (e (a 1)) = U s.1 s.2.1 (a 0) (a 1) :=
          congrArg (fun p : Word H × G => p.1 s.1 s.2.1) (hc (a 0) (a 1))
        rw [hlabels]
      | .inr c => by
        change Holds c (code U' t' (e (a 0)) (e (a 1))) ↔ Holds c (code U t (a 0) (a 1))
        rw [hc]
    | _+3 => fun s _ => PEmpty.elim s
  }

/-- Truth values of the binary clopen predicates recover the entire
pair code in a Hausdorff space with a clopen basis. -/
theorem code_eq_of_markers [T2Space G] [CompactSpace (Y g π)] [TotallyDisconnectedSpace (Y g π)]
    {p q : Word H × G} (hp : p ∈ Y g π) (hq : q ∈ Y g π)
    (h : ∀ c : Marker g π, Holds c p ↔ Holds c q) : p = q := by
  let x : Y g π := ⟨p, hp⟩
  let y : Y g π := ⟨q, hq⟩
  by_contra ne
  have nxy : x ≠ y := fun eq => ne (congrArg Subtype.val eq)
  have hn : ({y}ᶜ : Set (Y g π)) ∈ nhds x :=
    isClosed_singleton.isOpen_compl.mem_nhds (by simpa using nxy)
  obtain ⟨C, ⟨hx, hC⟩, hsub⟩ := (nhds_basis_clopen x).mem_iff.mp hn
  let c : Marker g π := ⟨C, hC⟩
  have hy : y ∈ C := (holds_at c hq).mp ((h c).mp ((holds_at c hp).mpr hx))
  exact (hsub hy) rfl

/-- Conversely, embeddings preserve pair codes on admissible diagrams. -/
theorem diagramEmbedding_preservesCode {W : Type*} [LinearOrder V] [LinearOrder W]
    [T2Space G] [CompactSpace (Y g π)] [TotallyDisconnectedSpace (Y g π)]
    {f' : Functions W} {U' : Many W H} {t' : W → G}
    (m : Diagram g π whole f U t) (m' : Diagram g π whole f' U' t')
    (e : @Language.Embedding (diagramLanguage g π) V W (diagramStructure g π f U t)
      (diagramStructure g π f' U' t')) (x y : V) :
    code U' t' (e x) (e y) = code U t x y := by
  let := diagramStructure g π f U t
  let := diagramStructure g π f' U' t'
  apply code_eq_of_markers (m'.belongs trivial trivial) (m.belongs trivial trivial)
  intro c
  let a (i : Fin 2) := if i = 0 then x else y
  have h := e.map_rel' (n := 2) (Sum.inr c) a
  change Holds c (code U' t' (e (a 0)) (e (a 1))) ↔
    Holds c (code U t (a 0) (a 1)) at h
  simpa [a] using h

end CompactLascar
