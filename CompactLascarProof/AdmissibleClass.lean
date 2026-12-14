module

public import CompactLascarProof.DiagramPullback

@[expose] public section


/-! A first-order structure is admissible when it is presented by
the functions, labels, and phases of an admissible diagram. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder
namespace CompactLascar

variable {M : Mesh} {G I : Type*} {H : I → Type*}
variable [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable (g : FamilyNets M H) (π : Maps G H)

def Admissible (V : Type*) (s : (diagramLanguage g π).Structure V) : Prop :=
  ∃ (ord : LinearOrder V) (f : Functions V) (U : Many V H) (t : V → G),
    (@Diagram V G I H M _ _ _ ord g π whole f U t) ∧ s = diagramStructure g π f U t

variable {g π}

theorem admissible_diagram {V : Type*} [LinearOrder V]
    {f : Functions V} {U : Many V H} {t : V → G}
    (m : Diagram g π whole f U t) : Admissible g π V (diagramStructure g π f U t) :=
  ⟨inferInstance,f,U,t,m,rfl⟩

theorem admissible_of_embedding {V W : Type*}
    {sv : (diagramLanguage g π).Structure V} {sw : (diagramLanguage g π).Structure W}
    (e : @Language.Embedding (diagramLanguage g π) V W sv sw)
    (m : Admissible g π W sw) : Admissible g π V sv := by
  obtain ⟨ord,d,A,o,good,rfl⟩ := m
  let := ord
  let := sv
  let := diagramStructure g π d A o
  let q := e.toEmbedding
  let ordV : LinearOrder V := LinearOrder.lift' q q.injective
  let := ordV
  let f : Functions V := fun n k x =>
    sv.funMap (show (diagramLanguage g π).Functions 1 from ⟨n,k⟩) (fun _ => x)
  let U : Many V H := fun i n x y => A i n (q x) (q y)
  let t : V → G := o ∘ q
  have comm n k x : q (f n k x) = d n k (q x) :=
    e.map_fun' (n := 1) (show (diagramLanguage g π).Functions 1 from ⟨n,k⟩) (fun _ => x)
  have v : Diagram g π whole f U t :=
    good.pull q (fun _ _ => Iff.rfl) (fun _ => trivial) f comm
  refine ⟨ordV,f,U,t,v,?_⟩
  apply Language.Structure.ext
  · funext n s a
    cases n with
    | zero => exact Empty.elim s
    | succ n =>
      cases n with
      | zero =>
        have aa : a = fun _ => a 0 := funext fun k => congrArg a (Fin.eq_zero k)
        conv_lhs => rw [aa]
        rfl
      | succ n => exact Empty.elim s
  · funext n s a
    match n with
    | 0 => exact PEmpty.elim s
    | 1 => exact PEmpty.elim s
    | 2 =>
      change LabelSymbol g ⊕ Marker g π at s
      apply propext
      rcases s with label | c
      · exact (e.map_rel' (n := 2) (.inl label) a).symm
      · exact (e.map_rel' (n := 2) (.inr c) a).symm
    | _+3 => exact PEmpty.elim s

end CompactLascar
