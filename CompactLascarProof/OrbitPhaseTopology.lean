module

public import CompactLascarProof.PhaseTypeTests
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

@[expose] public section


/-! The orbit-type presentation of the quotient by the phase kernel.
If the orbit types form a closed subset of the Stone space, the
first isomorphism theorem is a topological group isomorphism. -/
noncomputable section
open scoped Classical FirstOrder Topology
open FirstOrder Language Set TopologicalSpace Topology
namespace CompactLascar

variable {G I V : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LinearOrder V] [Nonempty V]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {f : Functions V} {U : Many V H} {t : V → G}
variable [CompactSpace (Y g π)] [TotallyDisconnectedSpace (Y g π)]

abbrev PhaseOrbit (g : FamilyNets M H) (π : Maps G H)
    (f : Functions V) (U : Many V H) (t : V → G) (S : Set V) :=
  Set.range (orbitType (g := g) (π := π) (f := f) (U := U) (t := t) S)

def orbitCode (m : Diagram g π whole f U t) (S : Set V) (a : S)
    (p : PhaseOrbit g π f U t S) : Y g π :=
  ⟨code U t a.val (p.property.choose • a.val),m.belongs trivial trivial⟩

omit [IsTopologicalGroup G] in
theorem orbitCode_continuous (m : Diagram g π whole f U t) (S : Set V) (a : S) :
    Continuous (orbitCode m S a) := by
  apply typeCode_continuous
  intro C hc
  let c : Marker g π := ⟨C,hc⟩
  refine ⟨Formula.equivSentence (markerAtParameter S a c),fun p => ?_⟩
  have tag := orbitType_marker S a c p.property.choose
  rw [p.property.choose_spec] at tag
  exact (holds_at c (m.belongs trivial trivial)).symm.trans tag.symm

def orbitKernelQuotient (m : Diagram g π whole f U t) (S : Set V) (a : S)
    (p : PhaseOrbit g π f U t S) : diagramAutos (g := g) (π := π) f U t ⧸ (diagramTranslation m a.val).ker :=
  QuotientGroup.mk p.property.choose

omit [IsTopologicalGroup G] in
theorem orbitKernelQuotient_surjective (m : Diagram g π whole f U t) (S : Set V) (a : S)
    (onto : Function.Surjective (diagramTranslation m a.val)) :
    Function.Surjective (orbitKernelQuotient m S a) := by
  intro q
  obtain ⟨σ,rfl⟩ := QuotientGroup.mk_surjective q
  let p : PhaseOrbit g π f U t S := ⟨orbitType S σ,Set.mem_range_self σ⟩
  refine ⟨p,?_⟩
  apply (QuotientGroup.quotientKerEquivOfSurjective (diagramTranslation m a.val) onto).injective
  change t (p.property.choose • a.val) * (t a.val)⁻¹ = t (σ • a.val) * (t a.val)⁻¹
  have eq := congrArg Prod.snd (orbitType_same_code m S a p.property.choose σ p.property.choose_spec)
  change (t a.val)⁻¹ * t (p.property.choose • a.val) = (t a.val)⁻¹ * t (σ • a.val) at eq
  rw [mul_left_cancel eq]

abbrev orbitQuotientTopology (m : Diagram g π whole f U t) (S : Set V) (a : S) :
    TopologicalSpace (diagramAutos (g := g) (π := π) f U t ⧸ (diagramTranslation m a.val).ker) :=
  TopologicalSpace.coinduced (orbitKernelQuotient m S a) inferInstance

def orbitQuotientContinuousMulEquiv (m : Diagram g π whole f U t) (S : Set V) (a : S)
    (onto : Function.Surjective (diagramTranslation m a.val))
    (closed : IsClosed (PhaseOrbit g π f U t S)) :
    letI := orbitQuotientTopology m S a
    (diagramAutos (g := g) (π := π) f U t ⧸ (diagramTranslation m a.val).ker) ≃ₜ* G := by
  letI := orbitQuotientTopology m S a
  let : CompactSpace ((parameterTheory (g := g) (π := π) f U t S).CompleteType S) :=
    completeType_compactSpace
  letI : CompactSpace (PhaseOrbit g π f U t S) := isCompact_iff_compactSpace.mp closed.isCompact
  let q := orbitKernelQuotient m S a
  have surj := orbitKernelQuotient_surjective m S a onto
  have hq : IsQuotientMap q := ⟨⟨rfl⟩,surj⟩
  letI := surj.compactSpace hq.continuous
  let hom := QuotientGroup.quotientKerEquivOfSurjective (diagramTranslation m a.val) onto
  have proj : Continuous fun p : PhaseOrbit g π f U t S => (orbitCode m S a p).val.2 :=
    (continuous_snd.comp continuous_subtype_val).comp (orbitCode_continuous m S a)
  have cm : Continuous (hom ∘ q) := by
    have eq : hom ∘ q = fun p : PhaseOrbit g π f U t S =>
        t a.val * (orbitCode m S a p).val.2 * (t a.val)⁻¹ := by
      funext p
      change t (p.property.choose • a.val) * (t a.val)⁻¹ =
        t a.val * ((t a.val)⁻¹ * t (p.property.choose • a.val)) * (t a.val)⁻¹
      simp
    rw [eq]
    exact (continuous_const.mul proj).mul continuous_const
  let home := (hq.continuous_iff.mpr cm).homeoOfEquivCompactToT2
  exact { hom with continuous_toFun := home.continuous_toFun, continuous_invFun := home.continuous_invFun }

end CompactLascar
