module

public import CompactLascarProof.OrbitAvoidance
public import CompactLascarProof.DiagramAutomorphisms
public import CompactLascarProof.BoundedOrbits
public import CompactLascarProof.FiniteTypeRealization
public import CompactLascarProof.RequestModelSaturation

@[expose] public section


/-! A type-definable orbit of a small real tuple in a saturated model
can avoid a small collection of forbidden term values outside the
bounded orbits of its stabilizer group. -/
noncomputable section
open scoped Classical FirstOrder
open Set FirstOrder Language
namespace CompactLascar

universe l
variable {L : Language.{0,l}} {V : Type (l+1)} [L.Structure V] [Nonempty V]
variable {P J : Type (l+1)} {a : P → V} {A : Set V}
variable {H : Subgroup (languageAutomorphisms L V)}

def termAvoidanceClause (A : Set V) (t : L.Term P) (b : A) : L[[A]].Formula P :=
  ((L.lhomWithConstants A).onTerm t |>.equal ((L.con b).term)).not

omit [Nonempty V] in
theorem realize_termAvoidanceClause (t : L.Term P) (b : A) (x : P → V) :
    (termAvoidanceClause A t b).Realize x ↔ t.realize x ≠ b.val := by
  rw [termAvoidanceClause,Formula.realize_not,Formula.realize_equal,
    LHom.realize_onTerm,Term.realize_constants]
  rfl

set_option maxHeartbeats 1500000 in
theorem exists_typeOrbit_avoids
    (sat : TupleSaturated L V requestCardinal.{l}) (smallA : Cardinal.mk A < requestCardinal.{l})
    (smallP : Cardinal.mk P < requestCardinal.{l}) (type : Set (L[[A]].Formula P))
    (describes : ∀ b : P → V, (∀ φ ∈ type, (φ : L[[A]].Formula P).Realize b) ↔
      ∃ σ : H, b = fun i => σ.val • a i)
    (terms : J → L.Term P) (targets : J → A)
    (outside : ∀ i, ¬ Small.{l} (MulAction.orbit H (targets i).val)) :
    ∃ σ : H, ∀ i, σ.val • (terms i).realize a ≠ (targets i).val := by
  let avoid (i : J) : L[[A]].Formula P := termAvoidanceClause A (terms i) (targets i)
  let r : TupleTypeRequest L V P :=
    { parameters := A
      formulas := type ∪ Set.range avoid
      finite := by
        intro s hs
        let t := s.filter (· ∈ Set.range avoid)
        let ix (φ : t) : J := (Finset.mem_filter.mp φ.property).2.choose
        let is := Finset.univ.image ix
        let active := is.filter fun i => (targets i).val ∈ MulAction.orbit H ((terms i).realize a)
        have infinite (i : J) (hi : i ∈ active) :
            Infinite (MulAction.orbit H ((terms i).realize a)) := by
          have eq : MulAction.orbit H ((terms i).realize a) =
              MulAction.orbit H (targets i).val :=
            (MulAction.orbit_eq_iff.mpr (Finset.mem_filter.mp hi).2).symm
          rw [eq]
          by_contra! finite
          obtain ⟨g,inj⟩ := exists_injective_nat (MulAction.orbit H (targets i).val)
          exact outside i (small_of_injective inj)
        obtain ⟨σ,avoids⟩ := exists_smul_ne_of_infinite_orbit active
          (fun i => (terms i).realize a) (fun i => (targets i).val) infinite
        let b : P → V := fun i => σ.val • a i
        have hb := (describes b).mpr ⟨σ,rfl⟩
        refine ⟨b,fun φ hφ => ?_⟩
        rcases hs hφ with h | h
        · exact hb φ h
        · let p : t := ⟨φ,Finset.mem_filter.mpr ⟨hφ,h⟩⟩
          have eq : avoid (ix p) = φ := (Finset.mem_filter.mp p.property).2.choose_spec
          rw [← eq,realize_termAvoidanceClause]
          let auto := languageAutomorphismEquiv L V σ.val
          have termEq : (terms (ix p)).realize b = σ.val • (terms (ix p)).realize a := by
            have eqb : b = auto ∘ a := funext (fun i =>
              (languageAutomorphismEquiv_apply L V σ.val (a i)).symm)
            rw [eqb,HomClass.realize_term]
            exact languageAutomorphismEquiv_apply L V σ.val _
          rw [termEq]
          intro e
          have target : (targets (ix p)).val ∈ MulAction.orbit H ((terms (ix p)).realize a) :=
            ⟨σ,e⟩
          exact avoids (ix p) (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,target⟩) e }
  let e := ultrapowerDiagonal (V := V) (L := L) (requestFilter L V P)
  obtain ⟨b,hb⟩ := realize_in_requestUltrapower.{l+1,l,0} L V P r
  obtain ⟨c,hc⟩ := sat _ e A smallA P smallP b
  have passes (φ : L[[A]].Formula P) (hφ : φ ∈ r.formulas) : φ.Realize c :=
    (hc φ).mpr (hb φ hφ)
  obtain ⟨σ,eq⟩ := (describes c).mp (fun φ hφ => passes φ (.inl hφ))
  refine ⟨σ,fun i => ?_⟩
  have hc' := (realize_termAvoidanceClause (terms i) (targets i) c).mp
    (passes (avoid i) (.inr (Set.mem_range_self i)))
  let auto := languageAutomorphismEquiv L V σ.val
  have eqc : c = auto ∘ a := eq.trans (funext fun i =>
    (languageAutomorphismEquiv_apply L V σ.val (a i)).symm)
  rwa [eqc,HomClass.realize_term,languageAutomorphismEquiv_apply] at hc'

end CompactLascar
