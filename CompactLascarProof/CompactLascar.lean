module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Separation.Profinite
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Order.Zorn

@[expose] public section


/-!
# Finite extension for compact groups as Lascar groups of simple theories

This file verifies the combinatorial and metric argument of Section 2
and the simultaneous finite extension argument of Lemma 5.1. The two
principal theorems are CompactLascar.lemma_2_3 and CompactLascar.lemma_5_1.
The latter is a theorem about labeled diagrams. It takes as input
continuous homomorphisms with totally disconnected common kernel and
open finite product projections.

The file also verifies the topological part of Lemma 3.1. The theorem
CompactLascar.family_from_claim gives the hypotheses for lemma_5_1
by selecting a subfamily from a pool of candidate homomorphisms as in
the matrix quotient claim. This uses the predicate Detects, stated
explicitly near the end, and openness of the identity components of
the target groups. The proof of the matrix quotient claim by Peter–Weyl
and Lie theory, the cardinal bound, first-order syntax and the subsequent
model-theoretic arguments are not formalized here.

Checked with Lean 4.34.0-rc2 and mathlib e37d88a26f3791ed5a93daa1f949af1021b8d103.
To check in the corresponding mathlib environment, run
  lake env lean -DwarningAsError=true CompactLascar.lean

## Conventions and correspondence with the manuscript

* A diagram lives on a finite type V, with a linear order only for listing
  each unordered double edge once. A set X marks the new vertices. The
  points of the old diagram have predicate old X. Maps on subsets are
  represented by maps on V with arbitrary ignored values off the subset.
* Legal uses a separate predicate Y for membership in the source set of
  the pattern. Connected uses the equivalent condition that a coloring
  of the edges that is constant at each source must be constant. This is
  equivalent because the sources of each double edge have the same
  incident color, and a single edge attaches at just one source.
* Data.Good is the recursion in Definition 1.4. Data.join is Lemma 2.2.
  Data.one_level verifies all tests at the level of the change. Rule,
  Valid, Cut and Choice assemble these tests into diagrams at all levels.
  In Valid, approximation by 4 times the level radius is used in place
  of the convergence condition, as in Section 1. Valid.converges and
  of_convergence prove the equivalence.
* H is any group with a bi-invariant metric. Compactness of H is used
  in nets_exist. InAlphabet asserts that labels use the supplied nets.
  Splice specifies exactly what is required of the unary functions.
  Radii encodes the three assumptions on the sequence of scales.
  The parameter l in Mesh records the bound on the number of edges.
  It does not occur in the tests for admissibility.
* For the simultaneous construction, Maps G H is a family of group
  homomorphisms. Y uses the equivalent realization of the alphabet
  product as a subspace of a product of metric groups. compact_Y and
  disconnected_Y verify the topological hypotheses for clopen coding.
  Marker is the type of clopen subsets, and force and preserve prove the
  two finite control assertions in Lemma 4.2.
* Diagram uses the same unary functions in all coordinates. In
  lemma_5_1, a Prefix consists of all unary functions through a given
  level, all labels in finitely many coordinates through that level,
  and any finite list of clopen predicates. Every finite sublanguage
  is contained in such a finite family. Extends requires actual
  equality of the functions and of the entire pair codes on old points.
* The proof of maximal_cover uses compactness by intersecting the
  closed sets of simultaneous lifts along a chain. In select_quotients
  the identity component of the common kernel would allow a larger
  family if that component were nontrivial.
-/

set_option autoImplicit false

/-! Fix the cut into new vertices X and old vertices ¬X. Each edge is
listed once, with a new endpoint first. A second new endpoint gives a
double edge and a second old endpoint a single edge. Thus the boundary
of every subpattern is just the old part of its support. We list a double
edge just once, using the auxiliary linear order of the vertices. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V : Type*}
abbrev Edges (V : Type*) := Finset (V × V)

def OnEdge (e : V × V) (i : V) := i = e.1 ∨ i = e.2
def Vertex (P : Edges V) (i : V) := ∃ e ∈ P, OnEdge e i
def Source (X : V → Prop) (P : Edges V) (i : V) := X i ∧ Vertex P i
def Boundary (X : V → Prop) (P : Edges V) (i : V) := ¬X i ∧ Vertex P i
def Touch (X : V → Prop) (e f : V × V) :=
  ∃ i, X i ∧ OnEdge e i ∧ OnEdge f i

/-- Any two-coloring of the edges constant at each common source
is constant on a connected pattern. -/
def Connected (X : V → Prop) (P : Edges V) :=
  P.Nonempty ∧ ∀ c : V × V → Prop,
    (∀ e ∈ P, ∀ f ∈ P, Touch X e f → (c e ↔ c f)) →
    ∀ e ∈ P, ∀ f ∈ P, (c e ↔ c f)

def Piece (X : V → Prop) (C P : Edges V) :=
  C ⊆ P ∧ Connected X C ∧
  ∀ D : Edges V, D ⊆ P → Connected X D → C ⊆ D → D ⊆ C

variable {X : V → Prop} {C D E P Q : Edges V} {e : V × V} {i : V}

theorem Vertex.incl (h : Vertex C i) (s : C ⊆ P) : Vertex P i := by
  obtain ⟨a, ha, he⟩ := h
  exact ⟨a,s ha,he⟩

theorem Source.incl (h : Source X C i) (s : C ⊆ P) : Source X P i :=
  ⟨h.1,h.2.incl s⟩

theorem Boundary.incl (h : Boundary X C i) (s : C ⊆ P) : Boundary X P i :=
  ⟨h.1,h.2.incl s⟩

theorem fst_mem (h : e ∈ P) : Vertex P e.1 := ⟨e,h,Or.inl rfl⟩
theorem snd_mem (h : e ∈ P) : Vertex P e.2 := ⟨e,h,Or.inr rfl⟩

theorem conn_one (X : V → Prop) (e : V × V) :
    Connected X ({e} : Edges V) := by
  refine ⟨Finset.singleton_nonempty e, ?_⟩
  intro c _ a ha b hb
  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]

theorem Connected.join (h : Connected X C) (k : Connected X D)
    (si : Source X C i) (ti : Source X D i) : Connected X (C ∪ D) := by
  obtain ⟨hi,e,he,ie⟩ := si
  obtain ⟨_,f,hf,if'⟩ := ti
  have l : C ⊆ C ∪ D := Finset.subset_union_left
  have r : D ⊆ C ∪ D := Finset.subset_union_right
  refine ⟨⟨e,l he⟩, ?_⟩
  intro c hc
  have bridge := hc e (l he) f (r hf) ⟨i,hi,ie,if'⟩
  have aux (a) (ha : a ∈ C ∪ D) : c a ↔ c e := by
    rcases Finset.mem_union.mp ha with ha|ha
    · exact h.2 c (fun x hx y hy => hc x (l hx) y (l hy)) a ha e he
    · exact (k.2 c (fun x hx y hy => hc x (r hx) y (r hy)) a ha f hf).trans bridge.symm
  exact fun a ha b hb => (aux a ha).trans (aux b hb).symm

theorem Piece.unique (a : Piece X C P) (b : Piece X D P)
    (hc : Source X C i) (hd : Source X D i) : C = D := by
  have h := a.2.1.join b.2.1 hc hd
  have s := Finset.union_subset a.1 b.1
  exact Finset.Subset.antisymm
    (Finset.Subset.trans Finset.subset_union_left (b.2.2 _ s h Finset.subset_union_right))
    (Finset.Subset.trans Finset.subset_union_right (a.2.2 _ s h Finset.subset_union_left))

theorem grow_piece (h : Connected X Q) (s : Q ⊆ P) :
    ∃ C, Piece X C P ∧ Q ⊆ C := by
  let T := P.powerset.filter fun C => Connected X C ∧ Q ⊆ C
  have hQ : Q ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr s, h, Finset.Subset.refl Q⟩
  obtain ⟨C,hC,hmax⟩ := Finset.exists_max_image T Finset.card ⟨Q,hQ⟩
  obtain ⟨sC,cC,qC⟩ := Finset.mem_filter.mp hC
  refine ⟨C, ⟨Finset.mem_powerset.mp sC,cC,?_⟩,qC⟩
  intro D d cd u
  have hD : D ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr d,cd,Finset.Subset.trans qC u⟩
  exact (Finset.eq_of_subset_of_card_le u (hmax D hD)).symm.subset

theorem piece_of_mem (X : V → Prop) (h : e ∈ P) :
    ∃ C, Piece X C P ∧ e ∈ C := by
  obtain ⟨C,hC,he⟩ := grow_piece (conn_one X e) (Finset.singleton_subset_iff.mpr h)
  exact ⟨C,hC,Finset.singleton_subset_iff.mp he⟩

theorem piece_of_src (h : Source X P i) :
    ∃ C, Piece X C P ∧ Source X C i := by
  obtain ⟨hi,e,he,ie⟩ := h
  obtain ⟨C,hC,k⟩ := piece_of_mem X he
  exact ⟨C,hC,hi,e,k,ie⟩

/-- Select the placements independently on the pieces and only use them
at the sources. All other vertices retain the specified default values. -/
theorem overlay {H : Type*} [Nonempty H] (z : V → H)
    {R : Edges V → (V → H) → Prop}
    (choice : ∀ C, Piece X C E → ∃ v, R C v) :
    ∃ w : V → H, (∀ i, ¬Source X E i → w i = z i) ∧
      ∀ C, Piece X C E → ∃ v, R C v ∧ ∀ i, Source X C i → w i = v i := by
  choose! v hv using choice
  let w (i : V) := if h : Source X E i then v (piece_of_src h).choose i else z i
  refine ⟨w,fun i hi => dite_eq_right hi,?_⟩
  intro C hC
  refine ⟨v C,hv C hC,?_⟩
  intro i hi
  have hs := hi.incl hC.1
  obtain ⟨hp,hp'⟩ := (piece_of_src hs).choose_spec
  simp only [w,dite_eq_left hs,hp.unique hC hp' hi]

end CompactLascar
end

/-! Metric estimates and the recursive predicate in Definition 1.4. -/
noncomputable section
open scoped Classical
namespace CompactLascar

def β (p : ℕ) : ℝ := 1/((p : ℝ)+1)
def K (p : ℕ) : ℝ := 10^p
def L (p : ℕ) : ℝ := 2*K p+8

theorem beta_pos (p : ℕ) : 0 < β p := by unfold β; positivity
theorem beta_anti {p q : ℕ} (h : p ≤ q) : β q ≤ β p := by
  apply one_div_le_one_div_of_le (by positivity : (0:ℝ) < (p : ℝ)+1)
  exact add_le_add_left (by exact_mod_cast h) 1
theorem beta_half {p : ℕ} (h : 0 < p) : β p ≤ 1/2 := by
  apply le_trans (beta_anti (show 1 ≤ p from h))
  norm_num [β]
theorem K_one (p : ℕ) : 1 ≤ K p := one_le_pow₀ (by norm_num)
theorem K_mono {p q : ℕ} (h : p ≤ q) : K p ≤ K q :=
  pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) h
theorem K_large {p q : ℕ} (h : q < p) : 2*K q+8 ≤ K p := by
  apply le_trans _ (K_mono (show q+1 ≤ p from h))
  have hf : K (q+1) = K q * 10 := pow_succ _ _
  linarith only [hf,K_one q]

/-- All inequalities at the chosen level. They only involve the
two successive scales and the uniform bound on pattern sizes. -/
structure Scale where
  r : ℝ
  s : ℝ
  δ : ℝ
  l : ℕ
  rp : 0 < r
  sp : 0 < s

structure Scale.Fine (m : Scale) : Prop where
  gap : ∀ p, 2 ≤ p → p ≤ m.l → 2*K p*m.s ≤ (β (p-1) - β p)*m.r
  first : 12*m.s ≤ m.δ
  second : (2*L m.l+4)*m.s ≤ m.δ
  third : 8*m.δ ≤ β m.l*m.r

variable {V H : Type*}
variable [Group H] [MetricSpace H]
variable [IsIsometricSMul H H] [IsIsometricSMul Hᵐᵒᵖ H]

def ratio (v : V → H) (i j : V) := (v i)⁻¹ * v j
def move (g : H) (v : V → H) : V → H := fun i => g * v i

omit [MetricSpace H] [IsIsometricSMul H H] [IsIsometricSMul Hᵐᵒᵖ H] in
theorem ratio_move (v : V → H) (g : H) (i j : V) :
    ratio (move g v) i j = ratio v i j := by
  simp [ratio,move,mul_assoc]

omit [IsIsometricSMul H H] in
theorem move_dist (g : H) (v : V → H) (i : V) :
    dist (move g v i) (v i) = dist g 1 := by
  calc
    _ = dist (g*v i) (1*v i) := by rw [one_mul]; rfl
    _ = _ := dist_mul_right _ _ _

theorem ratio_dist (v w : V → H) (i j : V) :
    dist (ratio v i j) (ratio w i j) ≤ dist (v i) (w i) + dist (v j) (w j) := by
  unfold ratio
  apply le_trans (dist_triangle _ ((w i)⁻¹*v j) _)
  rw [dist_mul_left, dist_mul_right,dist_inv_inv]

theorem point_dist (v w : V → H) (i j : V) :
    dist (v j) (w j) ≤ dist (v i) (w i) + dist (ratio v i j) (ratio w i j) := by
  have h := dist_triangle (v i * ratio v i j) (w i * ratio v i j) (w i * ratio w i j)
  rw [dist_mul_right,dist_mul_left] at h
  simpa only [ratio,mul_inv_cancel_left] using h

def cost (X : V → Prop) (e : V × V) : ℝ := if X e.2 then 3 else 2

/-- Only the level-n labels, the old-old level-(n+1) labels and the
cut can appear in the recursive tests. -/
structure Data (V H : Type*) where
  m : Scale
  X : V → Prop
  U : V → V → H
  A : V → V → H

variable {P C Q : Edges V}

namespace Data
variable (d : Data V H)

def error (v : V → H) (e : V × V) :=
  dist (ratio v e.1 e.2) (d.U e.1 e.2)

def BD (P : Edges V) (v : V → H) :=
  ∀ i, Boundary d.X P i → ∀ j, Boundary d.X P j →
    dist (ratio v i j) (d.A i j) ≤ 4*d.m.s

def Near (P : Edges V) (v : V → H) (A : V → V → H) :=
  ∀ i, Vertex P i → ∀ j, Vertex P j → dist (ratio v i j) (A i j) ≤ d.m.δ

def Good (P : Edges V) (v : V → H) : Prop :=
  (∀ e ∈ P, d.error v e ≤ (cost d.X e - β P.card)*d.m.r) ∧
  d.BD P v ∧
  ∀ Q : Edges V, Q ⊂ P → Connected d.X Q →
    ∃ u, Good Q u ∧ ∀ i, Vertex Q i → dist (u i) (v i) ≤ K P.card*d.m.s
termination_by P.card
decreasing_by exact Finset.card_lt_card ‹Q ⊂ P›

def Tests (E : Edges V) (A : V → V → H) :=
  ∀ P, P ⊆ E → Connected d.X P → ∃ v, d.Good P v ∧ d.Near P v A

variable {d} {v z : V → H}

omit [IsIsometricSMul Hᵐᵒᵖ H] in
theorem Good.shift (h : d.Good P v) (g : H) : d.Good P (move g v) := by
  induction P using Finset.strongInductionOn generalizing v with
  | _ P ih =>
    rw [Good] at h ⊢
    obtain ⟨h1,h2,h3⟩ := h
    refine ⟨?_,?_,?_⟩
    · intro e he
      simpa only [error,ratio_move] using h1 e he
    · intro i hi j hj
      simpa only [ratio_move] using h2 i hi j hj
    · intro Q hQ cQ
      obtain ⟨u,hu,huv⟩ := h3 Q hQ cQ
      refine ⟨move g u, ih Q hQ hu,?_⟩
      intro i hi
      simpa only [move, dist_mul_left] using huv i hi

omit [IsIsometricSMul H H] [IsIsometricSMul Hᵐᵒᵖ H] in
theorem Good.sub (h : d.Good P v) (hQ : Q ⊆ P) (cQ : Connected d.X Q) :
    ∃ u, d.Good Q u ∧ ∀ i, Vertex Q i → dist (u i) (v i) ≤ K P.card*d.m.s := by
  rcases eq_or_ne Q P with e|e
  · subst Q
    refine ⟨v,h,fun i _ => ?_⟩
    rw [dist_self]
    exact mul_nonneg (le_trans zero_le_one (K_one _)) d.m.sp.le
  rw [Good] at h
  exact h.2.2 Q (Finset.ssubset_iff_subset_ne.mpr ⟨hQ,e⟩) cQ

omit [IsIsometricSMul H H] [IsIsometricSMul Hᵐᵒᵖ H] in
theorem BD.sub (h : d.BD P v) (hq : Q ⊆ P) : d.BD Q v :=
  fun i hi j hj => h i (hi.incl hq) j (hj.incl hq)

omit [IsIsometricSMul H H] [IsIsometricSMul Hᵐᵒᵖ H] in
theorem Good.bd (h : d.Good P v) : d.BD P v := by
  rw [Good] at h
  exact h.2.1

omit [IsIsometricSMul H H] [IsIsometricSMul Hᵐᵒᵖ H] in
theorem Good.bound (h : d.Good P v) (e) (he : e ∈ P) :
    d.error v e ≤ (cost d.X e - β P.card)*d.m.r := by
  rw [Good] at h
  exact h.1 e he

/-- Lemma 2.1, allowing an empty boundary. -/
theorem Good.align (hv : d.Good P v) (hz : d.BD P z)
    {a : ℝ} (ha : 0 ≤ a) (closeB : ∀ i, Boundary d.X P i → dist (v i) (z i) ≤ a) :
    ∃ g : H, dist g 1 ≤ a ∧
      ∀ j, Boundary d.X P j → dist (move g v j) (z j) ≤ 8*d.m.s := by
  by_cases h : ∃ i, Boundary d.X P i
  · obtain ⟨i,hi⟩ := h
    let g := z i * (v i)⁻¹
    have eq : move g v i = z i := by simp [move,g]
    refine ⟨g,?_,?_⟩
    · rw [← move_dist g v i,eq,dist_comm]
      exact closeB i hi
    intro j hj
    have p := point_dist (move g v) z i j
    rw [eq, dist_self, zero_add,ratio_move] at p
    linarith only [p, hv.bd i hi j hj, hz i hi j hj,
      dist_triangle_right (ratio v i j) (ratio z i j) (d.A i j)]
  · exact ⟨1, by simpa only [dist_self] using ha, fun j hj => (h ⟨j,hj⟩).elim⟩
end Data

end CompactLascar
end

/-! Joining placements, Lemma 2.2. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V H : Type*}
variable [Group H] [MetricSpace H]
variable [IsIsometricSMul H H] [IsIsometricSMul Hᵐᵒᵖ H]
variable {P C E Q W : Edges V} {i : V}

theorem Scale.wide (m : Scale) (fine : m.Fine) {p q : ℕ} (h : q < p) (pos : 0 < q) (b : p ≤ m.l) :
    2*K p*m.s ≤ (β q-β p)*m.r := by
  have a := fine.gap p (by omega) b
  have t := mul_le_mul_of_nonneg_right (beta_anti (show q ≤ p-1 by omega)) m.rp.le
  linarith only [a,t]

theorem Scale.drop (m : Scale) (fine : m.Fine) {p q : ℕ} (h : q < p) (pos : 0 < q) (b : p ≤ m.l) :
    8*m.s ≤ (β q-β p)*m.r := by
  apply le_trans _ (m.wide fine h pos b)
  have g := K_large h
  have k := K_one q
  exact mul_le_mul_of_nonneg_right (by linarith only [g,k]) m.sp.le

theorem Connected.pos {X : V → Prop} (h : Connected X P) : 0 < P.card :=
  Finset.card_pos.mpr h.1

def Starts (X : V → Prop) (P : Edges V) := ∀ e ∈ P, X e.1

namespace Data
variable {d : Data V H} {w v : V → H}

def Fits (d : Data V H) (C : Edges V) (w : V → H) :=
  ∃ v, d.Good C v ∧ (∀ i, Source d.X C i → w i = v i) ∧
      ∀ i, Boundary d.X C i → dist (v i) (w i) ≤ 8*d.m.s

def Room (d : Data V H) (P E : Edges V) (w : V → H) :=
  ∀ e ∈ P, e ∉ E → d.error w e ≤ (cost d.X e - 1 + β P.card)*d.m.r

theorem err_le (d : Data V H) (w v : V → H) (e : V × V) :
    d.error w e ≤ dist (w e.1) (v e.1) + dist (w e.2) (v e.2) + d.error v e := by
  unfold error
  exact le_trans (dist_triangle _ (ratio v e.1 e.2) _)
    (add_le_add (ratio_dist _ _ _ _) le_rfl)

theorem Fits.distinct_edges (h : d.Fits C w) (start : Starts d.X C)
    {e} (he : e ∈ C) :
    d.error w e ≤ 8*d.m.s + (cost d.X e - β C.card)*d.m.r := by
  obtain ⟨v,hv,hs,hb⟩ := h
  have f1 : w e.1 = v e.1 := hs _ ⟨start e he, fst_mem he⟩
  have f2 : dist (w e.2) (v e.2) ≤ 8*d.m.s := by
    by_cases hy : d.X e.2
    · rw [hs _ ⟨hy,snd_mem he⟩,dist_self]
      linarith only [d.m.sp]
    · rw [dist_comm]
      exact hb _ ⟨hy,snd_mem he⟩
  have hf := d.err_le w v e
  rw [f1,dist_self] at hf
  linarith only [hf,f2,hv.bound _ he]

/-- Produce the placement of the retained part in a smaller pattern.
This includes translating back to the common boundary. -/
theorem Fits.smaller (h : d.Fits C w) (bd : d.BD P w) (s : Q ⊆ C)
    (s' : C ⊂ P) (cq : Connected d.X Q) :
    ∃ u, d.Good Q u ∧ (∀ i, Source d.X Q i → dist (u i) (w i) ≤ K P.card*d.m.s) ∧
      ∀ i, Boundary d.X Q i → dist (u i) (w i) ≤ 8*d.m.s := by
  obtain ⟨v,hv,hs,hb⟩ := h
  obtain ⟨v',hv',cl⟩ := hv.sub s cq
  have hk := K_one C.card
  have pos : 0 ≤ (K C.card+8)*d.m.s :=
    mul_nonneg (by linarith only [hk]) d.m.sp.le
  have closeB (i) (hi : Boundary d.X Q i) : dist (v' i) (w i) ≤ (K C.card+8)*d.m.s := by
    linarith only [dist_triangle (v' i) (v i) (w i),cl i hi.2,hb i (hi.incl s)]
  obtain ⟨g,hg,hu⟩ := hv'.align (bd.sub (Finset.Subset.trans s s'.1)) pos closeB
  refine ⟨move g v',hv'.shift g,?_,hu⟩
  intro i hi
  rw [hs i (hi.incl s)]
  have hmove := dist_triangle (move g v' i) (v' i) (v i)
  rw [move_dist] at hmove
  have grow := mul_le_mul_of_nonneg_right (K_large (Finset.card_lt_card s')) d.m.sp.le
  linarith only [cl i hi.2, hmove,hg,grow]

variable (d) in
def SmallFit (C : Edges V) (w : V → H) (a : ℝ) (v : V → H) :=
  d.Good C v ∧ (∀ i, Source d.X C i → dist (v i) (w i) ≤ a) ∧
    ∀ i, Boundary d.X C i → dist (v i) (w i) ≤ 8*d.m.s

/- If the whole pattern is retained, take its own placement.
Otherwise overlay on the sources only. -/
omit [IsIsometricSMul H H] [IsIsometricSMul Hᵐᵒᵖ H] in
theorem combine (cP : Connected d.X P) (s : E ⊆ P)
    {a : ℝ} (ha : 8*d.m.s ≤ a) (bd : d.BD P w)
    (sel : ∀ C, Piece d.X C E → ∃ v, d.SmallFit C w a v) :
    ∃ u, (∀ i, Vertex P i → dist (u i) (w i) ≤ a) ∧
      (d.Good P u ∨ (E ⊂ P ∧ d.BD P u ∧ ∀ C, Piece d.X C E → d.Fits C u)) := by
  by_cases eq : E = P
  · subst E
    obtain ⟨v,hg,hs,hb⟩ := sel P
      ⟨Finset.Subset.refl _,cP,fun _ h _ _ => h⟩
    refine ⟨v,?_,Or.inl hg⟩
    intro i hi
    by_cases hx : d.X i
    · exact hs i ⟨hx,hi⟩
    · exact (hb i ⟨hx,hi⟩).trans ha
  obtain ⟨u,default,atC⟩ := overlay w sel
  have fixed (i : V) (hi : ¬d.X i) : u i = w i :=
    default i fun h => hi h.1
  refine ⟨u,?_,Or.inr ⟨Finset.ssubset_iff_subset_ne.mpr ⟨s,eq⟩,?_,?_⟩⟩
  · intro i _
    by_cases h : Source d.X E i
    · obtain ⟨C,hC,hci⟩ := piece_of_src h
      obtain ⟨v,hh,hhv⟩ := atC C hC
      rw [hhv _ hci]
      exact hh.2.1 i hci
    · rw [default _ h, dist_self]
      linarith only [d.m.sp,ha]
  · intro i hi j hj
    rw [ratio,fixed _ hi.1,fixed _ hj.1]
    exact bd i hi j hj
  · intro C hC
    obtain ⟨v,hh,hhv⟩ := atC C hC
    exact ⟨v,hh.1,hhv,fun i hi => by rw [fixed _ hi.1]; exact hh.2.2 i hi⟩

/-- Lemma 2.2. E consists of the retained edges, all other edges
currently have the stronger room estimate. -/
theorem join (fine : d.m.Fine) (start : Starts d.X P) (cap : P.card ≤ d.m.l)
    (sub : E ⊂ P) (bd : d.BD P w)
    (pieces : ∀ C, Piece d.X C E → d.Fits C w) (room : d.Room P E w) :
    d.Good P w := by
  induction P using Finset.strongInductionOn generalizing E w with
  | _ P ih =>
    rw [Good]
    refine ⟨?_,bd,?_⟩
    · intro e he
      by_cases h : e ∈ E
      · obtain ⟨C,hc,hec⟩ := piece_of_mem d.X h
        have est := (pieces C hc).distinct_edges
          (fun f hf => start f (sub.1 (hc.1 hf))) hec
        have lt := lt_of_le_of_lt (Finset.card_le_card hc.1) (Finset.card_lt_card sub)
        linarith only [est,d.m.drop fine lt hc.2.1.pos cap]
      have hh := mul_le_mul_of_nonneg_right
        (beta_half (Finset.card_pos.mpr ⟨e,he⟩)) d.m.rp.le
      linarith only [hh,room e he h]
    · intro Q sQ cq
      let F := Q ∩ E
      have fQ : F ⊆ Q := Finset.inter_subset_left
      have fE : F ⊆ E := Finset.inter_subset_right
      have sel (D) (hd : Piece d.X D F) :
          ∃ v, d.SmallFit D w (K P.card*d.m.s) v := by
        obtain ⟨C,hc,dc⟩ := grow_piece hd.2.1 (Finset.Subset.trans hd.1 fE)
        have cP : C ⊂ P := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.Subset.trans hc.1 sub.1,
           ne_of_lt (lt_of_le_of_lt (show C ≤ E from hc.1) sub)⟩
        exact (pieces C hc).smaller bd dc cP hd.2.1
      have bound : 8*d.m.s ≤ K P.card*d.m.s := by
        have k := K_large (Finset.card_lt_card sQ)
        have kk := K_one Q.card
        exact mul_le_mul_of_nonneg_right (by linarith only [k,kk]) d.m.sp.le
      obtain ⟨u,hclose,hcases⟩ := combine cq fQ bound (bd.sub sQ.1) sel
      refine ⟨u,?_,hclose⟩
      rcases hcases with h|⟨ss,bdu,hfits⟩
      · exact h
      refine ih Q sQ (fun e he => start _ (sQ.1 he))
        ((Finset.card_le_card sQ.1).trans cap) ss bdu hfits ?_
      intro e he heF
      have hE : e ∉ E := fun k => heF (Finset.mem_inter.mpr ⟨he,k⟩)
      have old := room e (sQ.1 he) hE
      have gap := d.m.wide fine (Finset.card_lt_card sQ) cq.pos cap
      linarith only [old,gap,d.err_le u w e,hclose e.1 (fst_mem he),hclose e.2 (snd_mem he)]

end Data
end CompactLascar
end

/-! The nontrivial change of level in Lemma 2.3. W lists all pairs
meeting X, orienting an internal pair once and putting the new point
first on a mixed pair. R lists the retained edges. The abstract input
does not assume completeness of this list, so it also treats arbitrary
sublists. Source coordinates are replaced at one level only. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V H : Type*}
variable [Group H] [MetricSpace H]
variable [IsIsometricSMul H H] [IsIsometricSMul Hᵐᵒᵖ H]
variable {P C Q W R : Edges V}
namespace Data
variable {d : Data V H} {t o v z : V → H}

def AllNear (m : Scale) (t : V → H) (A : V → V → H) :=
  ∀ i j, dist (ratio t i j) (A i j) ≤ 4*m.s

/-- Quantities supplied by the two diagrams on the two consecutive
levels. On W \\ R the count has increased by at least one. -/
structure Input (d : Data V H) (W R : Edges V) (t o : V → H) : Prop where
  fine : d.m.Fine
  start : Starts d.X W
  sub : R ⊆ W
  size : W.card ≤ d.m.l
  base : AllNear d.m t d.A
  fixed : ∀ i, ¬d.X i → ∀ j, ¬d.X j → dist (ratio o i j) (d.A i j) ≤ 4*d.m.s
  close : ∀ i, ¬d.X i → dist (o i) (t i) ≤ 8*d.m.s
  loose : ∀ e ∈ W, e ∉ R →
    dist (d.A e.1 e.2) (d.U e.1 e.2) ≤ (cost d.X e - 1)*d.m.r
  tests : d.Tests R d.A

theorem Input.matchRoot (h : d.Input W R t o) (sub : P ⊆ R) (c : Connected d.X P) :
    ∃ v, d.Good P v ∧ (∀ i, Source d.X P i → dist (v i) (t i) ≤ 2*d.m.δ) ∧
      ∀ i, Boundary d.X P i → dist (v i) (o i) ≤ 8*d.m.s := by
  obtain ⟨w,hw,hn⟩ := h.tests P sub c
  have general (i) (hi : Vertex P i) (y : H) (cy : dist y (t i) ≤ 8*d.m.s)
      (bd : (∃ j, Boundary d.X P j) → ¬d.X i ∧ y = o i) :
      ∃ v, d.Good P v ∧ (∀ j, Source d.X P j → dist (v j) (t j) ≤ 2*d.m.δ) ∧
        ∀ j, Boundary d.X P j → dist (v j) (o j) ≤ 8*d.m.s := by
    let g := y * (w i)⁻¹
    have eq : move g w i = y := by simp [move,g]
    refine ⟨move g w,hw.shift g,?_,?_⟩
    · intro j hj
      have hd := point_dist (move g w) t i j
      rw [eq,ratio_move] at hd
      linarith only [hd,cy,hn _ hi _ hj.2,h.base i j,h.fine.first,
        dist_triangle_right (ratio w i j) (ratio t i j) (d.A i j)]
    · intro j hj
      obtain ⟨io,ey⟩ := bd ⟨j,hj⟩
      have hd := point_dist (move g w) o i j
      rw [eq,ey,dist_self,ratio_move] at hd
      linarith only [hd,hw.bd _ ⟨io,hi⟩ _ hj,h.fixed _ io _ hj.1,
        dist_triangle_right (ratio w i j) (ratio o i j) (d.A i j)]
  by_cases a : ∃ j, Boundary d.X P j
  · obtain ⟨j,hj⟩ := a
    exact general _ hj.2 (o j) (h.close _ hj.1) (fun _ => ⟨hj.1,rfl⟩)
  obtain ⟨e,he⟩ := c.1
  exact general e.1 (fst_mem he) (t e.1) (by rw [dist_self]; linarith only [d.m.sp])
    (fun hx => (a hx).elim)

structure Moved (d : Data V H) (R : Edges V) (t o z : V → H) : Prop where
  equal : ∀ i, ¬d.X i → z i = o i
  close : ∀ i, dist (z i) (t i) ≤ 2*d.m.δ
  fit : ∀ P, Piece d.X P R → d.Fits P z

theorem Input.moveRoots (h : d.Input W R t o) : ∃ z, d.Moved R t o z := by
  have choices (P) (hp : Piece d.X P R) := h.matchRoot hp.1 hp.2.1
  let b (i : V) := if d.X i then t i else o i
  obtain ⟨z,fixed,placed⟩ := overlay b choices
  have old (i : V) (hi : ¬d.X i) : z i = o i := by
    rw [fixed i (fun k => hi k.1)]
    exact ite_eq_right hi
  refine ⟨z,old,?_,?_⟩
  · intro i
    by_cases hi : d.X i
    · by_cases a : Source d.X R i
      · obtain ⟨C,hc,si⟩ := piece_of_src a
        obtain ⟨v,hv,hs⟩ := placed C hc
        rw [hs _ si]
        exact hv.2.1 i si
      rw [fixed i a]
      have hb : b i = t i := ite_eq_left hi
      rw [hb,dist_self]
      linarith only [h.fine.first,d.m.sp]
    rw [old _ hi]
    linarith only [h.fine.first,d.m.sp,h.close _ hi]
  · intro P hp
    obtain ⟨v,hv,hs⟩ := placed P hp
    exact ⟨v,hv.1,hs,fun i hi => by rw [old _ hi.1]; exact hv.2.2 i hi⟩

theorem Input.smaller (h : d.Input W R t o) (m : d.Moved R t o z)
    (cp : Connected d.X C) (s : C ⊆ R) :
    ∃ v, d.SmallFit C z (L d.m.l * d.m.s) v := by
  obtain ⟨P,hp,hc⟩ := grow_piece cp s
  obtain ⟨v,hv,hs,hb⟩ := m.fit P hp
  obtain ⟨u,hu,cl⟩ := hv.sub hc cp
  have bd : d.BD C z := by
    intro i hi j hj
    rw [ratio,m.equal _ hi.1,m.equal _ hj.1]
    exact h.fixed i hi.1 j hj.1
  have p := (Finset.card_le_card hp.1).trans
    ((Finset.card_le_card h.sub).trans h.size)
  have k := mul_le_mul_of_nonneg_right (K_mono p) d.m.sp.le
  have hb' (i) (hi : Boundary d.X C i) :
      dist (u i) (z i) ≤ (K d.m.l+8)*d.m.s := by
    linarith only [dist_triangle (u i) (v i) (z i),cl i hi.2,k,hb i (hi.incl hc)]
  have pos : 0 ≤ (K d.m.l+8)*d.m.s :=
    mul_nonneg (by linarith only [K_one d.m.l]) d.m.sp.le
  obtain ⟨g,hg,hbg⟩ := hu.align bd pos hb'
  refine ⟨move g u,hu.shift g,?_,hbg⟩
  intro i hi
  rw [hs i (hi.incl hc)]
  have tr := dist_triangle (move g u i) (u i) (v i)
  rw [move_dist] at tr
  unfold L
  linarith only [hg,tr,cl i hi.2,k]

theorem Input.added (h : d.Input W R t o) (m : d.Moved R t o z)
    {e} (he : e ∈ W) (a : e ∉ R) :
    d.error z e ≤ (cost d.X e-1)*d.m.r + 4*d.m.s+4*d.m.δ := by
  have tr := dist_triangle (ratio t e.1 e.2) (d.A e.1 e.2) (d.U e.1 e.2)
  have tr' := d.err_le z t e
  unfold error at *
  linarith only [tr,tr',h.loose e he a,h.base e.1 e.2,m.close e.1,m.close e.2]

theorem Input.pairs (h : d.Input W R t o) (m : d.Moved R t o z)
    {B : V → V → H} (b : AllNear d.m z B) :
    ∀ e ∈ W, dist (d.U e.1 e.2) (B e.1 e.2) ≤ cost d.X e*d.m.r := by
  intro e he
  have tri := dist_triangle_left (d.U e.1 e.2) (B e.1 e.2) (ratio z e.1 e.2)
  by_cases a : e ∈ R
  · obtain ⟨P,hp,ep⟩ := piece_of_mem d.X a
    have s := Finset.Subset.trans hp.1 h.sub
    have u := (m.fit P hp).distinct_edges (fun f hf => h.start f (s hf)) ep
    unfold error at u
    have c := (Finset.card_le_card s).trans h.size
    have k := mul_le_mul_of_nonneg_right (beta_anti c) d.m.rp.le
    linarith only [tri,b e.1 e.2,u,k,h.fine.third,h.fine.first,d.m.sp]
  · have u := h.added m he a
    unfold error at u
    have k := mul_le_mul_of_nonneg_right (beta_half
      (lt_of_lt_of_le (Finset.card_pos.mpr ⟨e,he⟩) h.size)) d.m.rp.le
    linarith only [tri,b e.1 e.2,u,k,h.fine.third,h.fine.first,d.m.sp]

theorem Input.patterns (h : d.Input W R t o) (m : d.Moved R t o z)
    {B : V → V → H} (b : AllNear d.m z B) : d.Tests W B := by
  intro P sub cp
  let E := P ∩ R
  have ep : E ⊆ P := Finset.inter_subset_left
  have er : E ⊆ R := Finset.inter_subset_right
  have bd : d.BD P z := by
    intro i hi j hj
    rw [ratio,m.equal _ hi.1,m.equal _ hj.1]
    exact h.fixed i hi.1 j hj.1
  have sel (C) (hc : Piece d.X C E) :
      ∃ v, d.SmallFit C z (L d.m.l*d.m.s) v :=
    h.smaller m hc.2.1 (Finset.Subset.trans hc.1 er)
  have ha : 8*d.m.s ≤ L d.m.l*d.m.s := by
    apply mul_le_mul_of_nonneg_right _ d.m.sp.le
    unfold L
    linarith only [K_one d.m.l]
  obtain ⟨w,close,cases⟩ := combine cp ep ha bd sel
  refine ⟨w,?_,?_⟩
  · rcases cases with good|⟨ss,onB,fit⟩
    · exact good
    have size := (Finset.card_le_card sub).trans h.size
    refine join h.fine (fun f hf => h.start f (sub hf)) size ss onB fit ?_
    intro e he ne
    have a : e ∉ R := fun x => ne (Finset.mem_inter.mpr ⟨he,x⟩)
    have grow := mul_le_mul_of_nonneg_right (beta_anti size) d.m.rp.le
    linarith only [d.err_le w z e,close _ (fst_mem he), close _ (snd_mem he),
      h.added m (sub he) a, h.fine.second,h.fine.third,h.fine.first,d.m.sp,grow]
  · intro i hi j hj
    linarith only [ratio_dist w z i j, dist_triangle (ratio w i j) (ratio z i j) (B i j),
      close i hi,close j hj,b i j,h.fine.second]

variable (d) in
def replace (B : V → V → H) : Data V H := {d with A := B}

omit [IsIsometricSMul H H] [IsIsometricSMul Hᵐᵒᵖ H] in
theorem Good.replaceNext {B : V → V → H} (hv : d.Good P v)
    (same : ∀ i, ¬d.X i → ∀ j, ¬d.X j → B i j = d.A i j) :
    (d.replace B).Good P v := by
  induction P using Finset.strongInductionOn generalizing v with
  | _ P ih =>
    rw [Good] at hv ⊢
    refine ⟨hv.1,?_,?_⟩
    · intro i hi j hj
      change dist (ratio v i j) (B i j) ≤ 4*d.m.s
      rw [same _ hi.1 _ hj.1]
      exact hv.2.1 i hi j hj
    · intro Q hQ cQ
      obtain ⟨u,hu,cl⟩ := hv.2.2 Q hQ cQ
      exact ⟨u,ih Q hQ hu,cl⟩

/-- One-level replacement. The new coordinates z work for *every*
refinement B representing them to accuracy 4s and fixed on old pairs.
The comparisons with the coarse labels and all connected tests
hold for the full set W of resulting edges. -/
theorem one_level (h : d.Input W R t o) :
    ∃ z : V → H, (∀ i, ¬d.X i → z i = o i) ∧
      (∀ i, dist (z i) (t i) ≤ 2*d.m.δ) ∧
      ∀ B : V → V → H, AllNear d.m z B →
        (∀ i, ¬d.X i → ∀ j, ¬d.X j → B i j = d.A i j) →
        (∀ e ∈ W, dist (d.U e.1 e.2) (B e.1 e.2) ≤ cost d.X e*d.m.r) ∧
        (d.replace B).Tests W B := by
  obtain ⟨z,hz⟩ := h.moveRoots
  refine ⟨z,hz.equal,hz.close,?_⟩
  intro B b s
  refine ⟨h.pairs hz b,?_⟩
  intro P sub cp
  obtain ⟨w,hw,hn⟩ := h.patterns hz b P sub cp
  exact ⟨w,hw.replaceNext s,hn⟩

end Data
end CompactLascar
end

/-! Rules for diagrams at a fixed level.
The order of V chooses one orientation for each unordered double edge.
It is auxiliary, never a precedence requirement on the unary functions.
F i j means that i names j. A selected edge is oriented from its source
to its target or, on a double edge, from the smaller vertex to the larger.
Y distinguishes the S and B vertices of the particular pattern. -/
noncomputable section
open scoped Classical
namespace CompactLascar

abbrev Relation (V : Type*) := V → V → Prop
abbrev Table (V H : Type*) := V → V → H

variable {V H : Type*}
variable {X Y Z : V → Prop} {P Q : Edges V} {F F' : Relation V}

def BothOld (X : V → Prop) (a b : V) := ¬X a ∧ ¬X b
def Closed (X : V → Prop) (F : Relation V) :=
  ∀ a b, ¬X a → X b → ¬ F a b

def bit (p : Prop) : ℝ := if p then 1 else 0
def price (F : Relation V) (i j : V) := 1 + bit (F i j) + bit (F j i)

theorem price_symm (F : Relation V) (i j : V) :
    price F i j = price F j i := by unfold price; ring
theorem price_low (F : Relation V) (i j : V) : 1 ≤ price F i j := by
  unfold price bit
  split_ifs <;> norm_num
theorem price_high (F : Relation V) (i j : V) : price F i j ≤ 3 := by
  unfold price bit
  split_ifs <;> norm_num

theorem touch_change (eq : ∀ i, Vertex P i → (X i ↔ Y i)) {e f : V × V}
    (a : e ∈ P) (t : Touch X e f) : Touch Y e f := by
  obtain ⟨i,hi,he,hf⟩ := t
  exact ⟨i,(eq _ ⟨e,a,he⟩).mp hi,he,hf⟩

theorem Connected.change (c : Connected X P)
    (eq : ∀ i, Vertex P i → (X i ↔ Y i)) : Connected Y P :=
  ⟨c.1,fun col f => c.2 col fun e he a ha ht =>
    f e he a ha (touch_change eq he ht)⟩

variable [LinearOrder V]

/-- Z is the domain within V where the rules are being imposed. -/
def Legal (Z : V → Prop) (F : Relation V) (Y : V → Prop) (P : Edges V) :=
  ∀ e ∈ P, Z e.1 ∧ Z e.2 ∧ e.1 ≠ e.2 ∧ Y e.1 ∧ F e.1 e.2 ∧
    (Y e.2 ↔ F e.2 e.1) ∧ (Y e.2 → e.1 < e.2)

theorem Legal.vertices (h : Legal Z F Y P) {i} (hi : Vertex P i) : Z i := by
  obtain ⟨e,he,rfl|rfl⟩ := hi
  · exact (h e he).1
  · exact (h e he).2.1

theorem Legal.transfer (h : Legal Z F Y P)
    (eq : ∀ a b, Z a → Z b → a ≠ b → (F a b ↔ F' a b)) :
    Legal Z F' Y P := by
  intro e he
  obtain ⟨a,b,k,s,f,v,u⟩ := h e he
  exact ⟨a,b,k,s,(eq _ _ a b k).mp f,v.trans (eq _ _ b a k.symm),u⟩

/-- Lemma 1.3(i) as used across the cut. Every edge of a connected
pattern meeting the new vertices has a new first endpoint. -/
theorem Legal.crossing (h : Legal Z F Y P) (c : Connected Y P) (closed : Closed X F)
    (meet : ∃ i, Vertex P i ∧ X i) : Starts X P := by
  have point (e) (he : e ∈ P) (i) (yi : Y i) (ie : OnEdge e i) : X e.1 ↔ X i := by
    rcases ie with rfl | rfl
    · exact Iff.rfl
    obtain ⟨_,_,_,_,f,r,_⟩ := h e he
    exact ⟨fun hx => Classical.byContradiction fun hn => closed _ _ hn hx (r.mp yi),
           fun hx => Classical.byContradiction fun hn => closed _ _ hn hx f⟩
  have tol : ∀ e ∈ P, ∀ f ∈ P, Touch Y e f → (X e.1 ↔ X f.1) := by
    rintro e he f hf ⟨i,yi,ie,if'⟩
    exact (point e he i yi ie).trans (point f hf i yi if').symm
  obtain ⟨i,⟨a,ha,ia⟩,xi⟩ := meet
  have xa : X a.1 := by
    rcases ia with rfl|rfl
    · exact xi
    exact Classical.byContradiction fun hn => closed _ _ hn xi (h a ha).2.2.2.2.1
  intro e he
  exact (c.2 (fun f => X f.1) tol a ha e he).mp xa

variable [Group H] [MetricSpace H]
variable {m : Scale} {U A U' A' : Table V H} {v : V → H}

def testData (m : Scale) (Y : V → Prop) (U A : Table V H) : Data V H :=
  ⟨m,Y,U,A⟩

def Check (m : Scale) (Y : V → Prop) (P : Edges V) (U A : Table V H) :=
  ∃ w, (testData m Y U A).Good P w ∧ (testData m Y U A).Near P w A

structure Rule (m : Scale) (Z : V → Prop) (F : Relation V) (U A : Table V H) : Prop where
  pair : ∀ i j, Z i → Z j → i ≠ j → dist (U i j) (A i j) ≤ price F i j * m.r
  patterns : ∀ (Y : V → Prop) (P : Edges V), Legal Z F Y P → Connected Y P →
    Check m Y P U A

omit [LinearOrder V] in
theorem transferGood (g : (testData m X U A).Good P v)
    (xy : ∀ i, Vertex P i → (X i ↔ Y i))
    (u : ∀ i j, Vertex P i → Vertex P j → U' i j = U i j)
    (a : ∀ i j, Vertex P i → Vertex P j → A' i j = A i j) :
    (testData m Y U' A').Good P v := by
  induction P using Finset.strongInductionOn generalizing v with
  | _ P ih =>
    rw [Data.Good] at g ⊢
    obtain ⟨e,b,s⟩ := g
    refine ⟨?_,?_,?_⟩
    · intro k hk
      have he := e k hk
      have eq : cost Y k = cost X k := by
        unfold cost
        simp only [xy _ (snd_mem hk)]
      change dist _ (U' k.1 k.2) ≤ (cost Y k - β P.card) * m.r
      rw [eq,u _ _ (fst_mem hk) (snd_mem hk)]
      exact he
    · intro i hi j hj
      change dist _ (A' i j) ≤ 4*m.s
      rw [a i j hi.2 hj.2]
      exact b i ⟨fun t => hi.1 ((xy i hi.2).mp t),hi.2⟩
        j ⟨fun t => hj.1 ((xy j hj.2).mp t),hj.2⟩
    · intro Q lt c
      have eq (i) (hi : Vertex Q i) := xy _ (hi.incl lt.1)
      have cx : Connected X Q := Connected.change (X := Y) c fun i hi => (eq _ hi).symm
      obtain ⟨w,good,close⟩ := s Q lt cx
      exact ⟨w, ih Q lt good eq
        (fun i j hi hj => u i j (hi.incl lt.1) (hj.incl lt.1))
        (fun i j hi hj => a i j (hi.incl lt.1) (hj.incl lt.1)), close⟩

omit [LinearOrder V] in
theorem Check.transfer (h : Check m X P U A)
    (xy : ∀ i, Vertex P i → (X i ↔ Y i))
    (u : ∀ i j, Vertex P i → Vertex P j → U' i j = U i j)
    (a : ∀ i j, Vertex P i → Vertex P j → A' i j = A i j) :
    Check m Y P U' A' := by
  obtain ⟨v,hg,hn⟩ := h
  refine ⟨v,transferGood hg xy u a,?_⟩
  intro i hi j hj
  rw [a _ _ hi hj]
  exact hn i hi j hj

theorem Rule.transfer (h : Rule m Z F U A)
    (eq : ∀ a b, Z a → Z b → a ≠ b → (F a b ↔ F' a b))
    (u : ∀ i j, Z i → Z j → U' i j = U i j)
    (a : ∀ i j, Z i → Z j → A' i j = A i j) :
    Rule m Z F' U' A' := by
  constructor
  · intro i j hi hj ne
    rw [u _ _ hi hj,a _ _ hi hj]
    have e : price F i j = price F' i j := by
      unfold price
      rw [propext (eq _ _ hi hj ne), propext (eq _ _ hj hi ne.symm)]
    rw [← e]
    exact h.pair i j hi hj ne
  · intro Y P hp c
    have hp' : Legal Z F Y P := hp.transfer fun i j hi hj ne => (eq i j hi hj ne).symm
    exact (h.patterns _ P hp' c).transfer (fun _ _ => Iff.rfl)
      (fun i j hi hj => u _ _ (hp.vertices hi) (hp.vertices hj))
      (fun i j hi hj => a _ _ (hp.vertices hi) (hp.vertices hj))

end CompactLascar
end

/-! Facts used at every level. -/
noncomputable section
open scoped Classical
namespace CompactLascar

def whole {V : Type*} (_ : V) := True
def old {V : Type*} (X : V → Prop) (i : V) := ¬ X i
def Normal {V H : Type*} [Group H] (Z : V → Prop) (U : Table V H) :=
  (∀ i, Z i → U i i = 1) ∧ (∀ i j, Z i → Z j → U j i = (U i j)⁻¹)

variable {V H : Type*} [LinearOrder V] [Group H] [MetricSpace H]
variable {X Y Z : V → Prop} {P : Edges V} {F : Relation V}
variable {m : Scale} {U A : Table V H} {v : V → H}

theorem assembleRule (base : Rule m (old X) F U A) (cls : Closed X F)
    (pair : ∀ i j, X i ∨ X j → i ≠ j → dist (U i j) (A i j) ≤ price F i j*m.r)
    (pat : ∀ Y P, Legal whole F Y P → Connected Y P → Starts X P → Check m Y P U A) :
    Rule m whole F U A := by
  constructor
  · intro i j _ _ h
    by_cases t : X i ∨ X j
    · exact pair i j t h
    · exact base.pair i j (fun hx => t (Or.inl hx)) (fun hx => t (Or.inr hx)) h
  · intro T E legal c
    by_cases a : ∃ i, Vertex E i ∧ X i
    · exact pat T E legal c (legal.crossing c cls a)
    refine base.patterns _ _ ?_ c
    intro e he
    exact ⟨fun t => a ⟨_,fst_mem he,t⟩,fun t => a ⟨_,snd_mem he,t⟩,(legal e he).2.2⟩

omit [LinearOrder V] in
theorem centralGood (b : Data.AllNear m v A) (Y : V → Prop)
    (c : Connected Y P)
    (central : ∀ e ∈ P, dist (ratio v e.1 e.2) (U e.1 e.2) ≤ m.r/4) :
    (testData m Y U A).Good P v := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rw [Data.Good]
    refine ⟨?_,fun i _ j _ => b i j,?_⟩
    · intro e he
      have a : (1:ℝ)/4 ≤ cost Y e - β P.card := by
        have hh := beta_half c.pos
        unfold cost
        split <;> linarith only [hh]
      change dist (ratio v e.1 e.2) (U e.1 e.2) ≤ (cost Y e - β P.card)*m.r
      linarith only [central _ he,mul_le_mul_of_nonneg_right a m.rp.le]
    · intro Q lt cq
      refine ⟨v,ih Q lt cq (fun e he => central e (lt.1 he)),?_⟩
      intro i _
      rw [dist_self]
      exact mul_nonneg (le_trans zero_le_one (K_one _)) m.sp.le

/-- Above the cutoff level, every pair that meets X has a central label. -/
theorem centralRule (base : Rule m (old X) F U A) (cls : Closed X F)
    (small : 100*m.s ≤ m.r) (tol : 4*m.s ≤ m.δ) (b : Data.AllNear m v A)
    (central : ∀ i j, X i ∨ X j → i ≠ j → dist (ratio v i j) (U i j) ≤ m.r/4) :
    Rule m whole F U A := by
  refine assembleRule base cls ?_ ?_
  · intro i j t ne
    have h := mul_le_mul_of_nonneg_right (price_low F i j) m.rp.le
    linarith only [h,dist_triangle_left (U i j) (A i j) (ratio v i j),b i j,
      central i j t ne,small,m.sp]
  · intro T Q l c a
    exact ⟨v,centralGood b T c
      (fun e he => central _ _ (.inl (a e he)) (l e he).2.2.1),
      fun i _ j _ => (b i j).trans tol⟩

end CompactLascar
end

noncomputable section
open scoped Classical
namespace CompactLascar

variable {V H : Type*} [LinearOrder V] [Fintype V]

/-- All pairs meeting the new set. -/
def full (X : V → Prop) : Edges V :=
  Finset.univ.filter fun e => X e.1 ∧ e.1 ≠ e.2 ∧ (X e.2 → e.1 < e.2)

/-- Edges that will not gain a naming direction. -/
def retained (X : V → Prop) (F : Relation V) : Edges V :=
  (full X).filter fun e => F e.1 e.2 ∧ (X e.2 → F e.2 e.1)

variable {X Y : V → Prop} {P : Edges V} {F J : Relation V} {e : V × V}

theorem full_iff :
    e ∈ full X ↔ X e.1 ∧ e.1 ≠ e.2 ∧ (X e.2 → e.1 < e.2) := by
  simp [full]

theorem kept_sub (X : V → Prop) (F : Relation V) : retained X F ⊆ full X :=
  Finset.filter_subset _ _

theorem legal_kept (c : Closed X F) (s : P ⊆ retained X F) : Legal whole F X P := by
  intro e he
  obtain ⟨u,f,r⟩ := Finset.mem_filter.mp (s he)
  obtain ⟨x,ne,hlt⟩ := full_iff.mp u
  exact ⟨trivial,trivial,ne,x,f,
    ⟨r,fun a => Classical.byContradiction fun hn => c _ _ hn x a⟩,hlt⟩

theorem added_price (c : Closed X F) (u : e ∈ full X) (ne : e ∉ retained X F) :
    price F e.1 e.2 ≤ cost X e - 1 := by
  have k := full_iff.mp u
  have r : ¬(F e.1 e.2 ∧ (X e.2 → F e.2 e.1)) :=
    fun a => ne (Finset.mem_filter.mpr ⟨u,a⟩)
  by_cases h : X e.2
  · by_cases a : F e.1 e.2
    · have b : ¬ F e.2 e.1 := fun f => r ⟨a,fun _ => f⟩
      norm_num [price,bit,cost,h,a,b]
    · by_cases b : F e.2 e.1 <;> norm_num [price,bit,cost,h,a,b]
  · have a : ¬ F e.1 e.2 := fun f => r ⟨f,fun i => (h i).elim⟩
    have b := c _ _ h k.1
    norm_num [price,bit,cost,h,a,b]

def NamesAll (X : V → Prop) (J : Relation V) :=
  ∀ a b, X a → a ≠ b → J a b

theorem full_price (c : Closed X J) (all : NamesAll X J) (he : e ∈ full X) :
    price J e.1 e.2 = cost X e := by
  obtain ⟨hx,ne,_⟩ := full_iff.mp he
  have hf := all _ _ hx ne
  by_cases h : X e.2
  · norm_num [price,bit,cost,h,hf,all _ _ h ne.symm]
  · norm_num [price,bit,cost,h,hf,c _ _ h hx]

omit [Fintype V] in
theorem cutSupport (c : Closed X J) (all : NamesAll X J)
    (l : Legal whole J Y P) (h : Starts X P) :
    ∀ i, Vertex P i → (X i ↔ Y i) := by
  rintro i ⟨e,he,ie⟩
  obtain ⟨_,_,ne,y,_,eq,_⟩ := l _ he
  rcases ie with rfl|rfl
  · exact ⟨fun _ => y,fun _ => h _ he⟩
  · exact ⟨fun x => eq.mpr (all _ _ x ne.symm),
      fun a => Classical.byContradiction fun hn => c _ _ hn (h _ he) (eq.mp a)⟩

theorem orient_pair (x : X e.1 ∨ X e.2) (ne : e.1 ≠ e.2) :
    e ∈ full X ∨ e.swap ∈ full X := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · by_cases hx : X e.1
    · exact .inl (full_iff.mpr ⟨hx,ne,fun _ => lt⟩)
    · exact .inr (full_iff.mpr ⟨x.resolve_left hx,ne.symm,fun t => (hx t).elim⟩)
  · by_cases hx : X e.2
    · exact .inr (full_iff.mpr ⟨hx,ne.symm,fun _ => gt⟩)
    · exact .inl (full_iff.mpr ⟨x.resolve_right hx,ne,fun t => (hx t).elim⟩)

variable [Group H] [MetricSpace H] {m : Scale} {U A B : Table V H} {t o : V → H}

theorem fromRule (c : Closed X F) (size : (Finset.univ : Edges V).card ≤ m.l)
    (fine : m.Fine) (orig : Rule m whole F U A) (base : Data.AllNear m t A)
    (fixed : ∀ i, ¬X i → ∀ j, ¬X j → dist (ratio o i j) (A i j) ≤ 4*m.s)
    (close : ∀ i, ¬X i → dist (o i) (t i) ≤ 8*m.s) :
    (testData m X U A).Input (full X) (retained X F) t o := by
  refine ⟨fine,fun e he => (full_iff.mp he).1,kept_sub _ _,
    (Finset.card_le_card (Finset.subset_univ _)).trans size,base,fixed,close,?_,?_⟩
  · intro e he a
    change dist (A e.1 e.2) (U e.1 e.2) ≤ (cost X e-1)*m.r
    rw [dist_comm]
    exact (orig.pair _ _ trivial trivial (full_iff.mp he).2.1).trans
      (mul_le_mul_of_nonneg_right (added_price c he a) m.rp.le)
  · intro Q hQ cq
    exact orig.patterns X Q (legal_kept c hQ) cq

variable [IsIsometricSMul H H] [IsIsometricSMul Hᵐᵒᵖ H]

theorem toRule (c : Closed X J) (all : NamesAll X J)
    (oldRule : Rule m (old X) J U B) (nU : Normal whole U) (nB : Normal whole B)
    (pair : ∀ e ∈ full X, dist (U e.1 e.2) (B e.1 e.2) ≤ cost X e*m.r)
    (tests : (testData m X U B).Tests (full X) B) :
    Rule m whole J U B := by
  refine assembleRule oldRule c ?_ ?_
  · intro i j x ne
    have pr (e : V × V) (he : e ∈ full X) :
        dist (U e.1 e.2) (B e.1 e.2) ≤ price J e.1 e.2*m.r := by
      rw [full_price c all he]
      exact pair e he
    rcases orient_pair (e := (i,j)) (X := X) x ne with a|a
    · exact pr _ a
    · rw [nU.2 j i trivial trivial,nB.2 j i trivial trivial,dist_inv_inv,price_symm]
      exact pr _ a
  · intro T Q l cq h
    have eq := cutSupport c all l h
    have sQ : Q ⊆ full X := by
      intro e he
      obtain ⟨_,_,ne,_,_,_,lt⟩ := l _ he
      exact full_iff.mpr ⟨h e he,ne,fun a => lt ((eq _ (snd_mem he)).mp a)⟩
    have cx := cq.change (Y := X) fun i hi => (eq i hi).symm
    have g : Check m X Q U B := tests Q sQ cx
    exact g.transfer eq (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
end CompactLascar
end

/-! All levels of a finite diagram. The fourth bound in the paper
is used instead of the equivalent convergence condition. -/
noncomputable section
open scoped Classical
namespace CompactLascar

structure Mesh where
  level : ℕ → Scale
  next : ∀ k, (level k).s = (level (k+1)).r
  thin : ∀ k, 100*(level k).s ≤ (level k).r
  tol : ∀ k, 4*(level k).s ≤ (level k).δ

abbrev Labels (V H : Type*) := ℕ → Table V H
abbrev Links (V : Type*) := ℕ → Relation V

variable {V H : Type*} [LinearOrder V] [Group H] [MetricSpace H]

/-- Diagrams restricted to domain Z. Values elsewhere are ignored.
The labels are in H. Their membership in the chosen alphabets is
handled separately by the explicit choice of the new labels. -/
structure Valid (M : Mesh) (Z : V → Prop) (F : Links V)
    (U : Labels V H) (t : V → H) : Prop where
  norm : ∀ k, Normal Z (U k)
  rules : ∀ k, Rule (M.level k) Z (F k) (U k) (U (k+1))
  approx : ∀ k i j, Z i → Z j →
    dist (ratio t i j) (U k i j) ≤ 4*(M.level k).r

variable {M : Mesh} {X : V → Prop} {n : ℕ}
variable {F D J : Links V} {U A B : Labels V H} {t o z : V → H}

/-- The old part (D,A,o) is on ¬X. Naming data at the new points may
be chosen freely at higher levels. At the chosen level the new points
name every other point. -/
structure Cut (X : V → Prop) (n : ℕ) (F D J : Links V) : Prop where
  original : ∀ k, Closed X (F k)
  closed : ∀ k, Closed X (J k)
  earlier : ∀ k, k < n → J k = F k
  agrees : ∀ k i j, ¬X i → ¬X j → i ≠ j → (D k i j ↔ J k i j)
  all : NamesAll X (J n)

structure Choice (M : Mesh) (X : V → Prop) (n : ℕ) (U A B : Labels V H)
    (z : V → H) : Prop where
  earlier : ∀ k, k ≤ n → B k = U k
  agrees : ∀ k i j, ¬X i → ¬X j → B k i j = A k i j
  norm : ∀ k, Normal whole (B k)
  central : ∀ k, n < k → ∀ i j, X i ∨ X j → i ≠ j →
    dist (ratio z i j) (B k i j) ≤ (M.level k).r/4

theorem backward (normal : ∀ k, Normal whole (B k))
    (rules : ∀ k, Rule (M.level k) whole (J k) (B k) (B (k+1)))
    (tail : ∀ k, n < k → ∀ i j, dist (ratio z i j) (B k i j) ≤ 4*(M.level k).r) :
    ∀ k i j, dist (ratio z i j) (B k i j) ≤ 4*(M.level k).r := by
  intro k i j
  by_cases eq : i = j
  · subst j
    rw [(normal k).1 i trivial]
    simp only [ratio, inv_mul_cancel, dist_self]
    linarith only [(M.level k).rp]
  suffices hh : ∀ q a : ℕ, n < a + q →
      dist (ratio z i j) (B a i j) ≤ 4*(M.level a).r from
    hh (n+1) k (by omega)
  intro q
  induction q with
  | zero =>
    intro a ha
    exact tail a (by omega) i j
  | succ q ih =>
    intro a ha
    have plus := ih (a+1) (by omega)
    rw [← M.next] at plus
    have pair := (rules a).pair i j trivial trivial eq
    have fore := mul_le_mul_of_nonneg_right (price_high (J a) i j) (M.level a).rp.le
    linarith only [plus,pair,fore,M.thin a,(M.level a).sp,
      dist_triangle_right (ratio z i j) (B a i j) (B (a+1) i j)]

theorem Choice.tail (ch : Choice M X n U A B z) (oldValid : Valid M (old X) D A o)
    (fixed : ∀ i, ¬X i → z i = o i) :
    ∀ k, n < k → ∀ i j, dist (ratio z i j) (B k i j) ≤ 4*(M.level k).r := by
  intro k hk i j
  by_cases h : X i ∨ X j
  · by_cases eq : i = j
    · subst j
      rw [(ch.norm k).1 i trivial]
      simp only [ratio,inv_mul_cancel,dist_self]
      linarith only [(M.level k).rp]
    linarith only [ch.central k hk i j h eq,(M.level k).rp]
  · have a : ¬ X i := fun t => h (Or.inl t)
    have b : ¬ X j := fun t => h (Or.inr t)
    rw [ch.agrees k i j a b,ratio,fixed i a,fixed j b]
    exact oldValid.approx k i j a b

theorem Choice.keep (ch : Choice M X n U A B z) (cut : Cut X n F D J)
    (oldValid : Valid M (old X) D A o) (k : ℕ) :
    Rule (M.level k) (old X) (J k) (B k) (B (k+1)) :=
  (oldValid.rules k).transfer (cut.agrees k) (ch.agrees k) (ch.agrees (k+1))

/-- The previous levels are unchanged. Higher levels are central
off the fixed part. This isolates the only level requiring a move. -/
theorem around (cut : Cut X n F D J) (oldValid : Valid M (old X) D A o)
    (v : Valid M whole F U t) (ch : Choice M X n U A B z)
    (fixed : ∀ i, ¬X i → z i = o i)
    (atN : Rule (M.level n) whole (J n) (B n) (B (n+1))) :
    Valid M whole J B z := by
  have tail := ch.tail oldValid fixed
  have rules (k) : Rule (M.level k) whole (J k) (B k) (B (k+1)) := by
    rcases lt_trichotomy k n with lt|eq|gt
    · rw [cut.earlier k lt,ch.earlier k (by omega),ch.earlier (k+1) lt]
      exact v.rules k
    · subst k; exact atN
    · have b : Data.AllNear (M.level k) z (B (k+1)) := by
        intro i j
        rw [M.next]
        exact tail (k+1) (by omega) i j
      exact centralRule (ch.keep cut oldValid k) (cut.closed k)
        (M.thin k) (M.tol k) b (ch.central k gt)
  exact ⟨ch.norm,rules,fun k i j _ _ => backward ch.norm rules tail k i j⟩

variable [Fintype V]
variable [IsIsometricSMul H H] [IsIsometricSMul Hᵐᵒᵖ H]

/-- Lemma 2.3 on all levels. The inputs are full diagrams. No
combinatorial decomposition or selection of witnesses is assumed. -/
theorem finite_move (v : Valid M whole F U t)
    (oldValid : Valid M (old X) D A o) (cut : Cut X n F D J)
    (fine : (M.level n).Fine) (size : (Finset.univ : Edges V).card ≤ (M.level n).l)
    (pre : ∀ k, k ≤ n+1 → ∀ i j, ¬X i → ¬X j → A k i j = U k i j)
    (close : ∀ i, ¬X i → dist (o i) (t i) ≤ 8*(M.level n).s) :
    ∃ z : V → H, (∀ i, ¬X i → z i = o i) ∧
      (∀ i, dist (z i) (t i) ≤ 2*(M.level n).δ) ∧
      ∀ B : Labels V H, Choice M X n U A B z → Valid M whole J B z := by
  have orig : Data.AllNear (M.level n) t (U (n+1)) := by
    intro i j
    rw [M.next]
    exact v.approx (n+1) i j trivial trivial
  have fixed (i) (hi : ¬X i) (j) (hj : ¬X j) :
      dist (ratio o i j) (U (n+1) i j) ≤ 4*(M.level n).s := by
    rw [M.next, ← pre (n+1) le_rfl i j hi hj]
    exact oldValid.approx (n+1) i j hi hj
  have data := fromRule (cut.original n) size fine (v.rules n) orig fixed close
  obtain ⟨z,hz,near,extend⟩ := Data.one_level data
  refine ⟨z,hz,near,?_⟩
  intro B ch
  have b : Data.AllNear (M.level n) z (B (n+1)) := by
    intro i j
    rw [M.next]
    exact ch.tail oldValid hz (n+1) (by omega) i j
  have eq (i) (hi : ¬X i) (j) (hj : ¬X j) : B (n+1) i j = U (n+1) i j :=
    (ch.agrees _ i j hi hj).trans (pre _ le_rfl _ _ hi hj)
  obtain ⟨pair,pattern⟩ := extend (B (n+1)) b eq
  refine around cut oldValid v ch hz ?_
  have onD := ch.keep cut oldValid n
  rw [ch.earlier n le_rfl] at onD ⊢
  exact toRule (cut.closed n) cut.all onD (v.norm n) (ch.norm (n+1)) pair pattern

end CompactLascar
end

/-! The net labels can indeed be chosen, simultaneously at all levels.
Each unordered pair receives opposite group labels. -/
noncomputable section
open scoped Classical
namespace CompactLascar

structure Nets (M : Mesh) (H : Type*) [Group H] [MetricSpace H] where
  alphabet : ℕ → Finset H
  one : ∀ k, 1 ∈ alphabet k
  inv : ∀ k h, h ∈ alphabet k → h⁻¹ ∈ alphabet k
  cover : ∀ k h, ∃ y ∈ alphabet k, dist h y ≤ (M.level k).r/4

variable {M : Mesh} {H : Type*} [Group H] [MetricSpace H]
variable {V : Type*} [LinearOrder V] {n : ℕ}
variable {X Z : V → Prop} {t z o : V → H} {U B A : Labels V H}
variable {F D J : Links V}

namespace Nets
variable (g : Nets M H)

def InAlphabet (Z : V → Prop) (U : Labels V H) :=
  ∀ k i j, Z i → Z j → U k i j ∈ g.alphabet k

def pick (k : ℕ) (h : H) : H := (g.cover k h).choose

def center (z : V → H) (k : ℕ) (i j : V) : H :=
  if i < j then g.pick k (ratio z i j)
  else if j < i then (g.pick k (ratio z j i))⁻¹ else 1

theorem center_normal (z : V → H) (k : ℕ) : Normal whole (g.center z k) := by
  constructor
  · intro i _; simp [center]
  · intro i j _ _
    rcases lt_trichotomy i j with lt|eq|gt
    · simp [center,lt,not_lt_of_ge lt.le]
    · subst j; simp [center]
    · simp [center,gt,not_lt_of_ge gt.le]

theorem center_mem (z : V → H) (k : ℕ) (i j : V) : g.center z k i j ∈ g.alphabet k := by
  unfold center
  split
  · exact (g.cover k _).choose_spec.1
  split
  · exact g.inv _ _ (g.cover k _).choose_spec.1
  · exact g.one k

def patch (X : V → Prop) (n : ℕ) (U A : Labels V H) (z : V → H) : Labels V H :=
  fun k i j => if k ≤ n then U k i j else
    if BothOld X i j then A k i j else g.center z k i j

theorem patch_mem (a : g.InAlphabet whole U) (b : g.InAlphabet (old X) A)
    (n : ℕ) (z : V → H) : g.InAlphabet whole (g.patch X n U A z) := by
  intro k i j _ _
  unfold patch
  split
  · exact a k i j trivial trivial
  split
  · next h => exact b k i j h.1 h.2
  · exact g.center_mem z k i j

variable [IsIsometricSMul H H] [IsIsometricSMul Hᵐᵒᵖ H]

theorem center_near (z : V → H) (k : ℕ) (i j : V) (ne : i ≠ j) :
    dist (ratio z i j) (g.center z k i j) ≤ (M.level k).r/4 := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [center,ite_eq_left lt]
    exact (g.cover k _).choose_spec.2
  · rw [(g.center_normal z k).2 j i trivial trivial]
    have rev : ratio z i j = (ratio z j i)⁻¹ := by simp [ratio]
    rw [rev,dist_inv_inv,center,ite_eq_left gt]
    exact (g.cover k _).choose_spec.2

theorem patch_choice (v : Valid M whole F U t) (oV : Valid M (old X) D A o)
    (pre : ∀ k, k ≤ n+1 → ∀ i j, ¬X i → ¬X j → A k i j = U k i j) (z : V → H) :
    Choice M X n U A (g.patch X n U A z) z := by
  constructor
  · intro k hk; funext i j; simp [patch,hk]
  · intro k i j a b
    by_cases h : k ≤ n
    · simp only [patch,ite_eq_left h,pre k (by omega) i j a b]
    · simp [patch,h,BothOld,a,b]
  · intro k
    by_cases q : k ≤ n
    · have eq : g.patch X n U A z k = U k := by funext i j; simp [patch,q]
      rw [eq]
      exact v.norm k
    constructor
    · intro i _
      by_cases a : X i
      · simp [patch,q,BothOld,a,(g.center_normal z k).1 i trivial]
      · simpa only [patch,ite_eq_right q,ite_eq_left (show BothOld X i i from ⟨a,a⟩)]
          using (oV.norm k).1 i a
    · intro i j _ _
      by_cases b : BothOld X i j
      · have c : BothOld X j i := ⟨b.2,b.1⟩
        simp only [patch,ite_eq_right q,ite_eq_left b,ite_eq_left c]
        exact (oV.norm k).2 i j b.1 b.2
      · have c : ¬BothOld X j i := fun a => b ⟨a.2,a.1⟩
        simp only [patch,ite_eq_right q,ite_eq_right b,ite_eq_right c]
        exact (g.center_normal z k).2 i j trivial trivial
  · intro k hk i j h ne
    have b : ¬BothOld X i j := fun a => h.elim a.1 a.2
    simp only [patch,ite_eq_right hk.not_ge,ite_eq_right b]
    exact g.center_near z k i j ne

end Nets
end CompactLascar
end

/-! Realizing the naming relations by exactly k unary functions at
level k. No functions, including at the splice, depend on the group
or on the positions of the vertices in it. -/
noncomputable section
open scoped Classical
namespace CompactLascar

abbrev Functions (V : Type*) := (k : ℕ) → Fin k → V → V

variable {V : Type*} {X : V → Prop} {f d j : Functions V} {n : ℕ}

def names (f : Functions V) : Links V := fun k a b => ∃ i, f k i a = b

def Keeps (X : V → Prop) (f : Functions V) :=
  ∀ k i a, ¬X a → ¬X (f k i a)

theorem Keeps.closed (hf : Keeps X f) (k : ℕ) : Closed X (names f k) := by
  rintro a b h g ⟨i,rfl⟩
  exact hf k i a h g

def readSlot (e : V ↪ Fin n) (i : Fin n) (a : V) : V :=
  if h : ∃ b, e b = i then h.choose else a

theorem readSlot_image (e : V ↪ Fin n) (a b : V) : readSlot e (e b) a = b := by
  have h : ∃ c, e c = e b := ⟨b,rfl⟩
  rw [readSlot,dite_eq_left h]
  exact e.injective h.choose_spec

/-- The choice on X in Lemma 5.1. Extra slots point to a itself. -/
def replaceAt (X : V → Prop) (e : V ↪ Fin n) (f d : Functions V) : Functions V :=
  fun k i a =>
    if X a then
      if k < n then f k i a
      else if h : k = n then readSlot e (Fin.cast h i) a else a
    else d k i a

structure Splice (X : V → Prop) (n : ℕ) (f d j : Functions V) : Prop where
  saved : ∀ k i a, ¬X a → j k i a = d k i a
  earlier : ∀ k, k < n → j k = f k
  full : NamesAll X (names j n)

theorem replaceAt_spec (e : V ↪ Fin n)
    (pre : ∀ k, k ≤ n+1 → ∀ i a, ¬X a → d k i a = f k i a) :
    Splice X n f d (replaceAt X e f d) := by
  constructor
  · intro k i a h
    simp [replaceAt,h]
  · intro k h
    funext i a
    by_cases x : X a
    · simp [replaceAt,x,h]
    · simp [replaceAt,x,pre k (by omega) i a x]
  · intro a b ha _
    exact ⟨e b, by simp [replaceAt,ha,readSlot_image]⟩

theorem Splice.keeps (s : Splice X n f d j) (hd : Keeps X d) : Keeps X j := by
  intro k i a h
  rw [s.saved _ _ _ h]
  exact hd _ _ _ h

theorem Splice.cut (s : Splice X n f d j) (hf : Keeps X f) (hd : Keeps X d) :
    Cut X n (names f) (names d) (names j) := by
  refine ⟨hf.closed,(s.keeps hd).closed,?_,?_,s.full⟩
  · intro k hk
    funext a b
    simp only [names,s.earlier k hk]
  · intro k a b ha _ _
    simp only [names,s.saved k _ a ha]

variable [Fintype V]

def slots (V : Type*) [Fintype V] {n : ℕ} (le : Fintype.card V ≤ n) : V ↪ Fin n :=
  (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb le)

variable {M : Mesh} {H : Type*} [Group H] [MetricSpace H]
variable [LinearOrder V] [IsIsometricSMul H H] [IsIsometricSMul Hᵐᵒᵖ H]
variable {U A : Labels V H} {t o : V → H}

/-- In each metric group the same prescribed functions work.
Quantifying over all splices allows any choice of the functions on X
above n and any enumeration of V at level n. -/
theorem finite_extension (g : Nets M H)
    (v : Valid M whole (names f) U t) (vD : Valid M (old X) (names d) A o)
    (u : g.InAlphabet whole U) (a : g.InAlphabet (old X) A)
    (hf : Keeps X f) (hd : Keeps X d) (spec : Splice X n f d j)
    (fine : (M.level n).Fine) (size : (Finset.univ : Edges V).card ≤ (M.level n).l)
    (pre : ∀ k, k ≤ n+1 → ∀ i b, ¬X i → ¬X b → A k i b = U k i b)
    (close : ∀ i, ¬X i → dist (o i) (t i) ≤ 8*(M.level n).s) :
    ∃ z : V → H, (∀ i, ¬X i → z i = o i) ∧
      (∀ i, dist (z i) (t i) ≤ 2*(M.level n).δ) ∧
      (∃ B : Labels V H, g.InAlphabet whole B ∧ Choice M X n U A B z) ∧
      ∀ B : Labels V H, Choice M X n U A B z → Valid M whole (names j) B z := by
  obtain ⟨z,fix,near,ok⟩ := finite_move v vD (spec.cut hf hd) fine size pre close
  exact ⟨z,fix,near,⟨_,g.patch_mem u a n z,g.patch_choice v vD pre z⟩,ok⟩

end CompactLascar
end

/-! Uniformity in the finite diagram and in the group. -/
noncomputable section
open scoped Classical
namespace CompactLascar

def budget (b : ℕ) := max 1 (b*b)

/-- Two consequences of s = o(δ), δ = o(r). We use only the
inequalities between positive multiples, with no explicit threshold. -/
structure Regular (M : Mesh) (l : ℕ) : Prop where
  bound : ∀ n, (M.level n).l = l
  small : ∀ c : ℝ, ∃ N : ℕ, ∀ n, N ≤ n →
    c*(M.level n).s ≤ (M.level n).δ ∧ c*(M.level n).δ ≤ (M.level n).r

variable {M : Mesh} {l : ℕ}

theorem scale_compare {a b x y : ℝ} (hp : 0 < b) (h : (a/b)*x ≤ y) : a*x ≤ b*y := by
  have aux := mul_le_mul_of_nonneg_left h hp.le
  rwa [← mul_assoc,mul_div_cancel₀ _ hp.ne'] at aux

theorem Regular.gaps (reg : Regular M l) (u : ℕ) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ p, 2 ≤ p → p ≤ u →
      2*K p*(M.level n).s ≤ (β (p-1) - β p)*(M.level n).r := by
  induction u with
  | zero => exact ⟨0,fun _ _ _ h h' => by omega⟩
  | succ u ih =>
    obtain ⟨N,hn⟩ := ih
    have hp : 0 < β u - β (u+1) := by
      apply sub_pos.mpr
      apply one_div_lt_one_div_of_lt (by positivity : (0:ℝ) < (u : ℝ) + 1)
      simp only [Nat.cast_add,Nat.cast_one]
      linarith
    obtain ⟨B,hb⟩ := reg.small (2*K (u+1)/(β u - β (u+1)))
    obtain ⟨C,hc⟩ := reg.small 1
    refine ⟨max N (max B C),?_⟩
    intro n k p lo hi
    by_cases h : p ≤ u
    · exact hn n (by omega) p lo h
    have eq : p = u+1 := by omega
    subst p
    exact scale_compare hp ((hb n (by omega)).1.trans
      (by simpa only [one_mul] using (hc n (by omega)).2))

/-- The threshold depends only on M and b, and may be chosen
before introducing the vertices, the metric group, or the labels. -/
theorem uniform_level {b : ℕ} (reg : Regular M (budget b)) :
    ∃ N : ℕ, ∀ n, N ≤ n → b ≤ n ∧ b*b ≤ (M.level n).l ∧ (M.level n).Fine := by
  obtain ⟨A,ha⟩ := reg.gaps (budget b)
  obtain ⟨B,hb⟩ := reg.small 12
  obtain ⟨C,hc⟩ := reg.small (2*L (budget b)+4)
  obtain ⟨D,hd⟩ := reg.small (8/β (budget b))
  refine ⟨max b (max A (max B (max C D))),?_⟩
  intro n h
  refine ⟨by omega,?_,?_⟩
  · rw [reg.bound]; exact le_max_right _ _
  constructor
  · rw [reg.bound]; exact ha n (by omega)
  · exact (hb n (by omega)).1
  · rw [reg.bound]; exact (hc n (by omega)).1
  · rw [reg.bound]; exact scale_compare (beta_pos _) (hd n (by omega)).2

end CompactLascar
end

/-! The actual real scales of Section 1 and existence of symmetric
finite nets. The bound l enters into the estimates only. -/
noncomputable section
open scoped Classical Topology
open Filter
namespace CompactLascar

structure Radii where
  ε : ℕ → ℝ
  pos : ∀ n, 0 < ε n
  thin : ∀ n, ε (n+1) ≤ ε n/100
  rapid : Tendsto (fun n => ε (n+1)/ε n) atTop (𝓝 0)

theorem root_bounds {r s c : ℝ} (hr : 0 < r) (hs : 0 < s) (le : c^2*s ≤ r) :
    c*s ≤ √(r*s) ∧ c*√(r*s) ≤ r := by
  have aux : c*s ≤ √(r*s) := by
    apply Real.le_sqrt_of_sq_le
    calc
      _ = (c^2*s)*s := by ring
      _ ≤ r*s := mul_le_mul_of_nonneg_right le hs.le
  refine ⟨aux,(mul_le_mul_iff_left₀ hs).mp ?_⟩
  calc
    _ = (c*s)*√(r*s) := by ring
    _ ≤ √(r*s)*√(r*s) := mul_le_mul_of_nonneg_right aux (Real.sqrt_nonneg _)
    _ = r*s := Real.mul_self_sqrt (mul_pos hr hs).le

def Radii.mesh (a : Radii) (l : ℕ) : Mesh where
  level := fun n => ⟨a.ε n,a.ε (n+1),√(a.ε n * a.ε (n+1)),l,a.pos n,a.pos _⟩
  next := fun _ => rfl
  thin := by
    intro n
    change 100*a.ε (n+1) ≤ a.ε n
    linarith only [a.thin n]
  tol := by
    intro n
    exact (root_bounds (c := 4) (a.pos n) (a.pos (n+1))
      (by linarith only [a.thin n,a.pos (n+1)])).1

theorem Radii.regular (a : Radii) (l : ℕ) : Regular (a.mesh l) l := by
  refine ⟨fun _ => rfl,?_⟩
  intro c
  have cp : 0 < c^2 + 1 := by positivity
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp a.rapid (1/(c^2 + 1)) (by positivity)
  refine ⟨N,?_⟩
  intro n hn
  have h := hN n hn
  change dist (a.ε (n+1)/a.ε n) 0 < 1/(c^2+1) at h
  rw [Real.dist_eq,sub_zero,abs_of_pos (div_pos (a.pos _) (a.pos _)),
      div_lt_div_iff₀ (a.pos n) cp] at h
  have le : c^2*a.ε (n+1) ≤ a.ε n := by linarith only [h,a.pos (n+1)]
  exact root_bounds (c := c) (a.pos n) (a.pos (n+1)) le

theorem finite_symmetric_net (H : Type*) [Group H] [MetricSpace H] [CompactSpace H]
    {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset H, 1 ∈ S ∧ (∀ h ∈ S, h⁻¹ ∈ S) ∧ ∀ h, ∃ y ∈ S, dist h y ≤ r := by
  obtain ⟨t,_,finite,cover⟩ := finite_cover_balls_of_compact
    (isCompact_univ (X := H)) hr
  let s := finite.toFinset
  refine ⟨insert 1 (s ∪ s.image (fun h => h⁻¹)), by simp,?_,?_⟩
  · intro h hx
    simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_image] at hx ⊢
    rcases hx with rfl|ht|⟨y,hy,rfl⟩
    · exact Or.inl inv_one
    · exact Or.inr (Or.inr ⟨h,ht,rfl⟩)
    · exact Or.inr (Or.inl (by simpa only [inv_inv] using hy))
  · intro h
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (cover (Set.mem_univ h))
    obtain ⟨ht,hb⟩ := Set.mem_iUnion.mp hy
    have mem : y ∈ s := finite.mem_toFinset.mpr ht
    exact ⟨y,Finset.mem_insert_of_mem (Finset.mem_union_left _ mem), (Metric.mem_ball.mp hb).le⟩

theorem nets_exist (M : Mesh) (H : Type*) [Group H] [MetricSpace H] [CompactSpace H] :
    Nonempty (Nets M H) := by
  choose alph ok using fun k => finite_symmetric_net H
    (show 0 < (M.level k).r/4 from div_pos (M.level k).rp (by norm_num))
  exact ⟨⟨alph,fun k => (ok k).1,fun k => (ok k).2.1,fun k => (ok k).2.2⟩⟩

end CompactLascar
end

/-! Assembly of the statements, in the order of quantifiers of the
finite extension lemma. -/
noncomputable section
open scoped Classical
namespace CompactLascar
universe u v

/-- Lemma 2.3. Here b is the number of vertices. The first conjunct
constructs the functions. The second allows *every* permitted choice
of these functions, in every group. It gives suitable positions and
a choice of labels and verifies every admissibility test for *any*
choice of labels satisfying the stated centrality and agreement. -/
theorem lemma_2_3 (a : Radii) (b : ℕ) :
    let M := a.mesh (budget b)
    ∃ N : ℕ, ∀ n, N ≤ n →
      ∀ (V : Type u) [Fintype V] [LinearOrder V], Fintype.card V = b →
      ∀ (X : V → Prop) (f d : Functions V), Keeps X f → Keeps X d →
      (∀ k, k ≤ n+1 → ∀ i x, ¬X x → d k i x = f k i x) →
      (∃ j, Splice X n f d j) ∧
      ∀ (j : Functions V), Splice X n f d j →
      ∀ (H : Type v) [Group H] [MetricSpace H]
        [IsIsometricSMul H H] [IsIsometricSMul Hᵐᵒᵖ H]
        (g : Nets M H) (U A : Labels V H) (t o : V → H),
        Valid M whole (names f) U t → Valid M (old X) (names d) A o →
        g.InAlphabet whole U → g.InAlphabet (old X) A →
        (∀ k, k ≤ n+1 → ∀ x y, ¬X x → ¬X y → A k x y = U k x y) →
        (∀ x, ¬X x → dist (o x) (t x) ≤ 8*a.ε (n+1)) →
        ∃ z : V → H, (∀ x, ¬X x → z x = o x) ∧
          (∀ x, dist (z x) (t x) ≤ 2*√(a.ε n * a.ε (n+1))) ∧
          (∃ B : Labels V H, g.InAlphabet whole B ∧ Choice M X n U A B z) ∧
          ∀ B : Labels V H, Choice M X n U A B z → Valid M whole (names j) B z := by
  intro M
  obtain ⟨N,hN⟩ := uniform_level (b := b) (a.regular _)
  refine ⟨N,?_⟩
  intro n hn V _ _ hv X f d hf hd same
  obtain ⟨le,cap,fine⟩ := hN n hn
  constructor
  · have small : Fintype.card V ≤ n := hv.le.trans le
    exact ⟨_,replaceAt_spec (slots V small) same⟩
  intro j spec H _ _ _ _ g U A t o valid oldV mem oldMem pre close
  have size : (Finset.univ : Edges V).card ≤ (M.level n).l := by
    rw [Finset.card_univ,Fintype.card_prod,hv]
    exact cap
  exact finite_extension g valid oldV mem oldMem hf hd spec fine size pre close

end CompactLascar
end

#print axioms CompactLascar.Data.join
#print axioms CompactLascar.Data.one_level
#print axioms CompactLascar.nets_exist
#print axioms CompactLascar.lemma_2_3

/-! Compact pair codes. Here the alphabet at i,n is regarded as a
finite subspace of H i. It carries the discrete topology. -/
noncomputable section
open scoped Classical Topology
open Filter
namespace CompactLascar

theorem Mesh.small_r (M : Mesh) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n, N ≤ n → (M.level n).r < c := by
  have bound (n : ℕ) : ((n : ℝ)+1)*(M.level n).r ≤ (M.level 0).r := by
    induction n with
    | zero => simp
    | succ n ih =>
      have a : 2*(M.level n).s ≤ (M.level n).r := by
        linarith only [M.thin n,(M.level n).sp]
      rw [Nat.cast_succ,← M.next n]
      apply le_trans _ ih
      have aux := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (n : ℝ)+1)
      linarith only [aux,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (M.level n).sp.le]
  obtain ⟨N,hN⟩ := exists_nat_gt ((M.level 0).r/c)
  refine ⟨N,?_⟩
  intro n hn
  have le : (N : ℝ) < (n : ℝ)+1 := lt_add_of_le_of_pos (by exact_mod_cast hn) zero_lt_one
  have a := (div_lt_iff₀ hc).mp (hN.trans le)
  exact (mul_lt_mul_iff_right₀ (by positivity : 0 < (n : ℝ)+1)).mp ((bound n).trans_lt a)

variable {M : Mesh} {G I : Type*} {H : I → Type*}
variable [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]

abbrev Word {I : Type*} (H : I → Type*) := ∀ i, ℕ → H i
abbrev FamilyNets (M : Mesh) {I : Type*} (H : I → Type*)
    [∀ i, Group (H i)] [∀ i, MetricSpace (H i)] := ∀ i, Nets M (H i)
abbrev Maps (G : Type*) {I : Type*} (H : I → Type*) [Group G]
    [∀ i, Group (H i)] := ∀ i, G →* H i

def Y (g : FamilyNets M H) (π : Maps G H) : Set (Word H × G) :=
  {p | (∀ i n, p.1 i n ∈ (g i).alphabet n) ∧
    ∀ i n, dist (π i p.2) (p.1 i n) ≤ 4*(M.level n).r}

variable {g : FamilyNets M H} {π : Maps G H}

omit [TopologicalSpace G] in
theorem word_unique {p q : Word H × G} (hp : p ∈ Y g π) (hq : q ∈ Y g π)
    (e : p.1 = q.1) (i : I) : π i p.2 = π i q.2 := by
  by_contra ne
  have h := dist_pos.mpr ne
  obtain ⟨N,hN⟩ := M.small_r (c := dist (π i p.2) (π i q.2)/8)
    (div_pos h (by norm_num))
  have t := hp.2 i N
  rw [e] at t
  linarith only [t,hq.2 i N,hN N le_rfl,
    dist_triangle_right (π i p.2) (π i q.2) (q.1 i N)]

theorem compact_Y [CompactSpace G] (g : FamilyNets M H)
    (hc : ∀ i, Continuous (π i)) : IsCompact (Y g π) := by
  let S : Set (Word H) := Set.univ.pi fun i =>
    Set.univ.pi fun n => ((g i).alphabet n : Set (H i))
  have comp : IsCompact S := isCompact_univ_pi fun i =>
    isCompact_univ_pi fun n => ((g i).alphabet n).finite_toSet.isCompact
  let R : Set (Word H × G) :=
    {p | ∀ i n, dist (π i p.2) (p.1 i n) ≤ 4*(M.level n).r}
  have closed : IsClosed R := by
    simp only [R,Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun n => isClosed_le ?_ continuous_const
    exact ((hc i).comp continuous_snd).dist
      ((continuous_apply n).comp ((continuous_apply i).comp continuous_fst))
  have e : Y g π = (S ×ˢ (Set.univ : Set G)) ∩ R := by
    ext p
    simp [Y,R,S,Set.mem_pi]
  rw [e]
  exact (comp.prod isCompact_univ).inter_right closed

/-- The hypothesis on the common kernel is the conclusion of
Lemma 3.1(ii). No connectedness or metrizability of G is used. -/
theorem disconnected_Y [IsTopologicalGroup G] (g : FamilyNets M H)
    (ker : IsTotallyDisconnected {u | ∀ i, π i u = 1}) :
    IsTotallyDisconnected (Y g π) := by
  intro S sub con p hp q hq
  have fixed {a b : Word H × G} (ha : a ∈ S) (hb : b ∈ S) : a.1 = b.1 := by
    funext i n
    let f : Word H × G → H i := fun z => z.1 i n
    have cf : Continuous f :=
      (continuous_apply n).comp ((continuous_apply i).comp continuous_fst)
    have t : IsTotallyDisconnected ((g i).alphabet n : Set (H i)) :=
      totallyDisconnectedSpace_subtype_iff.mp inferInstance
    have incl : f '' S ⊆ ((g i).alphabet n : Set (H i)) := by
      rintro _ ⟨a,h,rfl⟩
      exact (sub h).1 i n
    exact t _ incl (con.image _ cf.continuousOn) ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  let f : Word H × G → G := fun z => p.2⁻¹ * z.2
  have cf : Continuous f := continuous_const.mul continuous_snd
  have incl : f '' S ⊆ {u | ∀ i, π i u = 1} := by
    rintro _ ⟨a,h,rfl⟩ i
    change π i (p.2⁻¹ * a.2) = 1
    rw [map_mul,map_inv,word_unique (sub hp) (sub h) (fixed hp h) i,inv_mul_cancel]
  have eq : p.2⁻¹ * p.2 = p.2⁻¹ * q.2 :=
    ker _ incl (con.image _ cf.continuousOn) ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
  exact Prod.ext (fixed hp hq) (mul_left_cancel eq)

end CompactLascar
end

/-! Clopen predicates and finite information, Lemma 4.2(ii)-(iii). -/
noncomputable section
open scoped Classical Topology
open Filter
namespace CompactLascar

variable {M : Mesh} {G I : Type*} {H : I → Type*}
variable [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]

def Marker (g : FamilyNets M H) (π : Maps G H) :=
  {C : Set (Y g π) // IsClopen C}

variable {g : FamilyNets M H} {π : Maps G H} {p : Word H × G}

def Holds (c : Marker g π) (p : Word H × G) :=
  ∃ hp : p ∈ Y g π, (⟨p,hp⟩ : Y g π) ∈ c.val

theorem holds_at (c : Marker g π) (hp : p ∈ Y g π) :
    Holds c p ↔ (⟨p,hp⟩ : Y g π) ∈ c.val :=
  ⟨fun ⟨_,hc⟩ => hc, fun h => ⟨hp,h⟩⟩

theorem force [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
    (hc : ∀ i, Continuous (π i)) (ker : IsTotallyDisconnected {u | ∀ i, π i u = 1})
    (hp : p ∈ Y g π) {W : Set G} (h : W ∈ 𝓝 p.2) :
    ∃ c : Marker g π, Holds c p ∧ ∀ q, Holds c q → q.2 ∈ W := by
  let : CompactSpace (Y g π) := isCompact_iff_compactSpace.mp (compact_Y g hc)
  let : TotallyDisconnectedSpace (Y g π) :=
    totallyDisconnectedSpace_subtype_iff.mpr (disconnected_Y g ker)
  let a : Y g π := ⟨p,hp⟩
  let f : Y g π → G := fun b => b.val.2
  have cf : Continuous f := continuous_snd.comp continuous_subtype_val
  have hn : f ⁻¹' W ∈ 𝓝 a := cf.continuousAt.preimage_mem_nhds h
  obtain ⟨C,⟨ha,cl⟩,incl⟩ := (nhds_basis_clopen a).mem_iff.mp hn
  refine ⟨⟨C,cl⟩,⟨hp,ha⟩,?_⟩
  rintro q ⟨hq,hqC⟩
  exact incl (show (⟨q,hq⟩ : Y g π) ∈ C from hqC)

omit [∀ i, Group (H i)] in
theorem word_window {w : Word H} {U : Set (Word H)} (hU : U ∈ 𝓝 w) :
    ∃ (J : Finset I) (m : ℕ), ∀ v : Word H,
      (∀ i ∈ J, ∀ k, k ≤ m → v i k = w i k) → v ∈ U := by
  rw [nhds_pi] at hU
  obtain ⟨J,t,ht,sub⟩ := Filter.mem_pi'.mp hU
  have single (i : I) : ∃ m : ℕ, ∀ v : ℕ → H i,
      (∀ k, k ≤ m → v k = w i k) → v ∈ t i := by
    have h := ht i
    rw [nhds_pi] at h
    obtain ⟨K,W,hW,inc⟩ := Filter.mem_pi'.mp h
    refine ⟨K.sup id,?_⟩
    intro v e
    apply inc
    intro k hk
    change v k ∈ W k
    rw [e k (Finset.le_sup (f := id) (Finset.mem_coe.mp hk))]
    exact mem_of_mem_nhds (hW k)
  choose m hm using single
  refine ⟨J,J.sup m,?_⟩
  intro v e
  exact sub fun i hi => hm i (v i) fun k le =>
    e i hi k (le.trans (Finset.le_sup (f := m) (Finset.mem_coe.mp hi)))

theorem preserve (c : Marker g π) (hp : p ∈ Y g π) :
    ∃ (J : Finset I) (m : ℕ) (W : Set G), W ∈ 𝓝 p.2 ∧
      ∀ q ∈ Y g π, q.2 ∈ W → (∀ i ∈ J, ∀ k, k ≤ m → q.1 i k = p.1 i k) →
        (Holds c q ↔ Holds c p) := by
  let a : Y g π := ⟨p,hp⟩
  let T : Set (Y g π) := {b | b ∈ c.val ↔ a ∈ c.val}
  have t : T ∈ 𝓝 a := by
    by_cases h : a ∈ c.val
    · simpa [T,h] using c.property.isOpen.mem_nhds h
    · have h' : a ∈ (c.val)ᶜ := h
      have eq : T = (c.val)ᶜ := by ext b; simp [T,h]
      rw [eq]
      exact c.property.compl.isOpen.mem_nhds h'
  obtain ⟨O,hO,incl⟩ := (mem_nhds_subtype (Y g π) a T).mp t
  change O ∈ 𝓝 (p.1,p.2) at hO
  obtain ⟨U,hU,W,hW,rect⟩ := mem_nhds_prod_iff.mp hO
  obtain ⟨J,m,box⟩ := word_window (w := p.1) hU
  refine ⟨J,m,W,hW,?_⟩
  intro q hq hqW e
  rw [holds_at c hq,holds_at c hp]
  exact incl (show (⟨q,hq⟩ : Y g π) ∈ Subtype.val ⁻¹' O from rect ⟨box _ e,hqW⟩)

end CompactLascar
end

/-! Simultaneous lifting in finitely many coordinates. -/
noncomputable section
open scoped Classical Topology
open Filter
namespace CompactLascar

variable {G I : Type*} {H : I → Type*} [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]

def project (π : Maps G H) (J : Finset I) : G →* ((i : J) → H i.val) where
  toFun := fun x i => π i.val x
  map_one' := by ext i; exact map_one _
  map_mul' := by intro x y; ext i; exact map_mul _ _ _

def OpenProjections (π : Maps G H) : Prop :=
  ∀ J : Finset I, IsOpenMap (project π J)

/-- The open map assertion also works for a projection from a
disconnected compact group whose image is only an open subgroup. -/
theorem open_of_open_range [CompactSpace G] [IsTopologicalGroup G]
    {K : Type*} [Group K] [TopologicalSpace K] [T2Space K]
    (f : G →* K) (cf : Continuous f) (orange : IsOpen (Set.range f)) :
    IsOpenMap f := by
  intro U hU
  let S := f ⁻¹' (f '' U)
  have os : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨y,hy,e⟩
    let g : G → G := fun z => y*x⁻¹*z
    have cg : Continuous g := continuous_const.mul continuous_id
    have a : g x ∈ U := by simpa [g,mul_assoc] using hy
    have a' : g ⁻¹' U ∈ 𝓝 x := cg.continuousAt.preimage_mem_nhds (hU.mem_nhds a)
    refine mem_of_superset a' ?_
    intro z h
    exact ⟨g z,h,by simp only [g,map_mul,map_inv,e,mul_inv_cancel,one_mul]⟩
  have cs : IsClosed (f '' Sᶜ) := (os.isClosed_compl.isCompact.image cf).isClosed
  have eq : f '' U = Set.range f ∩ (f '' Sᶜ)ᶜ := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨x,rfl⟩,?_⟩
      rintro ⟨y,hy,e⟩
      exact hy ⟨x,hx,e.symm⟩
    · rintro ⟨⟨x,rfl⟩,h⟩
      by_contra q
      exact h ⟨x,q,rfl⟩
  rw [eq]
  exact orange.inter cs.isOpen_compl

theorem open_projections_of_range [CompactSpace G] [IsTopologicalGroup G]
    {π : Maps G H} (hc : ∀ i, Continuous (π i))
    (ho : ∀ J : Finset I, IsOpen (Set.range (project π J))) :
    OpenProjections π := fun J => open_of_open_range (project π J)
      (continuous_pi fun i => hc i.val) (ho J)

variable {M : Mesh} {l : ℕ} {π : Maps G H}

theorem Regular.ball (reg : Regular M l) {K : Type*} [MetricSpace K]
    {p : K} {W : Set K} (h : W ∈ 𝓝 p) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ y, dist y p ≤ 2*(M.level n).δ → y ∈ W := by
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨A,ha⟩ := M.small_r (show 0 < r/2 from half_pos pos)
  obtain ⟨B,hb⟩ := reg.small 1
  refine ⟨max A B,?_⟩
  intro n hn y hy
  exact sub (Metric.mem_ball.mpr (by linarith only [hy,ha n (by omega),(hb n (by omega)).2]))

theorem Regular.liftAt (reg : Regular M l) (op : OpenProjections π)
    (J : Finset I) {p : G} {W : Set G} (h : W ∈ 𝓝 p) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ u : (i : J) → H i.val,
    (∀ i, dist (u i) (π i.val p) ≤ 2*(M.level n).δ) →
      ∃ z ∈ W, ∀ i : J, π i.val z = u i := by
  have near := (op J).image_mem_nhds h
  rw [nhds_pi] at near
  obtain ⟨K,F,hF,inc⟩ := Filter.mem_pi'.mp near
  choose N hn using fun i => reg.ball (hF i)
  refine ⟨K.sup N,?_⟩
  intro n le u hu
  obtain ⟨z,hz,e⟩ := inc (show u ∈ Set.pi (↑K) F from
    fun i hi => hn i n ((Finset.le_sup (f := N) (Finset.mem_coe.mp hi)).trans le) _ (hu i))
  exact ⟨z,hz,fun i => congrFun e i⟩

end CompactLascar
end

/-! The range of every finite product projection is open when the
image covers the product of the open identity components. -/
noncomputable section
open scoped Classical Topology
open Filter
namespace CompactLascar

variable {G I : Type*} {H : I → Type*} [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]

def Independent (π : Maps G H) : Prop :=
  ∀ u : (i : I) → H i, (∀ i, u i ∈ connectedComponent (1 : H i)) →
    ∃ x : G, x ∈ connectedComponent (1 : G) ∧ ∀ i, π i x = u i

theorem open_projections_of_components [CompactSpace G] [IsTopologicalGroup G]
    [∀ i, IsTopologicalGroup (H i)] {π : Maps G H}
    (hc : ∀ i, Continuous (π i)) (ho : ∀ i, IsOpen (connectedComponent (1 : H i)))
    (full : Independent π) : OpenProjections π := by
  apply open_projections_of_range hc
  intro J
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,rfl⟩
  let W : Set ((i : J) → H i.val) :=
    {v | ∀ i : J, (π i.val x)⁻¹ * v i ∈ connectedComponent (1 : H i.val)}
  have op : IsOpen W := by
    simp only [W,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (ho i.val).preimage
      (continuous_const.mul (continuous_apply i))
  have mem : project π J x ∈ W := by
    intro i
    change (π i.val x)⁻¹ * π i.val x ∈ connectedComponent (1 : H i.val)
    rw [inv_mul_cancel]; exact mem_connectedComponent
  refine mem_of_superset (op.mem_nhds mem) ?_
  intro v hv
  let u : (i : I) → H i :=
    fun i => if h : i ∈ J then (π i x)⁻¹ * v ⟨i,h⟩ else 1
  have inC (i : I) : u i ∈ connectedComponent (1 : H i) := by
    by_cases h : i ∈ J
    · simp only [u,dite_eq_left h]
      exact hv ⟨i,h⟩
    simp only [u,dite_eq_right h]
    exact mem_connectedComponent
  obtain ⟨y,_,e⟩ := full u inC
  refine ⟨x*y,?_⟩
  funext i
  change π i.val (x*y) = v i
  rw [map_mul,e i.val]
  simp [u,i.property]
end CompactLascar
end

#print axioms CompactLascar.open_projections_of_components

/-! Completing all the coordinates not prescribed by the finite language. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {M : Mesh} {V H : Type*} [LinearOrder V] [Group H] [MetricSpace H]
variable {X Z : V → Prop} {d j : Functions V} {A : Labels V H} {t z : V → H}
variable {F : Links V}

theorem Valid.ratios (v : Valid M Z F A t)
    (e : ∀ x y, Z x → Z y → ratio z x y = ratio t x y) :
    Valid M Z F A z := by
  refine ⟨v.norm,v.rules,?_⟩
  intro k x y a b
  rw [e _ _ a b]
  exact v.approx k x y a b

theorem Valid.agrees (v : Valid M (old X) (names d) A t)
    (e : ∀ k i x, ¬X x → j k i x = d k i x) :
    Valid M (old X) (names j) A t := by
  refine ⟨v.norm,?_,v.approx⟩
  intro k
  apply (v.rules k).transfer _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  intro a b ha _ _
  simp only [names,e k _ a ha]

namespace Nets
variable (g : Nets M H)

def pad (X : V → Prop) (A : Labels V H) (z : V → H) : Labels V H :=
  fun k i j => if BothOld X i j then A k i j else g.center z k i j

theorem pad_old (k : ℕ) (i b : V) (hi : ¬X i) (hb : ¬X b) :
    g.pad X A z k i b = A k i b := by
  simp [pad,BothOld,hi,hb]

theorem pad_mem (a : g.InAlphabet (old X) A) (z : V → H) :
    g.InAlphabet whole (g.pad X A z) := by
  intro k i b _ _
  unfold pad
  split
  · next h => exact a k i b h.1 h.2
  · exact g.center_mem z k i b

theorem pad_normal (v : Valid M (old X) (names j) A z) (k : ℕ) :
    Normal whole (g.pad X A z k) := by
  constructor
  · intro i _
    by_cases b : X i
    · simp [pad,BothOld,b,(g.center_normal z k).1 i trivial]
    · rw [g.pad_old k i i b b]; exact (v.norm k).1 i b
  · intro a c _ _
    by_cases b : BothOld X a c
    · rw [g.pad_old k c a b.2 b.1,g.pad_old k a c b.1 b.2]
      exact (v.norm k).2 a c b.1 b.2
    have t : ¬BothOld X c a := fun h => b ⟨h.2,h.1⟩
    simp only [pad,ite_eq_right b,ite_eq_right t]
    exact (g.center_normal z k).2 a c trivial trivial

variable [IsIsometricSMul H H] [IsIsometricSMul Hᵐᵒᵖ H]

theorem pad_valid (v : Valid M (old X) (names j) A z) (cl : Keeps X j) :
    Valid M whole (names j) (g.pad X A z) z := by
  have central (k i b) (x : X i ∨ X b) (h : i ≠ b) :
      dist (ratio z i b) (g.pad X A z k i b) ≤ (M.level k).r/4 := by
    have q : ¬BothOld X i b := fun y => x.elim y.1 y.2
    rw [pad,ite_eq_right q]
    exact g.center_near z k i b h
  have near (k i b) :
      dist (ratio z i b) (g.pad X A z k i b) ≤ 4*(M.level k).r := by
    by_cases e : i = b
    · subst b
      rw [(g.pad_normal v k).1 i trivial]
      simp only [ratio,inv_mul_cancel,dist_self]
      linarith only [(M.level k).rp]
    by_cases x : X i ∨ X b
    · linarith only [central k i b x e,(M.level k).rp]
    have h : BothOld X i b := ⟨fun u => x (.inl u),fun u => x (.inr u)⟩
    rw [g.pad_old k i b h.1 h.2]
    exact v.approx k i b h.1 h.2
  refine ⟨g.pad_normal v,?_,fun k i b _ _ => near k i b⟩
  intro k
  apply centralRule _ (cl.closed k) (M.thin k) (M.tol k) _ (central k)
  · exact (v.rules k).transfer (fun _ _ _ _ _ => Iff.rfl)
      (g.pad_old k) (g.pad_old (k+1))
  · intro i b
    rw [M.next]
    exact near (k+1) i b

end Nets
end CompactLascar
end

/-! Simultaneous diagrams. The functions are shared, independently of i.
The truth value of each clopen predicate is calculated from the pair code.
A finite language can be enlarged to one given by a Prefix. -/
noncomputable section
open scoped Classical Topology
open Filter
namespace CompactLascar

abbrev Many (V : Type*) {I : Type*} (H : I → Type*) := ∀ i, Labels V (H i)

structure Prefix (I C : Type*) where
  level : ℕ
  active : Finset I
  tests : Finset C

def Prefix.Refines {I C : Type*} (E' E : Prefix I C) :=
  E.level ≤ E'.level ∧ E.active ⊆ E'.active ∧ E.tests ⊆ E'.tests

variable {V G I : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {U A : Many V H} {f d : Functions V} {t o : V → G} {Z X : V → Prop}

def code (U : Many V H) (t : V → G) (x y : V) : Word H × G :=
  (fun i k => U i k x y,ratio t x y)

def coord (π : Maps G H) (t : V → G) (i : I) : V → H i := fun x => π i (t x)

omit [∀ i, MetricSpace (H i)] in
theorem coord_ratio (π : Maps G H) (t : V → G) (i : I) (x y : V) :
    ratio (coord π t i) x y = π i (ratio t x y) := by simp [coord,ratio]

variable [LinearOrder V]

structure Diagram (g : FamilyNets M H) (π : Maps G H)
    (Z : V → Prop) (f : Functions V) (U : Many V H) (t : V → G) : Prop where
  valid : ∀ i, Valid M Z (names f) (U i) (coord π t i)
  mem : ∀ i, (g i).InAlphabet Z (U i)

theorem Diagram.belongs (m : Diagram g π Z f U t) {x y : V} (a : Z x) (b : Z y) :
    code U t x y ∈ Y g π := by
  refine ⟨fun i k => m.mem i k x y a b,?_⟩
  intro i k
  have h := (m.valid i).approx k x y a b
  rw [coord_ratio] at h
  exact h

omit [LinearOrder V] [∀ i, MetricSpace (H i)] [∀ i, Group (H i)] in
theorem code_move (U : Many V H) (t : V → G) (b : G) (x y : V) :
    code U (move b t) x y = code U t x y := by
  simp [code,move,ratio,mul_assoc]

theorem Diagram.translate (m : Diagram g π Z f U t) (b : G) :
    Diagram g π Z f U (move b t) := by
  refine ⟨fun i => (m.valid i).ratios ?_,m.mem⟩
  intro x y _ _
  rw [coord_ratio,coord_ratio]
  simp [ratio,move,mul_assoc]

theorem old_close {n : ℕ} (m : Diagram g π whole f U t)
    (v : Diagram g π (old X) d A o) (i : I) {x : V} (hx : ¬X x)
    (eq : o x = t x) (h : ∀ y, ¬X y → A i (n+1) x y = U i (n+1) x y)
    [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)] :
    ∀ y, ¬X y → dist (coord π o i y) (coord π t i y) ≤ 8*(M.level n).s := by
  intro y hy
  rw [M.next]
  have a := (m.valid i).approx (n+1) x y trivial trivial
  have b := (v.valid i).approx (n+1) x y hx hy
  rw [h y hy] at b
  have c := point_dist (coord π o i) (coord π t i) x y
  have u : coord π o i x = coord π t i x := congrArg (π i) eq
  rw [u,dist_self] at c
  linarith only [a,b,c,dist_triangle_right
    (ratio (coord π o i) x y) (ratio (coord π t i) x y) (U i (n+1) x y)]

variable [TopologicalSpace G]

/-- Agreement up to a finite list of symbol families, including every
label for the selected coordinates and levels. -/
structure Agree (E : Prefix I (Marker g π)) (Z : V → Prop)
    (f : Functions V) (U : Many V H) (t : V → G)
    (d : Functions V) (A : Many V H) (o : V → G) : Prop where
  funcs : ∀ k, k ≤ E.level → ∀ j x, Z x → d k j x = f k j x
  labels : ∀ i ∈ E.active, ∀ k, k ≤ E.level → ∀ x y, Z x → Z y → A i k x y = U i k x y
  tests : ∀ c ∈ E.tests, ∀ x y, Z x → Z y → (Holds c (code A o x y) ↔ Holds c (code U t x y))

/-- In addition to the shared functions, every label and the group
difference on an old pair must stay the same. This implies agreement
for every clopen predicate on that pair. -/
structure Extends (X : V → Prop) (d : Functions V) (A : Many V H) (o : V → G)
    (j : Functions V) (B : Many V H) (z : V → G) : Prop where
  funcs : ∀ k i x, ¬X x → j k i x = d k i x
  pairs : ∀ x y, ¬X x → ¬X y → code B z x y = code A o x y

omit [LinearOrder V] in
theorem Agree.shift {E : Prefix I (Marker g π)} (h : Agree E Z f U t d A o) (b : G) :
    Agree E Z f U t d A (move b o) := by
  refine ⟨h.funcs,h.labels,?_⟩
  intro c hc x y a q
  rw [code_move]
  exact h.tests c hc x y a q

omit [TopologicalSpace G] [LinearOrder V] [∀ i, MetricSpace (H i)] [∀ i, Group (H i)] in
theorem Extends.unshift {j : Functions V} {B : Many V H} {z : V → G} {b : G}
    (h : Extends X d A (move b o) j B z) : Extends X d A o j B z := by
  refine ⟨h.funcs,?_⟩
  intro x y a q
  rw [h.pairs x y a q,code_move]

end CompactLascar
end

/-! Reducing a finite collection of observations to open neighborhoods
of the individual coordinates in G and a common finite label prefix. -/
noncomputable section
open scoped Classical Topology
open Filter
namespace CompactLascar
variable {V G I : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {U : Many V H} {f : Functions V} {t : V → G}

theorem rectangle {x y : V} {W : Set G} (h : W ∈ 𝓝 (ratio t x y)) :
    ∃ R : V → Set G, (∀ b, R b ∈ 𝓝 (t b)) ∧
      ∀ u : V → G, (∀ b, u b ∈ R b) → ratio u x y ∈ W := by
  let q : G × G → G := fun a => a.1⁻¹ * a.2
  have cq : Continuous q := continuous_fst.inv.mul continuous_snd
  have a : q ⁻¹' W ∈ 𝓝 (t x,t y) := cq.continuousAt.preimage_mem_nhds h
  obtain ⟨D,d,E,e,hde⟩ := mem_nhds_prod_iff.mp a
  let R : V → Set G := fun b =>
    (if b = x then D else Set.univ) ∩ (if b = y then E else Set.univ)
  refine ⟨R,?_,?_⟩
  · intro b
    apply inter_mem
    · by_cases eq : b = x
      · subst b; simpa using d
      · simp [eq]
    · by_cases eq : b = y
      · subst b; simpa using e
      · simp [eq]
  intro u hu
  have dx : u x ∈ D := by simpa using (hu x).1
  have ey : u y ∈ E := by simpa using (hu y).2
  exact hde (show (u x,u y) ∈ D ×ˢ E from ⟨dx,ey⟩)

variable [LinearOrder V]

theorem protect_one (m : Diagram g π whole f U t)
    (a : Marker g π × V × V) :
    ∃ (J : Finset I) (l : ℕ) (W : V → Set G), (∀ x, W x ∈ 𝓝 (t x)) ∧
    ∀ (B : Many V H) (z : V → G), code B z a.2.1 a.2.2 ∈ Y g π →
      (∀ x, z x ∈ W x) →
      (∀ i ∈ J, ∀ k, k ≤ l → B i k a.2.1 a.2.2 = U i k a.2.1 a.2.2) →
      (Holds a.1 (code B z a.2.1 a.2.2) ↔ Holds a.1 (code U t a.2.1 a.2.2)) := by
  rcases a with ⟨c,x,y⟩
  obtain ⟨J,l,R,hR,ok⟩ :=
    preserve c (m.belongs (x := x) (y := y) trivial trivial)
  obtain ⟨W,hw,pairs⟩ := rectangle (t := t) (x := x) (y := y) hR
  exact ⟨J,l,W,hw,fun B z valid near pre => ok _ valid (pairs z near) pre⟩

variable [Fintype V]

theorem protect (m : Diagram g π whole f U t) (E : Prefix I (Marker g π)) :
    ∃ (J : Finset I) (l : ℕ) (W : V → Set G),
      E.level ≤ l ∧ E.active ⊆ J ∧ (∀ x, W x ∈ 𝓝 (t x)) ∧
      ∀ j B z, Diagram g π whole j B z → (∀ x, z x ∈ W x) →
      (∀ k, k ≤ l → j k = f k) →
      (∀ i ∈ J, ∀ k, k ≤ l → B i k = U i k) →
      Agree E whole f U t j B z := by
  let S : Finset (Marker g π × V × V) := E.tests ×ˢ (Finset.univ ×ˢ Finset.univ)
  choose J l W hw resp using protect_one m
  refine ⟨E.active ∪ S.biUnion J,max E.level (S.sup l),
    fun x => ⋂ a ∈ S, W a x, le_max_left _ _,Finset.subset_union_left,?_,?_⟩
  · intro x
    exact (biInter_finset_mem S).mpr fun a _ => hw a x
  intro j B z v near funcs labels
  constructor
  · intro k hk i x _
    rw [funcs k (le_max_of_le_left hk)]
  · intro i hi k hk x y _ _
    rw [labels i (Finset.mem_union_left _ hi) k (le_max_of_le_left hk)]
  intro c hc x y _ _
  let a := (c,x,y)
  have ha : a ∈ S := by simp [a,S,hc]
  apply resp a B z (v.belongs trivial trivial)
  · exact fun b => Set.mem_iInter₂.mp (near b) a ha
  · intro i hi k hk
    have h : i ∈ E.active ∪ S.biUnion J :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)
    rw [labels i h k (le_max_of_le_right (hk.trans (Finset.le_sup (f := l) ha)))]

end CompactLascar
end

/-! Applying the metric result in a finite family using one and the
same array of unary functions, then lifting the resulting positions. -/
noncomputable section
open scoped Classical Topology
open Filter
namespace CompactLascar

variable {V G I : Type*} {H : I → Type*} {M : Mesh} {l n : ℕ}
variable [Group G] [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {U A : Many V H} {f d j : Functions V} {t o : V → G} {X : V → Prop}
variable {W : V → Set G} {J : Finset I}

def Lifts (M : Mesh) (π : Maps G H) (J : Finset I) (n : ℕ)
    (t : V → G) (W : V → Set G) :=
  ∀ x, ∀ u : (i : J) → H i.val,
    (∀ i, dist (u i) (π i.val (t x)) ≤ 2*(M.level n).δ) →
      ∃ h ∈ W x, ∀ i : J, π i.val h = u i

theorem lift_level [TopologicalSpace G] [Fintype V] (reg : Regular M l)
    (op : OpenProjections π) (J : Finset I) (hw : ∀ x, W x ∈ 𝓝 (t x)) :
    ∃ N : ℕ, ∀ n, N ≤ n → Lifts M π J n t W := by
  choose N ok using fun x => reg.liftAt op J (hw x)
  refine ⟨Finset.univ.sup N,?_⟩
  intro n h x
  exact ok x n ((Finset.le_sup (f := N) (Finset.mem_univ x)).trans h)

theorem lift_all (h : Lifts M π J n t W) (ho : ∀ x, ¬X x → o x ∈ W x)
    (w : (i : J) → V → H i.val)
    (fix : ∀ i, ∀ x, ¬X x → w i x = π i.val (o x))
    (near : ∀ i x, dist (w i x) (π i.val (t x)) ≤ 2*(M.level n).δ) :
    ∃ z : V → G, (∀ x, ¬X x → z x = o x) ∧ (∀ x, z x ∈ W x) ∧
      ∀ i : J, coord π z i.val = w i := by
  have all (x : V) : ∃ u, (¬X x → u = o x) ∧ u ∈ W x ∧ ∀ i : J, π i.val u = w i x := by
    by_cases a : X x
    · obtain ⟨u,b,c⟩ := h x (fun i => w i x) (fun i => near i x)
      exact ⟨u,fun t => (t a).elim,b,c⟩
    · exact ⟨o x,fun _ => rfl,ho x a,fun i => (fix i x a).symm⟩
  choose z hz hz' eq using all
  exact ⟨z,hz,hz',fun i => funext fun x => eq x i⟩

variable [LinearOrder V]
variable [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]

/-- The alphabet and all the rules hold also at the unused coordinates,
where no prefix on new pairs was specified. -/
theorem put_together (v : Diagram g π (old X) d A o) (hd : Keeps X d)
    (s : Splice X n f d j) {z : V → G} (fix : ∀ x, ¬X x → z x = o x)
    (B : (i : J) → Labels V (H i.val))
    (ok : ∀ i, Valid M whole (names j) (B i) (coord π z i.val))
    (mem : ∀ i, (g i.val).InAlphabet whole (B i))
    (eq : ∀ i k x y, ¬X x → ¬X y → B i k x y = A i.val k x y)
    (pre : ∀ i k, k ≤ n → B i k = U i.val k) :
    ∃ C : Many V H, Diagram g π whole j C z ∧ Extends X d A o j C z ∧
      ∀ i ∈ J, ∀ k, k ≤ n → C i k = U i k := by
  let C : Many V H := fun i =>
    if h : i ∈ J then B ⟨i,h⟩ else (g i).pad X (A i) (coord π z i)
  have base (i : I) : Valid M (old X) (names j) (A i) (coord π z i) := by
    apply ((v.valid i).agrees s.saved).ratios
    intro x y a b
    simp only [ratio,coord,fix x a,fix y b]
  refine ⟨C,⟨?_,?_⟩,⟨s.saved,?_⟩,?_⟩
  · intro i
    by_cases h : i ∈ J
    · simp only [C,dite_eq_left h]
      exact ok _
    simp only [C,dite_eq_right h]
    exact (g i).pad_valid (base i) (s.keeps hd)
  · intro i
    by_cases h : i ∈ J
    · simp only [C,dite_eq_left h]
      exact mem ⟨i,h⟩
    simp only [C,dite_eq_right h]
    exact (g i).pad_mem (v.mem i) _
  · intro x y a b
    apply Prod.ext
    · funext i k
      by_cases h : i ∈ J
      · simp only [code,C,dite_eq_left h]
        exact eq _ _ x y a b
      simp only [code,C,dite_eq_right h]
      exact (g i).pad_old k x y a b
    · simp only [code,ratio,fix x a,fix y b]
  · intro i h k hk
    simp only [C,dite_eq_left h]
    exact pre _ _ hk

variable [Fintype V]

theorem combined_move (m : Diagram g π whole f U t) (v : Diagram g π (old X) d A o)
    (hf : Keeps X f) (hd : Keeps X d) (s : Splice X n f d j)
    (fine : (M.level n).Fine) (size : (Finset.univ : Edges V).card ≤ (M.level n).l)
    (lift : Lifts M π J n t W) (ho : ∀ x, ¬X x → o x ∈ W x)
    {x : V} (hx : ¬X x) (norm : o x = t x)
    (pre : ∀ i ∈ J, ∀ k, k ≤ n+1 → ∀ x y, ¬X x → ¬X y → A i k x y = U i k x y) :
    ∃ C z, Diagram g π whole j C z ∧ Extends X d A o j C z ∧ (∀ x, z x ∈ W x) ∧
      ∀ i ∈ J, ∀ k, k ≤ n → C i k = U i k := by
  have active (i : J) :
      ∃ w : V → H i.val, ∃ B : Labels V (H i.val),
        (∀ y, ¬X y → w y = π i.val (o y)) ∧
        (∀ y, dist (w y) (π i.val (t y)) ≤ 2*(M.level n).δ) ∧
        Valid M whole (names j) B w ∧ (g i.val).InAlphabet whole B ∧
        Choice M X n (U i.val) (A i.val) B w := by
    have p := pre i.val i.property
    have h := old_close (n := n) m v i.val hx norm (fun y hy => p _ le_rfl x y hx hy)
    obtain ⟨w,fix,near,⟨B,mem,choice⟩,good⟩ :=
      finite_extension (g i.val) (m.valid _) (v.valid _) (m.mem _) (v.mem _)
        hf hd s fine size p h
    exact ⟨w,B,fix,near,good B choice,mem,choice⟩
  choose w B fix near good mem info using active
  obtain ⟨z,hz,hw,eq⟩ := lift_all lift ho w fix near
  have ok (i : J) : Valid M whole (names j) (B i) (coord π z i.val) := by
    rw [eq i]
    exact good i
  obtain ⟨C,valid,ext,p⟩ := put_together v hd s hz B ok mem
    (fun i => (info i).agrees) (fun i => (info i).earlier)
  exact ⟨C,z,valid,ext,hw,p⟩

end CompactLascar
end

/-! Local extension for arbitrary finite observations. -/
noncomputable section
open scoped Classical Topology
open Filter
namespace CompactLascar
variable {V G I : Type*} {H : I → Type*} {M : Mesh}
variable [Fintype V] [LinearOrder V] [Group G] [TopologicalSpace G]
variable [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {U : Many V H} {f : Functions V} {t : V → G} {X : V → Prop}

/-- A finite family of tests that puts each normalized old position
inside its chosen neighborhood. Only pairs starting at x are needed. -/
theorem force_old (hc : ∀ i, Continuous (π i))
    (ker : IsTotallyDisconnected {u | ∀ i, π i u = 1})
    (m : Diagram g π whole f U t) {x : V} (hx : ¬X x)
    {W : V → Set G} (hw : ∀ y, W y ∈ 𝓝 (t y)) :
    ∃ C : Finset (Marker g π), ∀ (E : Prefix I (Marker g π)), C ⊆ E.tests →
      ∀ d A o, o x = t x → Agree E (old X) f U t d A o →
        ∀ y, ¬X y → o y ∈ W y := by
  let L : G → G := fun b => t x * b
  have aux (y : V) : L ⁻¹' W y ∈ 𝓝 (ratio t x y) := by
    have nh : W y ∈ 𝓝 (L (ratio t x y)) := by simpa [L,ratio] using hw y
    have cl : Continuous L := continuous_const.mul continuous_id
    exact cl.continuousAt.preimage_mem_nhds nh
  choose c yes restrict using fun y => force hc ker
    (m.belongs (x := x) (y := y) trivial trivial) (aux y)
  refine ⟨Finset.univ.image c,?_⟩
  intro E inc d A o eq agree y hy
  have mem : c y ∈ E.tests := inc (Finset.mem_image_of_mem c (Finset.mem_univ y))
  have ok := (agree.tests (c y) mem x y hx hy).mpr (yes y)
  have sub : L (ratio o x y) ∈ W y := restrict y _ ok
  simpa [L,ratio,← eq] using sub

variable [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]

/-- Lemma 5.1 in diagram form. OpenProjections is exactly the
simultaneous lifting property of Lemma 3.2. The second hypothesis
about the group is total disconnectedness of the common kernel. -/
theorem lemma_5_1 (reg : Regular M (budget (Fintype.card V)))
    (hc : ∀ i, Continuous (π i)) (ker : IsTotallyDisconnected {u | ∀ i, π i u = 1})
    (op : OpenProjections π)
    (m : Diagram g π whole f U t) (hf : Keeps X f) (E : Prefix I (Marker g π)) :
    ∃ E' : Prefix I (Marker g π), E'.Refines E ∧
      ∀ d A o, Keeps X d → Diagram g π (old X) d A o → Agree E' (old X) f U t d A o →
        ∃ j B z, Diagram g π whole j B z ∧ Extends X d A o j B z ∧
          Agree E whole f U t j B z := by
  by_cases ex : ∃ x, ¬X x
  · obtain ⟨x,hx⟩ := ex
    obtain ⟨J,l,W,levels,act,hw,preserve⟩ := protect m E
    obtain ⟨C,forceC⟩ := force_old hc ker m hx hw
    obtain ⟨N,bound⟩ := uniform_level reg
    obtain ⟨L,canLift⟩ := lift_level reg op J hw
    let n := max (l+1) (max N L)
    have hl : l < n := by unfold n; omega
    obtain ⟨small,cap,fine⟩ := bound n ((le_max_left _ _).trans (le_max_right _ _))
    have lift := canLift n ((le_max_right _ _).trans (le_max_right _ _))
    let E' : Prefix I (Marker g π) := ⟨n+1,J,E.tests ∪ C⟩
    refine ⟨E',⟨show E.level ≤ n+1 by omega,act,Finset.subset_union_left⟩,?_⟩
    intro d A o hd oldD a
    let b := t x * (o x)⁻¹
    have norm : move b o x = t x := by simp [move,b,mul_assoc]
    have near := forceC E' Finset.subset_union_right d A (move b o) norm (a.shift b)
    have funcs := replaceAt_spec (slots V small) (f := f) (d := d) (X := X) a.funcs
    have size : (Finset.univ : Edges V).card ≤ (M.level n).l := by
      rw [Finset.card_univ,Fintype.card_prod]
      exact cap
    obtain ⟨B,z,v,ext,good,pre⟩ :=
      combined_move m (oldD.translate b) hf hd funcs fine size lift near hx norm a.labels
    exact ⟨_,B,z,v,ext.unshift,preserve _ B z v good
      (fun k h => funcs.earlier k (h.trans_lt hl))
      (fun i hi k h => pre i hi k (h.trans hl.le))⟩
  · refine ⟨E,⟨le_rfl,Finset.Subset.refl _,Finset.Subset.refl _⟩,?_⟩
    intro d A o _ _ _
    exact ⟨f,U,t,m,
      ⟨fun _ _ x h => (ex ⟨x,h⟩).elim,fun x _ h _ => (ex ⟨x,h⟩).elim⟩,
      ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => Iff.rfl⟩⟩

end CompactLascar
end

#print axioms CompactLascar.compact_Y
#print axioms CompactLascar.disconnected_Y
#print axioms CompactLascar.open_projections_of_range
#print axioms CompactLascar.lemma_5_1

/-! The maximal family in Lemma 3.1. The Lie-theoretic claim
in that lemma is kept as a precise hypothesis, Detects. -/
noncomputable section
open scoped Classical Topology
namespace CompactLascar

variable {G I : Type*} {H : I → Type*} [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {π : Maps G H}

def Covers (π : Maps G H) (J : Set I) : Prop :=
  ∀ u : (i : I) → H i, (∀ i, u i ∈ connectedComponent (1 : H i)) →
    ∃ x : G, x ∈ connectedComponent (1 : G) ∧ ∀ i ∈ J, π i x = u i

def subfamily (π : Maps G H) (J : Set I) : Maps G (fun i : J => H i.val) :=
  fun i => π i.val

theorem Covers.independent {J : Set I} (h : Covers π J) : Independent (subfamily π J) := by
  intro u hu
  let v : (i : I) → H i := fun i => if t : i ∈ J then u ⟨i,t⟩ else 1
  have hv (i : I) : v i ∈ connectedComponent (1 : H i) := by
    by_cases hi : i ∈ J
    · simp only [v,dite_eq_left hi]; exact hu ⟨i,hi⟩
    simp only [v,dite_eq_right hi]; exact mem_connectedComponent
  obtain ⟨x,hx,e⟩ := h v hv
  refine ⟨x,hx,?_⟩
  intro i
  simpa [subfamily,v,i.property] using e i.val i.property

theorem maximal_cover [CompactSpace G] (hc : ∀ i, Continuous (π i)) :
    ∃ J : Set I, Covers π J ∧ ∀ K : Set I, Covers π K → J ⊆ K → K ⊆ J := by
  let S : Set (Set I) := {J | Covers π J}
  have empty : ∅ ∈ S :=
    fun _ _ => ⟨1,mem_connectedComponent,fun _ h => h.elim⟩
  have upper : ∀ C ⊆ S, IsChain (· ⊆ ·) C → C.Nonempty →
      ∃ J ∈ S, ∀ B ∈ C, B ⊆ J := by
    intro C sub chain ne
    refine ⟨⋃₀ C,?_,fun _ hb => Set.subset_sUnion_of_mem hb⟩
    intro u hu
    let T : C → Set G := fun B =>
      connectedComponent 1 ∩ {x | ∀ i ∈ B.val, π i x = u i}
    have nonempty (B : C) : (T B).Nonempty :=
      (show Covers π B.val from sub B.property) u hu
    have closed (B : C) : IsClosed (T B) := by
      apply isClosed_connectedComponent.inter
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (hc i) continuous_const
    have dir : Directed (· ⊇ ·) T := by
      intro A B
      obtain ⟨D,d,ad,bd⟩ := chain.directedOn A.val A.property B.val B.property
      exact ⟨⟨D,d⟩,fun _ h => ⟨h.1,fun i hi => h.2 i (ad hi)⟩,
        fun _ h => ⟨h.1,fun i hi => h.2 i (bd hi)⟩⟩
    let : Nonempty C := ne.to_subtype
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T
      dir nonempty (fun i => (closed i).isCompact) closed
    have all := Set.mem_iInter.mp hx
    refine ⟨x,(all (Classical.arbitrary C)).1,?_⟩
    rintro i ⟨B,hb,hi⟩
    exact (all ⟨B,hb⟩).2 i hi
  obtain ⟨J,_,hJ,maxim⟩ := zorn_subset_nonempty S upper ∅ empty
  exact ⟨J,hJ,fun _ a b => maxim a b⟩

/-- A fixed pool of quotient maps realizes the claim of Lemma 3.1
for every nontrivial closed connected normal subgroup. -/
def Detects (π : Maps G H) : Prop :=
  ∀ N : Subgroup G, N.Normal → IsClosed (N : Set G) → IsConnected (N : Set G) →
    (∃ x ∈ N, x ≠ 1) →
    ∃ i, (∃ x ∈ N, π i x ≠ 1) ∧
      ∀ y ∈ connectedComponent (1 : H i), ∃ x ∈ N, π i x = y

def kernel (π : Maps G H) (J : Set I) : Subgroup G where
  carrier := {x | ∀ i ∈ J, π i x = 1}
  one_mem' := fun i _ => map_one _
  mul_mem' := by
    intro x y a b i hi
    rw [map_mul,a i hi,b i hi,one_mul]
  inv_mem' := by
    intro x a i hi
    rw [map_inv,a i hi,inv_one]

omit [TopologicalSpace G] [∀ i, MetricSpace (H i)] in
theorem kernel_normal (π : Maps G H) (J : Set I) : (kernel π J).Normal where
  conj_mem := by
    intro x h y i hi
    rw [map_mul,map_mul,map_inv,h i hi,mul_one,mul_inv_cancel]

theorem kernel_closed (hc : ∀ i, Continuous (π i)) (J : Set I) :
    IsClosed (kernel π J : Set G) := by
  change IsClosed {x | ∀ i ∈ J, π i x = 1}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (hc i) continuous_const

end CompactLascar
end

noncomputable section
open scoped Classical Topology
namespace CompactLascar
variable {G I : Type*} {H : I → Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- If a closed normal subgroup K is not totally disconnected, its
identity component gives a subgroup to which Detects applies. -/
theorem connected_normal_inside (K : Subgroup G) (norm : K.Normal)
    (closed : IsClosed (K : Set G)) (non : ¬IsTotallyDisconnected (K : Set G)) :
    ∃ N : Subgroup G, N ≤ K ∧ N.Normal ∧ IsClosed (N : Set G) ∧
      IsConnected (N : Set G) ∧ (∃ x ∈ N, x ≠ 1) := by
  let N := (Subgroup.connectedComponentOfOne K).map K.subtype
  have desc : (N : Set G) = (fun v : K => (v : G)) '' connectedComponent (1 : K) := rfl
  refine ⟨N,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · constructor
    rintro _ ⟨x,hx,rfl⟩ y
    let f : K → K := fun a => ⟨y*a.val*y⁻¹,norm.conj_mem a.val a.property y⟩
    have cf : Continuous f :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
    have e : f 1 = 1 := by ext; simp [f]
    have t := cf.mapsTo_connectedComponent 1 (show x ∈ connectedComponent 1 from hx)
    rw [e] at t
    exact ⟨f x,t,rfl⟩
  · rw [desc]
    exact closed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  · rw [desc]
    exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  · by_contra h
    apply non
    apply totallyDisconnectedSpace_subtype_iff.mp
    apply (totallyDisconnectedSpace_iff_connectedComponent_one (G := K)).mpr
    apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr mem_connectedComponent)
    intro a ha
    have e : a.val = 1 := by
      by_contra ne
      exact h ⟨a.val,⟨a,ha,rfl⟩,ne⟩
    exact Set.mem_singleton_iff.mpr (Subtype.ext e)

variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable [∀ i, IsTopologicalGroup (H i)] {π : Maps G H}

/-- Lemma 3.1 from its matrix quotient claim. The index type I may
have arbitrary cardinality, and the selected family may be empty. -/
theorem select_quotients [CompactSpace G] (hc : ∀ i, Continuous (π i)) (detect : Detects π) :
    ∃ J : Set I, Independent (subfamily π J) ∧
      IsTotallyDisconnected {u | ∀ i : J, subfamily π J i u = 1} := by
  obtain ⟨J,covers,maxim⟩ := maximal_cover hc
  refine ⟨J,covers.independent,?_⟩
  have eq : {u | ∀ i : J, subfamily π J i u = 1} = (kernel π J : Set G) := by
    ext x
    exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i.val i.property⟩
  rw [eq]
  by_contra non
  obtain ⟨N,inc,norm,closed,conn,nt⟩ := connected_normal_inside (kernel π J)
    (kernel_normal π J) (kernel_closed hc J) non
  obtain ⟨a,⟨x,hx,ne⟩,onto⟩ := detect N norm closed conn nt
  have ha : a ∉ J := fun h => ne ((inc hx) a h)
  have larger : Covers π (insert a J) := by
    intro u hu
    obtain ⟨y,hy,agree⟩ := covers u hu
    have a1 : π a y ∈ connectedComponent (1 : H a) := by
      have h := (hc a).mapsTo_connectedComponent 1 hy
      rwa [map_one] at h
    obtain ⟨z,hz,correct⟩ :=
      onto _ (mul_mem_connectedComponent_one (inv_mem_connectedComponent_one a1) (hu a))
    have hz' : z ∈ connectedComponent (1 : G) :=
      conn.isPreconnected.subset_connectedComponent N.one_mem hz
    refine ⟨y*z,mul_mem_connectedComponent_one hy hz',?_⟩
    intro i hi
    rcases Set.mem_insert_iff.mp hi with rfl|h
    · rw [map_mul,correct,mul_inv_cancel_left]
    · rw [map_mul,(inc hz) i h,mul_one,agree i h]
  exact ha ((maxim _ larger (Set.subset_insert _ _)) (Set.mem_insert _ _))

end CompactLascar
end

#print axioms CompactLascar.select_quotients

/-! The precise topological input to lemma_5_1. -/
noncomputable section
open scoped Classical Topology
namespace CompactLascar

variable {G I : Type*} {H : I → Type*} [Group G] [TopologicalSpace G]
variable [IsTopologicalGroup G] [CompactSpace G] [∀ i, Group (H i)]
variable [∀ i, MetricSpace (H i)] [∀ i, IsTopologicalGroup (H i)]

theorem family_from_claim (π : Maps G H) (hc : ∀ i, Continuous (π i))
    (ho : ∀ i, IsOpen (connectedComponent (1 : H i))) (detect : Detects π) :
    ∃ J : Set I, (∀ i : J, Continuous (subfamily π J i)) ∧
      IsTotallyDisconnected {u | ∀ i : J, subfamily π J i u = 1} ∧
      OpenProjections (subfamily π J) := by
  obtain ⟨J,indep,dis⟩ := select_quotients hc detect
  exact ⟨J,fun i => hc i.val,dis,
    open_projections_of_components (π := subfamily π J)
      (fun i => hc i.val) (fun i => ho i.val) indep⟩

end CompactLascar
end
#print axioms CompactLascar.family_from_claim

/-! The convergence condition and its quantitative form under
the successive-label inequalities. -/
noncomputable section
open scoped Classical Topology
open Filter
namespace CompactLascar
variable {V H : Type*} [LinearOrder V] [Group H] [MetricSpace H]
variable {M : Mesh} {Z : V → Prop} {F : Links V} {U : Labels V H} {t : V → H}

theorem Valid.converges (v : Valid M Z F U t) (x y : V) (hx : Z x) (hy : Z y) :
    Tendsto (fun n => U n x y) atTop (𝓝 (ratio t x y)) := by
  apply Metric.tendsto_atTop.mpr
  intro c hc
  obtain ⟨N,hN⟩ := M.small_r (show 0 < c/4 by positivity)
  refine ⟨N,?_⟩
  intro n hn
  rw [dist_comm]
  linarith only [hN n hn,v.approx n x y hx hy]

/-- The excess over the bound 4r cannot decrease with the level.
A positive excess anywhere would contradict convergence. -/
theorem of_convergence (norm : ∀ k, Normal Z (U k))
    (rules : ∀ k, Rule (M.level k) Z (F k) (U k) (U (k+1)))
    (con : ∀ x y, Z x → Z y → Tendsto (fun n => U n x y) atTop (𝓝 (ratio t x y))) :
    Valid M Z F U t := by
  refine ⟨norm,rules,?_⟩
  intro n x y hx hy
  by_cases eq : x = y
  · subst y
    rw [(norm n).1 x hx]
    simp only [ratio,inv_mul_cancel,dist_self]
    linarith only [(M.level n).rp]
  by_contra! violation
  let a := ratio t x y
  let c := dist a (U n x y) - 4*(M.level n).r
  have hc : 0 < c := sub_pos.mpr violation
  have bound (m : ℕ) (le : n ≤ m) : c + 4*(M.level m).r ≤ dist a (U m x y) := by
    induction m, le using Nat.le_induction with
    | base => simp [c]
    | succ k _ ih =>
      rw [← M.next k]
      have p := (rules k).pair x y hx hy eq
      have b := mul_le_mul_of_nonneg_right (price_high (F k) x y) (M.level k).rp.le
      linarith only [ih,p,b,M.thin k,(M.level k).sp,
        dist_triangle_right a (U k x y) (U (k+1) x y)]
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (con x y hx hy) c hc
  let k := max n N
  have near : dist (U k x y) a < c := hN k (le_max_right _ _)
  rw [dist_comm] at near
  linarith only [bound k (le_max_left _ _),near,(M.level k).rp]

end CompactLascar
end
#print axioms CompactLascar.of_convergence
#print axioms CompactLascar.Valid.converges
