module

public import CompactLascarProof.DiagramRestriction

@[expose] public section


/-! Amalgamating restricted diagrams. The only global pattern condition
is that its vertices fit in a single restricted diagram. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V G I J : Type*} {H : I → Type*} {M : Mesh}
variable [LinearOrder V] [Group G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {U : Many V H} {f : Functions V} {t : V → G}

def PairCovered (S : J → V → Prop) (x y : V) := ∃ j, S j x ∧ S j y

theorem Diagram.ofCover (S : J → V → Prop)
    (cover : ∀ x, ∃ j, S j x)
    (pieces : ∀ j, Diagram g π (S j) f U t)
    (localize : ∀ n Y P, Legal whole (names f n) Y P → Connected Y P →
      ∃ j, ∀ x, Vertex P x → S j x)
    (central : ∀ x y, ¬ PairCovered S x y → ∀ i k,
      U i k x y ∈ (g i).alphabet k ∧ U i k y x = (U i k x y)⁻¹ ∧
      dist (ratio (coord π t i) x y) (U i k x y) ≤ (M.level k).r / 4) :
    Diagram g π whole f U t := by
  refine ⟨?_,?_⟩
  · intro i
    refine ⟨?_,?_,?_⟩
    · intro n
      constructor
      · intro x _
        obtain ⟨j,hj⟩ := cover x
        exact ((pieces j).valid i).norm n |>.1 x hj
      · intro x y _ _
        by_cases h : PairCovered S x y
        · obtain ⟨j,hx,hy⟩ := h
          exact ((pieces j).valid i).norm n |>.2 x y hx hy
        · exact (central x y h i n).2.1
    · intro n
      refine ⟨?_,?_⟩
      · intro x y _ _ ne
        by_cases h : PairCovered S x y
        · obtain ⟨j,hx,hy⟩ := h
          exact ((pieces j).valid i).rules n |>.pair x y hx hy ne
        · have a := (central x y h i n).2.2
          have b := (central x y h i (n+1)).2.2
          rw [← M.next n] at b
          have c := mul_le_mul_of_nonneg_right (price_low (names f n) x y) (M.level n).rp.le
          linarith only [a,b,c, M.thin n,(M.level n).sp,
            dist_triangle_left (U i n x y) (U i (n+1) x y) (ratio (coord π t i) x y)]
      · intro Y P legal conn
        obtain ⟨j,hj⟩ := localize n Y P legal conn
        apply (((pieces j).valid i).rules n).patterns Y P _ conn
        intro e he
        exact ⟨hj _ (fst_mem he),hj _ (snd_mem he),(legal e he).2.2⟩
    · intro n x y _ _
      by_cases h : PairCovered S x y
      · obtain ⟨j,hx,hy⟩ := h
        exact ((pieces j).valid i).approx n x y hx hy
      · linarith only [(central x y h i n).2.2,(M.level n).rp]
  · intro i n x y _ _
    by_cases h : PairCovered S x y
    · obtain ⟨j,hx,hy⟩ := h
      exact (pieces j).mem i n x y hx hy
    · exact (central x y h i n).1

/-- Each pattern is contained in the closed part or in the part
containing the remaining points and all their named neighbors. -/
theorem pattern_in_two_parts (D E : V → Prop) (n : ℕ)
    (closed : ∀ j x, D x → D (f n j x))
    (new : ∀ x, ¬ D x → E x)
    (targets : ∀ j x, ¬ D x → E (f n j x))
    {Y : V → Prop} {P : Edges V}
    (legal : Legal whole (names f n) Y P) (conn : Connected Y P) :
    (∀ x, Vertex P x → D x) ∨ (∀ x, Vertex P x → E x) := by
  by_cases h : ∃ x, Vertex P x ∧ ¬ D x
  · have cl : Closed (fun x => ¬ D x) (names f n) := by
      rintro a b ha hb ⟨j,rfl⟩
      exact hb (closed j a (Classical.byContradiction ha))
    have starts := legal.crossing conn cl h
    right
    rintro x ⟨e,he,rfl | rfl⟩
    · exact new _ (starts _ he)
    · obtain ⟨j,hj⟩ := (legal e he).2.2.2.2.1
      exact hj ▸ targets j _ (starts _ he)
  · exact .inl (fun x hx => Classical.byContradiction (fun hn => h ⟨x,hx,hn⟩))

/-- In a cover by substructures, any piece containing a first
endpoint of a pattern contains the whole pattern. -/
theorem pattern_in_closed_part (D : V → Prop) (n : ℕ)
    (closed : ∀ j x, D x → D (f n j x))
    {Y : V → Prop} {P : Edges V} {p : V × V} (hp : p ∈ P) (seed : D p.1)
    (legal : Legal whole (names f n) Y P) (conn : Connected Y P) :
    ∀ x, Vertex P x → D x := by
  intro x hx
  by_contra hn
  have cl : Closed (fun x => ¬ D x) (names f n) := by
    rintro a b ha hb ⟨j,rfl⟩
    exact hb (closed j a (Classical.byContradiction ha))
  exact legal.crossing conn cl ⟨x,hx,hn⟩ p hp seed

theorem closedCover_localizes (S : J → V → Prop) (cover : ∀ x, ∃ j, S j x)
    (closed : ∀ j n k x, S j x → S j (f n k x))
    (n : ℕ) (Y : V → Prop) (P : Edges V)
    (legal : Legal whole (names f n) Y P) (conn : Connected Y P) :
    ∃ j, ∀ x, Vertex P x → S j x := by
  obtain ⟨p,hp⟩ := conn.1
  obtain ⟨j,hj⟩ := cover p.1
  exact ⟨j,pattern_in_closed_part (S j) n (closed j n) hp hj legal conn⟩

theorem Diagram.congrLabels {D : V → Prop} {A : Many V H}
    (m : Diagram g π D f U t)
    (eq : ∀ i n x y, D x → D y → A i n x y = U i n x y) :
    Diagram g π D f A t where
  valid i := by
    refine ⟨fun n => ⟨?_,?_⟩,fun n => ((m.valid i).rules n).transfer
      (fun _ _ _ _ _ => Iff.rfl) (eq i n) (eq i (n+1)),?_⟩
    · intro x hx
      rw [eq i n x x hx hx]
      exact ((m.valid i).norm n).1 x hx
    · intro x y hx hy
      rw [eq i n x y hx hy,eq i n y x hy hx]
      exact ((m.valid i).norm n).2 x y hx hy
    · intro n x y hx hy
      rw [eq i n x y hx hy]
      exact (m.valid i).approx n x y hx hy
  mem i n x y hx hy := by rw [eq i n x y hx hy]; exact m.mem i n x y hx hy

def fillCover (S : J → V → Prop) (U : Many V H) (t : V → G) :
    Many V H := fun i n x y =>
  if PairCovered S x y then U i n x y else (g i).center (coord π t i) n x y

variable [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]

theorem Diagram.fillCover (S : J → V → Prop)
    (cover : ∀ x, ∃ j, S j x)
    (pieces : ∀ j, Diagram g π (S j) f U t)
    (localize : ∀ n Y P, Legal whole (names f n) Y P → Connected Y P →
      ∃ j, ∀ x, Vertex P x → S j x) :
    Diagram g π whole f (fillCover (g := g) (π := π) S U t) t := by
  refine Diagram.ofCover S cover (fun j => (pieces j).congrLabels ?_) localize ?_
  · intro i n x y hx hy
    exact ite_eq_left (show PairCovered S x y from ⟨j,hx,hy⟩)
  · intro x y h i n
    have rev : ¬ PairCovered S y x := fun ⟨j,hy,hx⟩ => h ⟨j,hx,hy⟩
    have ne : x ≠ y := by
      rintro rfl
      obtain ⟨j,hj⟩ := cover x
      exact h ⟨j,hj,hj⟩
    simp only [CompactLascar.fillCover,ite_eq_right h,ite_eq_right rev]
    exact ⟨(g i).center_mem _ n x y, ((g i).center_normal _ n).2 x y trivial trivial,
      (g i).center_near _ n x y ne⟩

end CompactLascar
