module

public import CompactLascarProof.DiagramLanguage

@[expose] public section


/-! Restricting a diagram to a domain inside its ambient vertex type.
Values off the domain are immaterial to all the diagram conditions. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V H : Type*} [LinearOrder V] [Group H] [MetricSpace H]
variable {D Z : V → Prop} {F J : Relation V} {m : Scale}
variable {U A : Table V H}

theorem Rule.restrictDomain (r : Rule m Z F U A) (incl : ∀ x, D x → Z x)
    (same : ∀ x y, D x → D y → x ≠ y → (F x y ↔ J x y)) :
    Rule m D J U A := by
  refine ⟨?_, ?_⟩
  · intro x y hx hy ne
    have hh := r.pair x y (incl x hx) (incl y hy) ne
    simpa only [price, ← same x y hx hy ne, ← same y x hy hx ne.symm] using hh
  · intro Y P legal connected
    apply r.patterns Y P _ connected
    intro e he
    obtain ⟨a,b,k,s,f,v,u⟩ := legal e he
    exact ⟨incl _ a,incl _ b,k,s,(same _ _ a b k).mpr f,
      v.trans (same _ _ b a k.symm).symm,u⟩

variable {M : Mesh} {L K : Links V} {labels : Labels V H} {t : V → H}

theorem Valid.restrictDomain (v : Valid M Z L labels t)
    (incl : ∀ x, D x → Z x)
    (same : ∀ n x y, D x → D y → x ≠ y → (L n x y ↔ K n x y)) :
    Valid M D K labels t := by
  refine ⟨?_, fun n => (v.rules n).restrictDomain incl (same n), ?_⟩
  · intro n
    exact ⟨fun x hx => (v.norm n).1 x (incl x hx),
      fun x y hx hy => (v.norm n).2 x y (incl x hx) (incl y hy)⟩
  · exact fun n x y hx hy => v.approx n x y (incl x hx) (incl y hy)

/-- Preserve function values landing in D and replace all other values
by the argument. -/
def resetFunctions (D : V → Prop) (f : Functions V) : Functions V :=
  fun n j x => if D (f n j x) then f n j x else x

omit [LinearOrder V] in
theorem resetFunctions_closed (D : V → Prop) (f : Functions V) :
    ∀ n j x, D x → D (resetFunctions D f n j x) := by
  intro n j x hx
  unfold resetFunctions
  split <;> assumption

omit [LinearOrder V] in
theorem names_resetFunctions (D : V → Prop) (f : Functions V) (n : ℕ) (x y : V)
    (hy : D y) (hn : x ≠ y) : names f n x y ↔ names (resetFunctions D f) n x y := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j, by simp [resetFunctions,hj,hy]⟩
  · rintro ⟨j,hj⟩
    refine ⟨j,?_⟩
    unfold resetFunctions at hj
    split at hj
    · exact hj
    · exact (hn hj).elim

variable {G I : Type*} {C : I → Type*} [Group G]
variable [∀ i, Group (C i)] [∀ i, MetricSpace (C i)]
variable {g : FamilyNets M C} {π : Maps G C}
variable {f : Functions V} {U₀ : Many V C} {t₀ : V → G}

theorem Diagram.restrictDomain (d : Diagram g π Z f U₀ t₀)
    (incl : ∀ x, D x → Z x) :
    Diagram g π D (resetFunctions D f) U₀ t₀ where
  valid i := (d.valid i).restrictDomain incl
    (fun n x y _ hy ne => names_resetFunctions D f n x y hy ne)
  mem i n x y hx hy := d.mem i n x y (incl x hx) (incl y hy)

omit [LinearOrder V] in
/-- Intersecting a closed parameter set with the finite domain gives a
closed parameter set for the reset functions. -/
theorem resetFunctions_keeps_inter (D S : V → Prop) (f : Functions V)
    (closed : ∀ n j x, S x → S (f n j x)) :
    Keeps (fun x => ¬(D x ∧ S x)) (resetFunctions D f) := by
  intro n j x hx
  have hs : D x ∧ S x := Classical.byContradiction hx
  apply not_not_intro
  unfold resetFunctions
  split
  · rename_i h
    exact ⟨h,closed n j x hs.2⟩
  · exact hs

omit [LinearOrder V] in
/-- Resetting first to the formula domain and then to its old part
does not change the function values on that old part. -/
theorem resetFunctions_inter (D S : V → Prop) (f : Functions V) (n : ℕ) (j : Fin n)
    (x : V) (hx : S x) (closed : ∀ n j x, S x → S (f n j x)) :
    resetFunctions (fun v => D v ∧ S v) f n j x = resetFunctions D f n j x := by
  by_cases h : D (f n j x)
  · simp [resetFunctions,h,closed n j x hx]
  · simp [resetFunctions,h]

end CompactLascar
