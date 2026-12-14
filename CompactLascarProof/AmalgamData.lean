module

public import CompactLascarProof.DiagramCover

@[expose] public section


/-! Data on a union of embedding ranges. A genuine substructure has
priority for unary functions on the overlap. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V W N G I : Type*} {H : I → Type*}
variable (left : V ↪ N) (right : W ↪ N)

def recoverOnRange {S T : Type*} (e : S ↪ T) (x : T) (h : x ∈ Set.range e) : S :=
  h.choose

theorem recoverOnRange_spec {S T : Type*} (e : S ↪ T) (x : T) (h : x ∈ Set.range e) :
    e (recoverOnRange e x h) = x := h.choose_spec

@[simp]
theorem recoverOnRange_apply {S T : Type*} (e : S ↪ T) (x : S) (h : e x ∈ Set.range e) :
    recoverOnRange e (e x) h = x := e.injective (recoverOnRange_spec e (e x) h)

def amalgamFunctions (f : Functions V) (d : Functions W) : Functions N :=
  fun n i x =>
    if hl : x ∈ Set.range left then left (f n i (recoverOnRange left x hl))
    else if hr : x ∈ Set.range right then right (d n i (recoverOnRange right x hr))
    else x

def amalgamPhases [Group G] (t : V → G) (o : W → G) : N → G :=
  fun x =>
    if hl : x ∈ Set.range left then t (recoverOnRange left x hl)
    else if hr : x ∈ Set.range right then o (recoverOnRange right x hr)
    else 1

variable [∀ i, Group (H i)]

def amalgamLabels (U : Many V H) (A : Many W H) : Many N H :=
  fun i n x y =>
    if hl : x ∈ Set.range left ∧ y ∈ Set.range left then
      U i n (recoverOnRange left x hl.1) (recoverOnRange left y hl.2)
    else if hr : x ∈ Set.range right ∧ y ∈ Set.range right then
      A i n (recoverOnRange right x hr.1) (recoverOnRange right y hr.2)
    else 1

theorem amalgamFunctions_left (f : Functions V) (d : Functions W)
    (n : ℕ) (i : Fin n) (x : V) :
    amalgamFunctions left right f d n i (left x) = left (f n i x) := by
  unfold amalgamFunctions
  rw [dite_eq_left (Set.mem_range_self x),recoverOnRange_apply]

theorem amalgamFunctions_right_new (f : Functions V) (d : Functions W)
    (n : ℕ) (i : Fin n) (x : W) (hx : right x ∉ Set.range left) :
    amalgamFunctions left right f d n i (right x) = right (d n i x) := by
  unfold amalgamFunctions
  rw [dite_eq_right hx,dite_eq_left (Set.mem_range_self x),recoverOnRange_apply]

theorem amalgamPhases_left [Group G] (t : V → G) (o : W → G) (x : V) :
    amalgamPhases left right t o (left x) = t x := by
  unfold amalgamPhases
  rw [dite_eq_left (Set.mem_range_self x),recoverOnRange_apply]

theorem amalgamPhases_right [Group G] (t : V → G) (o : W → G)
    (agree : ∀ a b, left a = right b → t a = o b) (x : W) :
    amalgamPhases left right t o (right x) = o x := by
  unfold amalgamPhases
  split
  · rename_i h
    exact agree _ _ (recoverOnRange_spec left (right x) h)
  · rw [dite_eq_left (Set.mem_range_self x),recoverOnRange_apply]

theorem amalgamLabels_left (U : Many V H) (A : Many W H) (i : I) (n : ℕ) (x y : V) :
    amalgamLabels left right U A i n (left x) (left y) = U i n x y := by
  unfold amalgamLabels
  rw [dite_eq_left (show left x ∈ Set.range left ∧ left y ∈ Set.range left from
    ⟨Set.mem_range_self x,Set.mem_range_self y⟩),recoverOnRange_apply,recoverOnRange_apply]

theorem amalgamLabels_right (U : Many V H) (A : Many W H)
    (agree : ∀ i n a b x y, left a = right x → left b = right y → U i n a b = A i n x y)
    (i : I) (n : ℕ) (x y : W) :
    amalgamLabels left right U A i n (right x) (right y) = A i n x y := by
  unfold amalgamLabels
  split
  · rename_i h
    exact agree i n _ _ _ _
      (recoverOnRange_spec left (right x) h.1) (recoverOnRange_spec left (right y) h.2)
  · rw [dite_eq_left (show right x ∈ Set.range right ∧ right y ∈ Set.range right from
      ⟨Set.mem_range_self x,Set.mem_range_self y⟩),recoverOnRange_apply,recoverOnRange_apply]

end CompactLascar
