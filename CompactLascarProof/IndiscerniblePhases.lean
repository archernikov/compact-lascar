module

public import CompactLascarProof.DiagramLanguage

@[expose] public section


/-! Equal ordered pair types force equal phases along an indiscernible
sequence. The product identity for three ordered differences is decisive. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

variable {G I V : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [TopologicalSpace G] [T2Space G] [LinearOrder V]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable [CompactSpace (Y g π)] [TotallyDisconnectedSpace (Y g π)]
variable {f : Functions V} {U : Many V H} {t : V → G}

omit [TopologicalSpace G] [∀ i, Group (H i)] [∀ i, MetricSpace (H i)] [T2Space G] [LinearOrder V] [CompactSpace (Y g π)] [TotallyDisconnectedSpace (Y g π)] in
theorem phase_eq_of_triangle {x y z : V}
    (left : (code U t x y).2 = (code U t x z).2)
    (right : (code U t x z).2 = (code U t y z).2) :
    t x = t y ∧ t y = t z := by
  change (t x)⁻¹ * t y = (t x)⁻¹ * t z at left
  change (t x)⁻¹ * t z = (t y)⁻¹ * t z at right
  exact ⟨inv_injective (mul_right_cancel right),mul_left_cancel left⟩

theorem phase_eq_of_marker_triangle (m : Diagram g π whole f U t)
    {x y z : V}
    (left : ∀ c : Marker g π, Holds c (code U t x y) ↔ Holds c (code U t x z))
    (right : ∀ c : Marker g π, Holds c (code U t x z) ↔ Holds c (code U t y z)) :
    t x = t y ∧ t y = t z :=
  phase_eq_of_triangle
    (congrArg Prod.snd (code_eq_of_markers (m.belongs trivial trivial) (m.belongs trivial trivial) left))
    (congrArg Prod.snd (code_eq_of_markers (m.belongs trivial trivial) (m.belongs trivial trivial) right))

theorem phase_constant_of_pair_indiscernible (m : Diagram g π whole f U t)
    (a : ℕ → V)
    (h : ∀ i j k l, i < j → k < l → ∀ c : Marker g π,
      Holds c (code U t (a i) (a j)) ↔ Holds c (code U t (a k) (a l))) :
    ∀ i, t (a i) = t (a 0) := by
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    exact (phase_eq_of_marker_triangle m
      (h 0 (i+1) 0 (i+2) (by omega) (by omega))
      (h 0 (i+2) (i+1) (i+2) (by omega) (by omega))).1.symm

end CompactLascar
