module

public import CompactLascarProof.DiagramPushforward
public import CompactLascarProof.TraceDiagram
public import CompactLascarProof.PatternOrientation

@[expose] public section


/-! Use a diagram transported to the range of an embedding as a piece
of an ambient diagram. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V W G I : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [vOrder : LinearOrder V] [wOrder : LinearOrder W]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {f : Functions V} {U : Many V H} {t : V → G}
variable {d : Functions W} {A : Many W H} {o : W → G}

theorem Diagram.asPiece (m : Diagram g π whole f U t) (e : V ↪ W)
    (order : ∀ x y, x < y ↔ e x < e y)
    (labels : ∀ i n x y, A i n (e x) (e y) = U i n x y)
    (phases : ∀ x y, ratio o (e x) (e y) = ratio t x y)
    (namesAgree : ∀ n x y, x ≠ y → (names d n (e x) (e y) ↔ names f n x y)) :
    Diagram g π (fun x => x ∈ Set.range e) d A o where
  valid i := by
    apply Valid.push e (order := order) (domain := fun _ => Iff.rfl)
    have v := m.valid i
    refine ⟨?_, ?_, ?_⟩
    · intro n
      constructor
      · intro x _
        exact (labels i n x x).trans ((v.norm n).1 x trivial)
      · intro x y _ _
        change A i n (e y) (e x) = (A i n (e x) (e y))⁻¹
        rw [labels,labels]
        exact (v.norm n).2 x y trivial trivial
    · intro n
      exact (v.rules n).transfer (fun x y _ _ ne => (namesAgree n x y ne).symm)
        (fun x y _ _ => labels i n x y) (fun x y _ _ => labels i (n+1) x y)
    · intro n x y _ _
      change dist (ratio (coord π o i) (e x) (e y)) (A i n (e x) (e y)) ≤ _
      rw [coord_ratio,phases,labels,← coord_ratio]
      exact v.approx n x y trivial trivial
  mem i n x y hx hy := by
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    rw [labels]
    exact m.mem i n x y trivial trivial

variable [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]

theorem Diagram.asPiece_unordered
    (m : @Diagram V G I H M _ _ _ vOrder g π whole f U t) (e : V ↪ W)
    (labels : ∀ i n x y, A i n (e x) (e y) = U i n x y)
    (phases : ∀ x y, ratio o (e x) (e y) = ratio t x y)
    (namesAgree : ∀ n x y, x ≠ y → (names d n (e x) (e y) ↔ names f n x y)) :
    @Diagram W G I H M _ _ _ wOrder g π (fun x => x ∈ Set.range e) d A o := by
  let induced : LinearOrder V := LinearOrder.lift' e e.injective
  have mi := Diagram.changeOrder (oldOrder := vOrder) induced m
  let := induced
  exact Diagram.asPiece (vOrder := induced) mi e (fun _ _ => Iff.rfl) labels phases namesAgree

end CompactLascar
