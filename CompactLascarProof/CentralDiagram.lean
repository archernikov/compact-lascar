module

public import CompactLascarProof.ConstantDiagram

@[expose] public section


/-! Identity functions permit arbitrary phases, using central labels
for off-diagonal pairs. -/
noncomputable section
open scoped Classical FirstOrder
namespace CompactLascar

variable {G I V : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [LinearOrder V]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]
variable {g : FamilyNets M H} {π : Maps G H}

theorem central_diagram (t : V → G) :
    Diagram g π (whole : V → Prop) (fun _ _ x => x)
      (fun i => (g i).center (coord π t i)) t := by
  refine ⟨fun i => ⟨(g i).center_normal _,?_,?_⟩,
    fun i k x y _ _ => (g i).center_mem _ k x y⟩
  · intro k
    constructor
    · intro x y _ _ ne
      let z := ratio (coord π t i) x y
      have near := (g i).center_near (coord π t i) k x y ne
      have later := (g i).center_near (coord π t i) (k+1) x y ne
      rw [← M.next k] at later
      have tri := dist_triangle ((g i).center (coord π t i) k x y) z
        ((g i).center (coord π t i) (k+1) x y)
      rw [dist_comm _ z] at tri
      have p := mul_le_mul_of_nonneg_right (price_low (names (fun _ _ (x : V) => x) k) x y)
        (M.level k).rp.le
      rw [one_mul] at p
      dsimp [z] at tri
      linarith [M.thin k, (M.level k).sp, (M.level k).rp]
    · intro Y P legal conn
      obtain ⟨⟨x,y⟩, he⟩ := conn.1
      have h := legal (x,y) he
      obtain ⟨j,eq⟩ := h.2.2.2.2.1
      exact (h.2.2.1 eq).elim
  · intro k x y _ _
    by_cases h : x = y
    · subst y
      simpa [ratio,Nets.center] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (M.level k).rp.le
    · have near := (g i).center_near (coord π t i) k x y h
      linarith [(M.level k).rp]

end CompactLascar
