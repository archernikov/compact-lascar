module

public import CompactLascarProof.ReboundMesh

@[expose] public section


/-! A single mesh with scale ratios tending to zero, and finite nets
for any compact metric coordinates. -/
noncomputable section
open scoped Classical Topology
open Filter
namespace CompactLascar

def standardRadius : ℕ → ℝ
  | 0 => 1
  | n+1 => standardRadius n / (100*((n : ℝ)+1))

theorem standardRadius_pos (n : ℕ) : 0 < standardRadius n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact div_pos ih (by positivity)

def standardRadii : Radii where
  ε := standardRadius
  pos := standardRadius_pos
  thin := by
    intro n
    rw [standardRadius]
    exact div_le_div_of_nonneg_left (standardRadius_pos n).le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rapid := by
    apply Metric.tendsto_atTop.mpr
    intro ε he
    obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
    refine ⟨N,?_⟩
    intro n hn
    rw [Real.dist_eq,sub_zero,abs_of_pos (div_pos (standardRadius_pos _) (standardRadius_pos _))]
    have heq : standardRadius (n+1) / standardRadius n = 1 / (100*((n : ℝ)+1)) := by
      rw [standardRadius]
      field_simp [ne_of_gt (standardRadius_pos n),show (n : ℝ)+1 ≠ 0 by positivity]
    rw [heq,div_lt_iff₀ (by positivity)]
    have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hprod := (div_lt_iff₀ he).mp (hN.trans_le hcast)
    have hmul : (n : ℝ)*ε ≤ 100*((n : ℝ)+1)*ε := by
      apply mul_le_mul_of_nonneg_right _ he.le
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith only [hprod,hmul]

abbrev standardMesh : Mesh := standardRadii.mesh 0

theorem standardMesh_rapid : standardMesh.Rapid := (standardRadii.regular 0).small

def compactCoordinateNets {I : Type*} (H : I → Type*)
    [∀ i, Group (H i)] [∀ i, MetricSpace (H i)] [∀ i, CompactSpace (H i)] :
    FamilyNets standardMesh H :=
  fun i => Classical.choice (nets_exist standardMesh (H i))

end CompactLascar
