module

public import CompactLascarProof.SpectralSeparation

@[expose] public section


/-! Restrict an isometric group representation to an invariant
eigenspace of a commuting compact symmetric operator. -/
noncomputable section
open scoped Classical
open Module End
namespace CompactLascar

variable {𝕜 E G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [Group G]
variable (R : G →* (E ≃ₗᵢ[𝕜] E)) (T : E →L[𝕜] E)
variable (comm : ∀ g x, T (R g x) = R g (T x))

include comm in
theorem eigenspace_invariant (μ : 𝕜) (g : G) {x : E}
    (hx : x ∈ eigenspace T.toLinearMap μ) : R g x ∈ eigenspace T.toLinearMap μ := by
  apply mem_eigenspace_iff.mpr
  have h : T x = μ • x := mem_eigenspace_iff.mp hx
  change T (R g x) = μ • R g x
  rw [comm g x,h,map_smul]

def eigenspaceIsometry (μ : 𝕜) (g : G) :
    eigenspace T.toLinearMap μ ≃ₗᵢ[𝕜] eigenspace T.toLinearMap μ where
  toFun x := ⟨R g x.val,eigenspace_invariant R T comm μ g x.property⟩
  invFun x := ⟨R g⁻¹ x.val,eigenspace_invariant R T comm μ g⁻¹ x.property⟩
  left_inv x := Subtype.ext (by
    change (R g⁻¹ * R g) x.val = x.val
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl)
  right_inv x := Subtype.ext (by
    change (R g * R g⁻¹) x.val = x.val
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl)
  map_add' x y := Subtype.ext (map_add (R g) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (R g) r x.val)
  norm_map' x := (R g).norm_map x.val

def eigenspaceRepresentation (μ : 𝕜) :
    G →* (eigenspace T.toLinearMap μ ≃ₗᵢ[𝕜] eigenspace T.toLinearMap μ) where
  toFun := eigenspaceIsometry R T comm μ
  map_one' := by
    ext x
    change R 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change R (g*h) x.val = R g (R h x.val)
    rw [map_mul]
    rfl

variable [CompleteSpace E]

theorem eigenspaceRepresentation_detects (g : G)
    (compact : IsCompactOperator T) (symmetric : T.IsSymmetric)
    (moved : (R g).toLinearIsometry.toContinuousLinearMap.comp T ≠ T) :
    ∃ μ : 𝕜, FiniteDimensional 𝕜 (eigenspace T.toLinearMap μ) ∧
      eigenspaceRepresentation R T comm μ g ≠ 1 := by
  obtain ⟨μ,_,finite,x,hx,hn⟩ := finite_eigenspace_separates T
    (R g).toLinearIsometry.toContinuousLinearMap compact symmetric moved
  refine ⟨μ,finite,?_⟩
  intro eq
  have hx' := congrArg (fun e : eigenspace T.toLinearMap μ ≃ₗᵢ[𝕜] eigenspace T.toLinearMap μ =>
    (e ⟨x,hx⟩ : E)) eq
  exact hn hx'

end CompactLascar
