module

public import CompactLascarProof.WeightedPeriodCharacter

@[expose] public section


/-! A nonzero central period supplies a character that is trivial
on trace-orthogonal directions and detects a point on its circle. -/
noncomputable section
open scoped Classical Matrix Matrix.Norms.Operator
open Matrix
namespace CompactLascar

variable {R n : Type*} [Group R] [TopologicalSpace R] [Fintype n] [DecidableEq n]

theorem exists_period_character (r : R →* unitary (Matrix n n ℂ))
    (cont : Continuous (fun z => (r z).val))
    {X : Matrix n n ℂ} (skew : Xᴴ = -X) (nonzero : X ≠ 0) (period : NormedSpace.exp X = 1)
    (central : ∀ z, Commute X (r z).val) :
    ∃ (ψ : R →* ℂˣ) (t : ℝ),
      Continuous (fun z => (ψ z : ℂ)) ∧
      (∀ z (Y : Matrix n n ℂ), (r z).val = NormedSpace.exp Y →
        Yᴴ = -Y → Commute X Y → unitaryTraceForm X Y = 0 → ψ z = 1) ∧
      (∀ z, (r z).val = NormedSpace.exp (t • X) → ψ z ≠ 1) := by
  obtain ⟨U,w,hX⟩ := skew_period_unitary_weights skew period
  let c := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) (star U)
  have con : Continuous c := c.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  let D := periodDiagonal w
  have ce : c X = D := by
    rw [hX]
    dsimp only [c]
    rw [Unitary.conjStarAlgAut_apply,Unitary.coe_star,star_star]
    change (U.val)ᴴ * (U.val * D * U.valᴴ) * U.val = D
    calc
      _ = ((U.val)ᴴ * U.val) * D * ((U.val)ᴴ * U.val) := by simp only [mul_assoc]
      _ = D := by rw [show (U.val)ᴴ * U.val = 1 from Unitary.coe_star_mul_self U,one_mul,mul_one]
  have skD : Dᴴ = -D := by
    rw [← ce]
    change star (c X) = -c X
    rw [← map_star,show star X = -X from skew,map_neg]
  have nd : D ≠ 0 := by
    intro h
    apply nonzero
    exact c.injective (ce.trans (h.trans (map_zero c).symm))
  have nz := weighted_matrix_period_nonzero (w := w) nd
  have sep (i j : n) (hij : w i ≠ w j) :
      (w i : ℂ) * complexPeriod ≠ (w j : ℂ) * complexPeriod := by
    intro h
    have e := mul_right_cancel₀ complexPeriod_ne_zero h
    exact hij (by exact_mod_cast e)
  have support (z : R) : c (r z).val ∈ labelBlockSubalgebra w := by
    have hc := (central z).map c.toMonoidHom
    change Commute (c X) (c (r z).val) at hc
    rw [ce] at hc
    exact labelBlock_of_commute_diagonal w hc sep
  let F (z : R) : labelBlockSubalgebra w := ⟨c (r z).val,support z⟩
  let b : R →* (labelBlockSubalgebra w)ˣ :=
    { toFun := fun z =>
        { val := F z
          inv := F z⁻¹
          val_inv := by
            apply Subtype.ext
            change c (r z).val * c (r z⁻¹).val = 1
            rw [← map_mul, ← Submonoid.coe_mul,← map_mul,mul_inv_cancel,map_one]
            exact map_one c
          inv_val := by
            apply Subtype.ext
            change c (r z⁻¹).val * c (r z).val = 1
            rw [← map_mul, ← Submonoid.coe_mul,← map_mul,inv_mul_cancel,map_one]
            exact map_one c }
      map_one' := by
        apply Units.ext
        apply Subtype.ext
        change c (r 1).val = 1
        rw [map_one]
        exact map_one c
      map_mul' := fun x y => by
        apply Units.ext
        apply Subtype.ext
        change c (r (x*y)).val = c (r x).val * c (r y).val
        rw [map_mul,Submonoid.coe_mul,map_mul] }
  let ψ := (weightedBlockCharacter w).comp b
  have hcont : Continuous (fun z => (b z).val) := (con.comp cont).subtype_mk _
  have e (z : R) (Y : Matrix n n ℂ) (h : (r z).val = NormedSpace.exp Y) :
      (b z).val.val = NormedSpace.exp (c Y) := by
    change c (r z).val = _
    rw [h]
    exact NormedSpace.map_exp c con Y
  refine ⟨ψ,detectionTime w,continuous_weightedBlockCharacter w b hcont,?_,?_⟩
  · intro z Y eq skY commuteY ortho
    have sk : (c Y)ᴴ = -c Y := by
      change star (c Y) = -c Y
      rw [← map_star,show star Y = -Y from skY,map_neg]
    have ortho' : unitaryTraceForm D (c Y) = 0 := by
      rw [← ce]
      have inv := unitaryTraceForm_conj (star U).property X Y
      exact inv.trans ortho
    have cc : Commute D (c Y) := by
      -- The trace-orthogonal direction lies in the centralizer when the
      -- character is evaluated on it. This is supplied below by a condition
      -- on the direction, not inferred from its exponential alone.
      rw [← ce]
      exact (show Commute X Y from commuteY).map c.toMonoidHom
    let Y' : labelBlockSubalgebra w := ⟨c Y,labelBlock_of_commute_diagonal w cc sep⟩
    apply Units.ext
    exact weightedBlockCharacter_exp_eq_one w Y' sk skD ortho' (b z) (e z Y eq)
  · intro z eq
    have sk : (c (detectionTime w • X))ᴴ = -c (detectionTime w • X) := by
      change star (c (detectionTime w • X)) = -c (detectionTime w • X)
      rw [← map_star,star_smul,star_trivial,show star X = -X from skew,smul_neg,map_neg]
    have diag : c (detectionTime w • X) = detectionTime w • D := by
      rw [show detectionTime w • X = ((detectionTime w : ℝ) : ℂ) • X from rfl,
        map_smul,ce]
      rfl
    have basis : c (detectionTime w • X) ∈ labelBlockSubalgebra w := by
      rw [diag]
      intro i j hij
      have ne : i ≠ j := fun h => hij (congrArg w h)
      simp [D,periodDiagonal,ne]
    let Y : labelBlockSubalgebra w := ⟨c (detectionTime w • X),basis⟩
    have h := weightedBlockCharacter_detects w nz Y sk diag (b z) (e z _ eq)
    intro one
    have changeOne : (weightedBlockCharacter w (b z) : ℂ) = 1 := congrArg Units.val one
    exact (by norm_num : (-1 : ℂ) ≠ 1) (h.symm.trans changeOne)

end CompactLascar
