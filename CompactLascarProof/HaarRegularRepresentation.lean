module

public import CompactLascarProof.HilbertKernels
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section


/-! The real Hilbert-space regular representation on a compact group. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open MeasureTheory Set TopologicalSpace
namespace CompactLascar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

def haarWhole : PositiveCompacts G :=
  ⟨⟨univ,isCompact_univ⟩,by simp⟩

def compactHaar : Measure G := Measure.haarMeasure (haarWhole (G := G))

instance compactHaar_probability : IsProbabilityMeasure (compactHaar : Measure G) :=
  ⟨Measure.haarMeasure_self (K₀ := haarWhole (G := G))⟩

instance compactHaar_haar : Measure.IsHaarMeasure (compactHaar : Measure G) :=
  Measure.isHaarMeasure_haarMeasure (haarWhole (G := G))

instance compactHaar_regular : Measure.Regular (compactHaar : Measure G) :=
  Measure.regular_haarMeasure

def regularAct :
    G →* Gᵈᵐᵃ where
  toFun := fun g => DomMulAct.mk g⁻¹
  map_one' := by change MulOpposite.op ((1 : G)⁻¹) = 1; rw [inv_one,MulOpposite.op_one]
  map_mul' g h := by change MulOpposite.op ((g*h)⁻¹) = _; rw [mul_inv_rev]; rfl

variable (μ : Measure G) [Measure.IsMulLeftInvariant μ]

omit [CompactSpace G] [T2Space G] in
theorem regularAct_mul_apply (g h : G) (f : RealL2 μ) :
    regularAct (g*h) • f = regularAct g • (regularAct h • f) := by
  apply Lp.ext
  have hg : (regularAct g • (regularAct h • f) : RealL2 μ) =ᵐ[μ]
      (fun x => (regularAct h • f : RealL2 μ) (g⁻¹*x)) := DomMulAct.smul_Lp_ae_eq _ _
  have hh : (regularAct h • f : RealL2 μ) =ᵐ[μ] (fun x => f (h⁻¹*x)) :=
    DomMulAct.smul_Lp_ae_eq _ _
  have hgh : (regularAct (g*h) • f : RealL2 μ) =ᵐ[μ] (fun x => f ((g*h)⁻¹*x)) :=
    DomMulAct.smul_Lp_ae_eq _ _
  refine hgh.trans ?_
  refine Filter.EventuallyEq.trans ?_ hg.symm
  have pre := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp hh
  change (fun x => (regularAct h • f : RealL2 μ) (g⁻¹*x)) =ᵐ[μ]
    (fun x => f (h⁻¹*(g⁻¹*x))) at pre
  simpa only [mul_inv_rev,mul_assoc] using pre.symm

omit [CompactSpace G] [T2Space G] in
theorem regularAct_one_apply (f : RealL2 μ) : regularAct (G := G) 1 • f = f := by
  apply Lp.ext
  have h : (regularAct (G := G) 1 • f : RealL2 μ) =ᵐ[μ] (fun x => f ((1 : G)⁻¹*x)) :=
    DomMulAct.smul_Lp_ae_eq _ _
  simpa only [inv_one,one_mul] using h


def regularIsometry (g : G) : RealL2 μ ≃ₗᵢ[ℝ] RealL2 μ where
  toFun := fun f => regularAct (G := G) g • f
  invFun := fun f => regularAct (G := G) g⁻¹ • f
  left_inv f := by
    change regularAct (G := G) g⁻¹ • (regularAct g • f) = f
    rw [← regularAct_mul_apply μ,inv_mul_cancel,regularAct_one_apply]
  right_inv f := by
    change regularAct (G := G) g • (regularAct g⁻¹ • f) = f
    rw [← regularAct_mul_apply μ,mul_inv_cancel,regularAct_one_apply]
  map_add' := smul_add _
  map_smul' r f := smul_comm _ _ _
  norm_map' := DomMulAct.norm_smul_Lp _

def haarRegularRepresentation : G →* (RealL2 μ ≃ₗᵢ[ℝ] RealL2 μ) where
  toFun := regularIsometry μ
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro f
    change regularAct (G := G) 1 • f = f
    exact regularAct_one_apply μ f
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro f
    change regularAct (G := G) (g*h) • f = regularAct (G := G) g • regularAct (G := G) h • f
    exact regularAct_mul_apply μ g h f

omit [CompactSpace G] [T2Space G] in
theorem haarRegularRepresentation_coeFn (g : G) (f : RealL2 μ) :
    (haarRegularRepresentation μ g f : G → ℝ) =ᵐ[μ] (fun x => f (g⁻¹*x)) :=
  DomMulAct.smul_Lp_ae_eq _ f

def leftTranslateMap (g : G) : C(G,G) :=
  ⟨fun x => g⁻¹ * x,continuous_const.mul continuous_id⟩

omit [T2Space G] in
theorem haarRegularRepresentation_toLp [IsProbabilityMeasure μ] (g : G) (f : C(G,ℝ)) :
    haarRegularRepresentation μ g (ContinuousMap.toLp 2 μ ℝ f) =
      ContinuousMap.toLp 2 μ ℝ (f.comp (leftTranslateMap g)) := by
  apply Lp.ext
  refine (haarRegularRepresentation_coeFn μ g _).trans ?_
  have ae := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f
  have pre := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp ae
  exact pre.trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (f.comp (leftTranslateMap g))).symm

omit [T2Space G] in
theorem haarRegularRepresentation_continuous [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop]
    (f : RealL2 μ) : Continuous (fun g => haarRegularRepresentation μ g f) := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  exact (DomMulAct.continuous_mk.comp continuous_inv).smul continuous_const

end CompactLascar
