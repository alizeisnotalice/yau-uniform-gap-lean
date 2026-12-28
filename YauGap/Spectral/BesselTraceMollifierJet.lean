module

public import YauGap.Spectral.BesselTraceMollifierEnergy
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set
open scoped ContDiff Convolution ENNReal Topology Pointwise

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem bessel_trace_eLpNorm_two (f : E → V) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ)^(1/2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  congr 1
  apply lintegral_congr
  intro x
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

set_option synthInstance.maxSize 256 in
/-- At a fixed mollification radius, strong L² convergence of the
profiles gives pointwise convergence of their true smoothed derivatives. -/
theorem bessel_trace_mollifier_deriv_limit (f : ℕ → E → V) (g : E → V)
    (hf : ∀ j, Continuous (f j)) (hF : ∀ j, HasCompactSupport (f j))
    (hg : Continuous g) (hG : HasCompactSupport g)
    (hLim : Tendsto (fun j => ∫⁻ x, ENNReal.ofReal (‖f j x-g x‖^2) ∂μ) atTop (𝓝 0))
    (i : ℕ) (x : E) :
    Tendsto (fun j => fderiv ℝ (besselTraceMollify μ (f j) i) x) atTop
      (𝓝 (fderiv ℝ (besselTraceMollify μ g i) x)) := by
  let φ : E → ℝ := (besselTraceApproxBump i).normed μ
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).precompL E
  let d := fderiv ℝ φ
  have hφ : ContDiff ℝ 1 φ := (besselTraceApproxBump i).contDiff_normed
  have hφS : HasCompactSupport φ := (besselTraceApproxBump i).hasCompactSupport_normed
  have hd : Continuous d := hφ.continuous_fderiv (by norm_num)
  have hdS : HasCompactSupport d := hφS.fderiv ℝ
  have hdm : MemLp d 2 μ := hd.memLp_of_hasCompactSupport hdS
  have hLim' : Tendsto (fun j => eLpNorm (fun y => f j y-g y) 2 μ) atTop (𝓝 0) := by
    have he (j : ℕ) := bessel_trace_eLpNorm_two μ (fun y => f j y-g y) ((hf j).sub hg).aestronglyMeasurable
    simp_rw [he]
    have h := hLim.ennrpow_const (1/2 : ℝ)
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1/2 : ℝ))] using h
  have hDer (F : E → V) (hF : Continuous F) :
      fderiv ℝ (besselTraceMollify μ F i) x = (d ⋆[L, μ] F) x :=
    (hφS.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hφ hF.locallyIntegrable x).fderiv
  have hDiff (j : ℕ) :
      fderiv ℝ (besselTraceMollify μ (f j) i) x -
        fderiv ℝ (besselTraceMollify μ g i) x =
          (d ⋆[L, μ] (fun y => f j y-g y)) x := by
    rw [hDer _ (hf j), hDer _ hg]
    have hFj : MemLp (f j) 2 μ := (hf j).memLp_of_hasCompactSupport (hF j)
    have hGm : MemLp g 2 μ := hg.memLp_of_hasCompactSupport hG
    have hDm : MemLp (fun y => f j y-g y) 2 μ := hFj.sub hGm
    have hA := (ConvolutionExists.of_memLp_memLp L hdm hDm x).distrib_add
      (ConvolutionExists.of_memLp_memLp L hdm hGm x)
    have hfun : (fun y => f j y-g y) + g = f j := by
      funext y
      exact sub_add_cancel _ _
    rw [hfun] at hA
    exact sub_eq_of_eq_add hA
  rw [tendsto_iff_edist_tendsto_0]
  simp_rw [eDist_eq_eNorm_sub, hDiff]
  letI : NormedSpace ℝ (E →L[ℝ] V) := inferInstance
  letI : NormedAddCommGroup (V →L[ℝ] E →L[ℝ] V) := inferInstance
  letI : NormedSpace ℝ (V →L[ℝ] E →L[ℝ] V) := inferInstance
  let C := ‖L‖ₑ * eLpNorm d 2 μ
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top (eNorm_ne_top (x := L)) hdm.eLpNorm_ne_top
  have hBound (j : ℕ) :
      ‖(d ⋆[L, μ] (fun y => f j y-g y)) x‖ₑ ≤ C * eLpNorm (fun y => f j y-g y) 2 μ :=
    by
      have h := eNorm_convolution_le L (μ := μ) (p := 2) (q := 2) hd.aestronglyMeasurable
        ((hf j).sub hg).aestronglyMeasurable x
      have he : (f j - g) = (fun y => f j y-g y) := by funext y; exact Pi.sub_apply _ _ _
      rw [he] at h
      exact h
  have hT := ENNReal.Tendsto.const_mul (a := C) hLim' (Or.inr hC)
  rw [mul_zero] at hT
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    (.of_forall fun _ => zero_le) (.of_forall hBound)

end YauGap.Spectral
