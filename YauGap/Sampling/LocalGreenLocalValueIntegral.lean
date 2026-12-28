module

public import YauGap.Sampling.LocalGreenLocalValueModulus
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Genuine differentiation of the conformal primary surface integral
at points a positive distance from the source carrier -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

namespace YauGap.Sampling

open YauGap.Geometry InnerProductSpace

variable {n : ℕ}

def localChordProjectionL (x : E (n+2)) : E (n+2)→L[ℝ] E (n+2) :=
  ContinuousLinearMap.id ℝ _-(innerSL ℝ x).smulRight x

theorem localChordProjectionL_apply (x w : E (n+2)) :
    localChordProjectionL x w=roundProjection x w := by
  unfold localChordProjectionL roundProjection
  simp [real_inner_comm]

/-- True differentiation of the off-carrier integral. The radius of
the differentiability neighborhood is uniform in all source points. -/
theorem localChordPotential_hasFDerivAt (hn : 2≤n)
    (η : Measure (E (n+2))) [IsFiniteMeasure η]
    (S : Set (E (n+2))) (hS : MeasurableSet S)
    (x : E (n+2)) {ε B : ℝ} (hε : 0<ε) (hB : 0≤B)
    (hDist : ∀ y∈S,ε≤dist x y) (charge : E (n+2)→ℝ) (hm : Measurable charge)
    (hCharge : ∀ y∈S,|charge y|≤B) :
    HasFDerivAt (localChordPotential n η S charge)
      (innerSL ℝ (∫ y in S,charge y • localChordAmbientGradient n x y∂η)) x := by
  let ν:=η.restrict S
  let F z y := charge y*localChordValue n z y
  let V z y := charge y • localChordAmbientGradient n z y
  let D z y := innerSL ℝ (V z y)
  let C := B*((n:ℝ)-1)*(ε/2)^(-(n:ℝ))
  have hn' : 0≤(n:ℝ)-1:=sub_nonneg.mpr (by exact_mod_cast (show 1≤n by omega))
  have hDm (z:E (n+2)) : Measurable (V z) :=
    hm.smul (localChordAmbientGradient_measurable z)
  have hBound (y:E (n+2)) (hy:y∈S) (z:E (n+2)) (hz:z∈ball x (ε/2)) :
      ε/2≤dist z y := by
    have h := dist_triangle x z y
    rw [dist_comm x z] at h
    linarith [mem_ball.mp hz,hDist y hy]
  have hNorm : ∀ᵐ y∂ν,∀ z∈ball x (ε/2),‖V z y‖≤C := by
    filter_upwards [ae_restrict_mem (μ:=η) hS] with y hy
    intro z hz
    have h := hBound y hy z hz
    rw [norm_smul,Real.norm_eq_abs,localChordAmbientGradient_norm n (by omega) ((half_pos hε).trans_le h)]
    calc
      _≤ B*(((n:ℝ)-1)*(ε/2)^(-(n:ℝ))) := mul_le_mul (hCharge y hy)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (half_pos hε) h
          (neg_nonpos.mpr (Nat.cast_nonneg n))) hn') (by positivity) hB
      _=_:=by dsimp [C];ring
  have hVI : Integrable (V x) ν := by
    apply Integrable.of_bound (hDm x).aestronglyMeasurable C
    exact hNorm.mono fun y hy=>hy x (mem_ball_self (half_pos hε))
  have hFI : Integrable (F x) ν := by
    apply Integrable.of_bound (hm.mul (localChordValue_measurable x)).aestronglyMeasurable
      (B*ε^(1-(n:ℝ)))
    filter_upwards [ae_restrict_mem (μ:=η) hS] with y hy
    have hh:=hDist y hy
    change ‖charge y*localChordValue n x y‖≤_
    rw [Real.norm_eq_abs,abs_mul,localChordValue,abs_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
    exact mul_le_mul (hCharge y hy) (Real.rpow_le_rpow_of_nonpos hε hh (by linarith))
      (by positivity) hB
  have hDiff : ∀ᵐ y∂ν,∀z∈ball x (ε/2),HasFDerivAt (F · y) (D z y) z := by
    filter_upwards [ae_restrict_mem (μ:=η) hS] with y hy
    intro z hz
    have h := (localChordValue_hasFDerivAt n ((half_pos hε).trans_le (hBound y hy z hz))).const_mul (charge y)
    change HasFDerivAt (fun z=>charge y*localChordValue n z y)
      (charge y • innerSL ℝ (localChordAmbientGradient n z y)) z at h
    simpa only [D,V,map_smul] using h
  have hDN : ∀ᵐ y∂ν,∀z∈ball x (ε/2),‖D z y‖≤C := by
    filter_upwards [hNorm] with y hy
    intro z hz
    rw [show D z y=innerSL ℝ (V z y) from rfl,innerSL_apply_norm]
    exact hy z hz
  have hDm' : AEStronglyMeasurable (D x) ν :=
    ((innerSL ℝ (E:=E (n+2))).continuous.measurable.comp (hDm x)).aestronglyMeasurable
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=F) (F':=D) (μ:=ν) (bound:=fun _=>C)
    (ball_mem_nhds x (half_pos hε))
    (Eventually.of_forall fun z=>(hm.mul (localChordValue_measurable z)).aestronglyMeasurable)
    hFI hDm' hDN (integrable_const C) hDiff
  have he : (∫ y,D x y∂ν) = innerSL ℝ (∫ y,V x y∂ν) := by
    change (∫ y,(innerSL ℝ (E:=E (n+2))) (V x y)∂ν)=_
    exact (innerSL ℝ (E:=E (n+2))).integral_comp_comm hVI
  rw [he] at h
  exact h

theorem localChordPotential_sphereGradient (hn : 2≤n)
    (η : Measure (E (n+2))) [IsFiniteMeasure η]
    (S : Set (E (n+2))) (hS : MeasurableSet S)
    (x : E (n+2)) {ε B : ℝ} (hε : 0<ε) (hB : 0≤B)
    (hDist : ∀ y∈S,ε≤dist x y) (charge : E (n+2)→ℝ) (hm : Measurable charge)
    (hCharge : ∀ y∈S,|charge y|≤B) :
    sphereProjectedGradient (localChordPotential n η S charge) x =
      ∫ y in S,charge y • localChordTangentGradient n x y∂η := by
  let ν:=η.restrict S
  let v y := charge y • localChordAmbientGradient n x y
  have hn' : 0≤(n:ℝ)-1:=sub_nonneg.mpr (by exact_mod_cast (show 1≤n by omega))
  have hV : Integrable v ν := by
    apply Integrable.of_bound (hm.smul (localChordAmbientGradient_measurable x)).aestronglyMeasurable
      (B*((n:ℝ)-1)*ε^(-(n:ℝ)))
    filter_upwards [ae_restrict_mem (μ:=η) hS] with y hy
    change ‖charge y • localChordAmbientGradient n x y‖≤_
    have h := hDist y hy
    rw [norm_smul,Real.norm_eq_abs,localChordAmbientGradient_norm n (by omega) (hε.trans_le h)]
    calc
      _≤B*(((n:ℝ)-1)*ε^(-(n:ℝ))) := mul_le_mul (hCharge y hy)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hε h
          (neg_nonpos.mpr (Nat.cast_nonneg n))) hn') (by positivity) hB
      _=_:=by ring
  have hD:=localChordPotential_hasFDerivAt hn η S hS x hε hB hDist charge hm hCharge
  have hG : gradient (localChordPotential n η S charge) x=∫ y,v y∂ν := by
    unfold gradient
    rw [hD.fderiv]
    exact (toDual ℝ (E (n+2))).symm_apply_apply _
  unfold sphereProjectedGradient
  rw [hG,←localChordProjectionL_apply]
  rw [←(localChordProjectionL x).integral_comp_comm hV]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by
    change localChordProjectionL x (charge y • localChordAmbientGradient n x y)=_
    rw [map_smul,localChordProjectionL_apply]
    rfl

end YauGap.Sampling
