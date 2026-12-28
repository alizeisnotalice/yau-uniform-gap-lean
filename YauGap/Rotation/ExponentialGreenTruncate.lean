module
public import YauGap.Rotation.ExponentialGreenL1
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public noncomputable section
open Set MeasureTheory Filter Real Metric
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

def greenTruncateScale (j:ℕ):ℝ:=π/(4*((j:ℝ)+1))

theorem greenTruncateScale_pos (j:ℕ):0<greenTruncateScale j:=by unfold greenTruncateScale; positivity

theorem greenTruncateScale_tendsto : Tendsto greenTruncateScale atTop (𝓝 0):=by
  have h : Tendsto (fun j:ℕ=>(1:ℝ)/((j:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have he:greenTruncateScale=fun j:ℕ=>π/4*(1/((j:ℝ)+1)):=by
    funext j
    unfold greenTruncateScale
    field_simp [show (j:ℝ)+1≠0 by positivity]
  rw [he]
  simpa using h.const_mul (π/4)

def greenFluxCutoff (j:ℕ) (a:ℝ):ℝ:=
  Real.smoothTransition (a/greenTruncateScale j-1) *
    Real.smoothTransition ((π-a)/greenTruncateScale j-1)

theorem greenFluxCutoff_continuous (j:ℕ):Continuous (greenFluxCutoff j):=by
  unfold greenFluxCutoff
  exact ((show ContDiff ℝ 0 Real.smoothTransition from Real.smoothTransition.contDiff).continuous.comp
      ((continuous_id.div_const _).sub continuous_const)).mul
    ((show ContDiff ℝ 0 Real.smoothTransition from Real.smoothTransition.contDiff).continuous.comp
      (((continuous_const.sub continuous_id).div_const _).sub continuous_const))

theorem greenFluxCutoff_bounds (j:ℕ) (a:ℝ):0≤greenFluxCutoff j a ∧ greenFluxCutoff j a≤1:=by
  unfold greenFluxCutoff
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

theorem greenFluxCutoff_eq_zero (j:ℕ) {a:ℝ}
    (ha:a≤greenTruncateScale j ∨ π-greenTruncateScale j≤a):
    greenFluxCutoff j a=0:=by
  unfold greenFluxCutoff
  rcases ha with ha|ha
  · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
      ((div_le_one (greenTruncateScale_pos j)).mpr ha)),zero_mul]
  · have hz : Real.smoothTransition ((π-a)/greenTruncateScale j-1)=0:=
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
        ((div_le_one (greenTruncateScale_pos j)).mpr (by linarith)))
    rw [hz,mul_zero]

theorem greenFluxCutoff_eq_one (j:ℕ) {a:ℝ}
    (ha:2*greenTruncateScale j≤a) (ha':a≤π-2*greenTruncateScale j):
    greenFluxCutoff j a=1:=by
  unfold greenFluxCutoff
  have hε:=greenTruncateScale_pos j
  rw [Real.smoothTransition.one_of_one_le (by apply le_sub_iff_add_le.mpr; apply (le_div_iff₀ hε).mpr; linarith),
    Real.smoothTransition.one_of_one_le (by apply le_sub_iff_add_le.mpr; apply (le_div_iff₀ hε).mpr; linarith),one_mul]

theorem greenFluxCutoff_eventually_one_uIcc {l:ℝ} (hl:l∈Ioo 0 π):
    ∀ᶠ j in atTop, ∀ a∈uIcc (π/2) l,greenFluxCutoff j a=1:=by
  let e:=min (min (π/2) l) (min (π/2) (π-l))/4
  have he:0<e:=by dsimp [e]; positivity [hl.1,sub_pos.mpr hl.2,pi_pos]
  filter_upwards [greenTruncateScale_tendsto (Iio_mem_nhds he)] with j hj
  change greenTruncateScale j<e at hj
  intro a ha
  have hε:=greenTruncateScale_pos j
  have e1:e≤min (π/2) l /4:=div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have e2:e≤min (π/2) (π-l)/4:=div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  apply greenFluxCutoff_eq_one j
  · linarith [ha.1,e1]
  · have H := max_le (show π/2≤π-2*greenTruncateScale j by
        linarith [e2,min_le_left (π/2) (π-l)])
      (show l≤π-2*greenTruncateScale j by
        linarith [e2,min_le_right (π/2) (π-l)])
    exact ha.2.trans H

def greenTruncatedFlux (n:ℕ) (weight:ℝ) (F:ℝ→ℝ) (j:ℕ) (a:ℝ):ℝ:=
    greenFluxCutoff j a * F a/(weight*Real.sin a^n)

theorem greenTruncatedFlux_continuous (n:ℕ) {weight:ℝ} {F:ℝ→ℝ}
    (hω:0<weight) (hF:ContinuousOn F (Ioo 0 π)) (j:ℕ):
    Continuous (greenTruncatedFlux n weight F j):=by
  apply continuous_iff_continuousAt.mpr
  intro a
  by_cases ha:a∈Ioo 0 π
  · have hFa:ContinuousAt F a:= (hF a ha).continuousAt (Ioo_mem_nhds ha.1 ha.2)
    exact ((greenFluxCutoff_continuous j).continuousAt.mul hFa).div
      (continuous_const.mul (Real.continuous_sin.pow _)).continuousAt
      (mul_pos hω (pow_pos (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2) n)).ne'
  · have hε:=greenTruncateScale_pos j
    have hzero:greenTruncatedFlux n weight F j=ᶠ[𝓝 a] fun _=>0:=by
      rcases not_and_or.mp ha with ha|ha
      · filter_upwards [Iio_mem_nhds (show a<greenTruncateScale j by linarith)] with x hx
        simp [greenTruncatedFlux,greenFluxCutoff_eq_zero j (Or.inl hx.le)]
      · filter_upwards [Ioi_mem_nhds (show π-greenTruncateScale j<a by linarith)] with x hx
        simp [greenTruncatedFlux,greenFluxCutoff_eq_zero j (Or.inr hx.le)]
    exact continuousAt_const.congr hzero.symm

def greenTruncatedPotential (n:ℕ) (weight:ℝ) (F:ℝ→ℝ) (j:ℕ) (l:ℝ):ℝ:=
    ∫ a in π/2..l,greenTruncatedFlux n weight F j a

theorem greenTruncatedPotential_hasDerivAt (n:ℕ) {weight:ℝ} {F:ℝ→ℝ}
    (hω:0<weight) (hF:ContinuousOn F (Ioo 0 π)) (j:ℕ) (l:ℝ):
    HasDerivAt (greenTruncatedPotential n weight F j) (greenTruncatedFlux n weight F j l) l:=by
  have hc:=greenTruncatedFlux_continuous n hω hF j
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem greenTruncatedPotential_C1 (n:ℕ) {weight:ℝ} {F:ℝ→ℝ}
    (hω:0<weight) (hF:ContinuousOn F (Ioo 0 π)) (j:ℕ):
    ContDiff ℝ 1 (greenTruncatedPotential n weight F j):=by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun l=>(greenTruncatedPotential_hasDerivAt n hω hF j l).differentiableAt,?_⟩
  have he : deriv (greenTruncatedPotential n weight F j)=greenTruncatedFlux n weight F j:=
    funext fun l=>(greenTruncatedPotential_hasDerivAt n hω hF j l).deriv
  rw [he]
  exact greenTruncatedFlux_continuous n hω hF j

theorem greenTruncatedPotential_eventually_eq (n:ℕ) {weight l:ℝ} {F:ℝ→ℝ} (hl:l∈Ioo 0 π):
    ∀ᶠ j in atTop, greenTruncatedPotential n weight F j l=greenFluxPrimitive n weight F l := by
  filter_upwards [greenFluxCutoff_eventually_one_uIcc hl] with j hj
  rw [greenTruncatedPotential,greenFluxPrimitive,if_pos hl]
  apply intervalIntegral.integral_congr
  intro a ha
  simp [greenTruncatedFlux,hj a ha]

theorem greenTruncatedPotential_weighted_bound (n:ℕ) {weight B l:ℝ} {F:ℝ→ℝ}
    (hω:0<weight) (hB:0≤B) (hl:l∈Ioo 0 π) (hF:∀ a∈Ioo 0 π,|F a|≤B) (j:ℕ):
    |greenTruncatedPotential n weight F j l| *(weight*Real.sin l^n)≤B*(π/2):=by
  have he:greenTruncatedPotential n weight F j l=greenFluxPrimitive n weight
      (fun a=>greenFluxCutoff j a * F a) l:=by
    simp only [greenTruncatedPotential,greenFluxPrimitive,if_pos hl,greenTruncatedFlux]
  rw [he]
  apply greenFluxPrimitive_weighted_bound n hω hB hl
  intro a ha
  have hβ:=greenFluxCutoff_bounds j a
  rw [abs_mul,abs_of_nonneg hβ.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hβ.2).trans (hF a ha)

end YauGap.Rotation
