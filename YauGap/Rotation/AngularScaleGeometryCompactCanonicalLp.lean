module
public import YauGap.Rotation.AngularScaleGeometryCompactTraceStrong
public import YauGap.Rotation.ExponentialAngularApproxLimit
public import YauGap.Rotation.ExponentialCompactSmoothPhysical

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge Harmonic Limit Sampling

section L2Transfer
variable {X F:Type*}[MeasurableSpace X][NormedAddCommGroup F][InnerProductSpace ℝ F]
  [CompleteSpace F] {μ:Measure X}

theorem angularScale_Lp_diff_sq {u v:Lp F 2 μ}{f g:X→F}
    (hu:u=ᵐ[μ]f)(hv:v=ᵐ[μ]g):
    ‖u-v‖^2=∫x,‖f x-g x‖^2∂μ:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v,hu,hv] with x hx hux hvx
  rw [hx,Pi.sub_apply,hux,hvx,real_inner_self_eq_norm_sq]

theorem angularScale_Lp_strong_real {u:ℕ→Lp F 2 μ}{v:Lp F 2 μ}
    {f:ℕ→X→F}{g:X→F}(hu:∀j,u j=ᵐ[μ]f j)(hv:v=ᵐ[μ]g)
    (h:Tendsto u atTop (𝓝 v)):
    Tendsto (fun j=>∫x,‖f j x-g x‖^2∂μ) atTop (𝓝 0):=by
  have hN: Tendsto (fun j=>‖u j-v‖^2) atTop (𝓝 (0:ℝ)) := by
    simpa only [zero_pow (by decide : (2:ℕ)≠0)] using (tendsto_iff_norm_sub_tendsto_zero.mp h).pow 2
  exact hN.congr (fun j=>angularScale_Lp_diff_sq (hu j) hv)

theorem angularScale_real_strong_Lp {f:ℕ→X→F}{g:X→F}
    (hf:∀j,MemLp (f j) 2 μ)(hg:MemLp g 2 μ)
    (h:Tendsto (fun j=>∫x,‖f j x-g x‖^2∂μ) atTop (𝓝 0)):
    Tendsto (fun j=>(hf j).toLp _) atTop (𝓝 (hg.toLp _)):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hEq(j:ℕ):Real.sqrt (∫x,‖f j x-g x‖^2∂μ)=‖(hf j).toLp (f j)-hg.toLp g‖:=by
    rw [←angularScale_Lp_diff_sq (hf j).coeFn_toLp hg.coeFn_toLp,Real.sqrt_sq (norm_nonneg _)]
  have h':Tendsto (fun j=>Real.sqrt (∫x,‖f j x-g x‖^2∂μ)) atTop (𝓝 0):=by
    simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp h
  exact h'.congr hEq

theorem angularScale_strong_pairing_limit {u v:ℕ→X→F}{f g:X→F}
    (hu:∀j,MemLp (u j) 2 μ)(hv:∀j,MemLp (v j) 2 μ)
    (hf:MemLp f 2 μ)(hg:MemLp g 2 μ)
    (hU:Tendsto (fun j=>∫x,‖u j x-f x‖^2∂μ) atTop (𝓝 0))
    (hV:Tendsto (fun j=>∫x,‖v j x-g x‖^2∂μ) atTop (𝓝 0)):
    Tendsto (fun j=>∫x,⟪u j x,v j x⟫_ℝ∂μ) atTop (𝓝 (∫x,⟪f x,g x⟫_ℝ∂μ)):=by
  have h:= (angularScale_real_strong_Lp hu hf hU).inner (𝕜:=ℝ) (angularScale_real_strong_Lp hv hg hV)
  have hEq(j:ℕ):⟪(hu j).toLp (u j),(hv j).toLp (v j)⟫_ℝ=(∫x,⟪u j x,v j x⟫_ℝ∂μ):=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hu j).coeFn_toLp,(hv j).coeFn_toLp] with x hux hvx
    rw [hux,hvx]
  have h0:⟪hf.toLp f,hg.toLp g⟫_ℝ=(∫x,⟪f x,g x⟫_ℝ∂μ):=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hfx hgx
    rw [hfx,hgx]
  rw [h0] at h
  exact h.congr hEq

end L2Transfer

section Mass
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}[IsFiniteMeasure μ]

theorem angularScale_Lp_abs_mass_limit {u:ℕ→Lp ℝ 2 μ}{v:Lp ℝ 2 μ}
    {f:ℕ→X→ℝ}{g:X→ℝ}(hu:∀j,u j=ᵐ[μ]f j)(hv:v=ᵐ[μ]g)
    (h:Tendsto u atTop (𝓝 v)):
    Tendsto (fun j=>∫x,|f j x|∂μ) atTop (𝓝 (∫x,|g x|∂μ)):=by
  have hf(j:ℕ):Integrable (f j) μ:=(MemLp.ae_eq (hu j) (Lp.memLp _)).integrable (by norm_num)
  have hg:Integrable g μ:=(MemLp.ae_eq hv (Lp.memLp _)).integrable (by norm_num)
  have hNorm:=strongLp_two_norm_integral h
  have hNorm':Tendsto (fun j=>∫x,‖f j x-g x‖∂μ) atTop (𝓝 0):=by
    apply hNorm.congr
    intro j
    apply integral_congr_ae
    filter_upwards [hu j,hv] with x h1 h2
    rw [h1,h2]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _=>norm_nonneg _) _ hNorm'
  intro j
  rw [←integral_sub (hf j).abs hg.abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono ((hf j).abs.sub hg.abs).norm ((hf j).sub hg).norm
  intro x
  simp only [Real.norm_eq_abs]
  exact abs_abs_sub_abs_le_abs_sub _ _

end Mass

end YauGap.Rotation
