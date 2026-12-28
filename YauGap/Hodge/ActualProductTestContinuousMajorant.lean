module

public import YauGap.Hodge.ActualProductTestContinuousLimit
public import YauGap.Hodge.ActualProductTestWeakApprox

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap Real
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- A true L² derivative majorant valid on the whole round volume for
every member of the same scalar regularization. The actual dyadic
surface-to-volume Schur estimate is what makes the order-n singularity
square integrable; no uniform gradient bound on the sphere is assumed. -/
theorem actualProduct_continuous_potential_majorant {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D E₀:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hE:0≤E₀)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E₀/l^n)
    {G:V→ℝ}(hG:Continuous G):
    ∃ A:V→ℝ,Measurable A∧MemLp A 2 (sphereVolume n)∧(∀x,0≤A x)∧
      ∀j,∀ᵐ x∂sphereVolume n,‖gradient (radialExtension (surfaceRegularizedPotential M weight t k G j)) x‖≤A x:=by
  let μ:=surfaceMeasure M
  let ν:=sphereVolume n
  letI:IsFiniteMeasure μ:=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure ν:=finite_sphereVolume n
  obtain ⟨κ,hκ,hRow⟩:=surfaceDivergence_global_growth hM
  obtain ⟨C,hC,hCol⟩:=actualProduct_global_volume_growth n
  obtain ⟨B,hB,hDer⟩:=surfaceDivergence_transition_deriv_bound
  obtain ⟨L,hL⟩:=hM.1.exists_bound_of_continuousOn hG.continuousOn
  let m:=max L 0
  have hm:0≤m:=le_max_right _ _
  let a:V→ℝ≥0∞:=fun _=>1
  let J(x:V):ℝ≥0∞:=∫⁻ y,rootWedgeMetricTruncated n t x y*a y∂μ
  have hKm:Measurable (Function.uncurry (rootWedgeMetricTruncated (X:=V) n t)):=by
    have h:Measurable (fun p:V×V=>dist p.1 p.2):=measurable_fst.dist measurable_snd
    unfold rootWedgeMetricTruncated Function.uncurry
    exact (measurable_const.div (h.pow_const n)).ennreal_ofReal.ite
      ((measurableSet_lt measurable_const h).inter (measurableSet_lt h measurable_const)) measurable_const
  have hJ:Measurable J:=(hKm.mul (measurable_const.comp measurable_snd)).lintegral_prod_right'
  have hJf:(∫⁻ x,J x^2∂ν)≠⊤:=by
    apply ne_of_lt
    refine (root_wedge_truncated_derivative_schur μ ν n ht hκ hC
      (fun x s hs _=>hRow x s hs) (fun x s hs _=>hCol x s hs) a measurable_const).trans_lt ?_
    simp only[a,one_pow,lintegral_const,one_mul]
    exact ENNReal.mul_lt_top (by finiteness) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  have hJtop:∀ᵐ x∂ν,J x≠⊤:=by
    filter_upwards[ae_lt_top (hJ.pow_const (2:ℕ)) hJf] with x hx
    intro h
    rw[h,ENNReal.top_pow (by decide:(2:ℕ)≠0)] at hx
    exact (lt_irrefl _) hx
  have hJM:MemLp (fun x=> (J x).toReal) 2 ν:=by
    apply (memLp_two_iff_integrable_sq hJ.ennreal_toReal.aestronglyMeasurable).2
    simpa only[ENNReal.toReal_pow] using integrable_toReal_of_lintegral_ne_top (hJ.pow_const (2:ℕ)).aemeasurable hJf
  let K:=m*(4*B*D+E₀)
  have hK0:0≤K:=by dsimp[K];positivity
  let A(x:V):ℝ:=K*(J x).toReal
  refine ⟨A,measurable_const.mul hJ.ennreal_toReal,hJM.const_mul K,(fun x=>by dsimp[A];positivity),?_⟩
  intro j
  have hS:∀ᵐ x∂ν,‖x‖=1:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hOff:∀ᵐ x∂ν,x∉M:=ae_iff.2 (by simpa only[not_not,ofPred_mem_eq] using sphereVolume_interface_null hM)
  filter_upwards[hS,hOff,hJtop] with x hx hxM hxJ
  let F:=surfaceRegularizedPotential M weight t k G j
  have hF:=(actualProduct_regularized_continuous_charge hM hw ht htπ hI hG j).1
  have hEq:gradient (radialExtension F) x=roundGradient F x:=by
    rw[gradient_radialExtension_eq_sphereProjectedGradient hx (hF.differentiable_one _)]
    rfl
  rw[hEq]
  obtain ⟨hInt,hGrad⟩:=(actualProduct_regularized_continuous_charge hM hw ht htπ hI hG j).2 x
  rw[hGrad]
  let g(y:V):V:=(G y*deriv (surfaceRegularizedAngle n weight t k j) ⟪x,y⟫_ℝ)•sphereTangentProjection x y
  change ‖∫y,g y∂μ‖≤A x
  apply (norm_integral_le_integral_norm _).trans
  have hInt':Integrable (fun y=>‖g y‖) μ:=hInt.norm
  apply ENNReal.ofReal_le_ofReal_iff (by dsimp[A];positivity)|>.mp
  rw[ofReal_integral_eq_lintegral_ofReal hInt' (Eventually.of_forall fun _=>norm_nonneg _)]
  change (∫⁻ y,ENNReal.ofReal ‖g y‖∂μ)≤ENNReal.ofReal (K*(J x).toReal)
  rw[ENNReal.ofReal_mul hK0,ENNReal.ofReal_toReal hxJ,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards[ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
  have hxy:x≠y:=fun h=>hxM (h ▸ hy)
  have hBound:=actualProduct_regularized_kernel_bound hn hw ht htπ hD hE hB hDer hI hK hKd hx (hM.2.2.1 y hy) hxy j
  have hGy:‖G y‖≤m:=(hL y hy).trans (le_max_left _ _)
  have hfin:rootWedgeMetricTruncated n t x y≠⊤:=by unfold rootWedgeMetricTruncated;split_ifs <;> simp
  have hP:‖g y‖≤K*(rootWedgeMetricTruncated n t x y).toReal:=by
    unfold g
    rw[←smul_smul,norm_smul]
    exact (mul_le_mul hGy hBound (norm_nonneg _) hm).trans_eq (by dsimp[K];ring)
  exact (ENNReal.ofReal_le_ofReal hP).trans_eq (by rw[ENNReal.ofReal_mul hK0,ENNReal.ofReal_toReal hfin];simp[a])

end YauGap.Hodge
