module
public import YauGap.Rotation.RootWedgeDyadicActual

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace ENNReal BigOperators Topology
namespace YauGap.Rotation
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
local notation "S" => sphere (0:F) 1

/-- Actual normal directional multiplier (projection of the radial source
direction onto the unit normal), bounded by one. -/
def rootWedgeRadialFactor (K:ℝ→ℝ)(t h:ℝ)(α:S→S→ℝ)(x y:S):ℝ:=
  rootWedgeRadialDerivative K t h x y*α x y

theorem root_wedge_radial_factor_measurable (K:ℝ→ℝ)(t h:ℝ)(α:S→S→ℝ)
    (hα:Measurable (Function.uncurry α)):
    Measurable (Function.uncurry (rootWedgeRadialFactor K t h α)):=
  (root_wedge_radial_measurable (F:=F) K t h).mul hα

theorem root_wedge_radial_factor_size {n:ℕ} (K:ℝ→ℝ) {t h C:ℝ} (ht:0<t) (hh:0<h) (hC:0≤C)
    (hDeriv:∀l∈Ioo 0 t, |deriv K l|≤C*edgeWeight n (l/t)/l^n)
    (α:S→S→ℝ)(hα:∀x y,|α x y|≤1)(x y:S):
    |rootWedgeRadialFactor K t h α x y|≤C*2^n/h^n := by
  unfold rootWedgeRadialFactor
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hα x y)).trans (root_wedge_radial_size K ht hh hC hDeriv x y)

theorem root_wedge_radial_factor_support (K:ℝ→ℝ)(t h:ℝ)(α:S→S→ℝ)(x y:S)
    (hxy:y∉ball x h):rootWedgeRadialFactor K t h α x y=0:=by
  simp [rootWedgeRadialFactor,root_wedge_radial_support K t h x y hxy]

theorem root_wedge_radial_factor_integrable (μ:Measure S) [IsFiniteMeasure μ]
    (K:ℝ→ℝ) {n:ℕ} {t h C A:ℝ} (ht:0<t) (hh:0<h) (hC:0≤C) (hA:0≤A)
    (hDeriv:∀l∈Ioo 0 t,|deriv K l|≤C*edgeWeight n (l/t)/l^n)
    (α:S→S→ℝ)(hα:Measurable (Function.uncurry α))(hαb:∀x y,|α x y|≤1)
    (G:S→ℝ) (hG:Measurable G) (hGbd:∀ᵐ y∂μ,|G y|≤A)
    (N:S→F) (hNm:Measurable N) (hN:∀ᵐ y∂μ,‖N y‖=1 ∧ ⟪(y:F),N y⟫_ℝ=0) (x:S) :
    Integrable (fun y=> (rootWedgeRadialFactor K t h α x y*G y) • directSphereTransport (y:F) (x:F) (N y)) μ := by
  apply Integrable.mono' (integrable_const (C*2^n/h^n*A))
  · have hk:Measurable (rootWedgeRadialDerivative K t h x):=by
      have hL:Measurable (fun y:S=>sphericalRotationDistance y x):=by unfold sphericalRotationDistance;fun_prop
      unfold rootWedgeRadialDerivative
      exact ((measurable_deriv K).comp hL).ite ((measurableSet_le measurable_const hL).inter
        ((measurableSet_lt hL measurable_const).inter (measurableSet_lt hL measurable_const))) measurable_const
    have hαx:Measurable (α x):=hα.comp (measurable_const.prodMk measurable_id)
    have hT:Measurable (fun y:S=>directSphereTransport (y:F) (x:F) (N y)):=by unfold directSphereTransport;fun_prop
    exact (((hk.mul hαx).mul hG).smul hT).aestronglyMeasurable
  · filter_upwards [hN,hGbd] with y hn hg
    rw [norm_smul,Real.norm_eq_abs,abs_mul,directSphereTransport_norm y x hn.2,hn.1,mul_one]
    exact mul_le_mul (root_wedge_radial_factor_size K ht hh hC hDeriv α hαb x y) hg (abs_nonneg _) (by positivity)

/-- Actual normal wedge annulus, with the true radial derivative and the
same shared finite profile list. The improved growth δκ is preserved as a
single factor, before any summation across scales. -/
theorem root_wedge_normal_factor_profile_scale {ι:Type*} (s:Finset ι)
    (μ ν:Measure S) [IsFiniteMeasure μ] [SFinite ν] (K:ℝ→ℝ) (n:ℕ)
    {t h C A δ κ:ℝ} (ht:0<t) (hh:0<h) (hC:0≤C) (hA:0≤A) (hδ:0≤δ) (hκ:0≤κ)
    (hDeriv:∀l∈Ioo 0 t, |deriv K l|≤C*edgeWeight n (l/t)/l^n)
    (α:S→S→ℝ)(hα:Measurable (Function.uncurry α))(hαb:∀x y,|α x y|≤1)
    (G:ι→S→ℝ) (hG:∀j∈s,Measurable (G j)) (hGbd:∀ᵐ y∂μ,∑ j∈s,(G j y)^2≤A^2)
    (N v:S→F) (hNm:Measurable N) (hvm:Measurable v)
    (hN:∀ᵐ y∂μ,‖N y‖=1 ∧ ⟪(y:F),N y⟫_ℝ=0) (hv:∀x:S,⟪(x:F),v x⟫_ℝ=0)
    (hμ:∀x:S,μ (ball x h)≤ENNReal.ofReal (δ*κ*h^n)) :
    (∑ j∈s,∫⁻ x,ENNReal.ofReal (rootWedgeSquared
      (∫ y,(rootWedgeRadialFactor K t h α x y*G j y) • directSphereTransport (y:F) (x:F) (N y)∂μ) (v x))∂ν) ≤
      ENNReal.ofReal ((C*2^n)^2*A^2*δ*κ*h)*rootWedgeProjectedEnergy n μ ν h N v := by
  let D:=ENNReal.ofReal (C*2^n/h^n)
  let B:=ENNReal.ofReal (δ*κ*h^n)
  have hSingle (j:ι) (hj:j∈s) : ∀ᵐ y∂μ,|G j y|≤A := by
    filter_upwards[hGbd] with y hy
    have hs:(G j y)^2≤∑ k∈s,(G k y)^2:=Finset.single_le_sum (fun k _=>sq_nonneg (G k y)) hj
    exact le_of_pow_le_pow_left₀ two_ne_zero hA (by rw [sq_abs]; exact hs.trans hy)
  have hEach (j:ι) (hj:j∈s) := root_wedge_actual_normal_annulus μ ν h
    (rootWedgeRadialFactor K t h α) (G j) N v (root_wedge_radial_factor_measurable K t h α hα) (hG j hj)
    hNm hvm hN hv (fun x=>root_wedge_radial_factor_integrable μ K ht hh hC hA hDeriv α hα hαb (G j) (hG j hj) (hSingle j hj) N hNm hN x)
    B D hμ (fun x y=>ENNReal.ofReal_le_ofReal (root_wedge_radial_factor_size K ht hh hC hDeriv α hαb x y))
    (root_wedge_radial_factor_support K t h α)
  calc
    _ ≤ ∑ j∈s,(D*D*B)*(∫⁻ y,∫⁻ x in ball y h,
      (ENNReal.ofReal (|G j y| *rootWedgeProjected N v x y))^2∂ν∂μ) := by
      apply Finset.sum_le_sum; exact hEach
    _ = (D*D*B)*(∑ j∈s,∫⁻ y,∫⁻ x in ball y h,
      (ENNReal.ofReal (|G j y| *rootWedgeProjected N v x y))^2∂ν∂μ) := by rw [Finset.mul_sum]
    _ ≤ (D*D*B)*(ENNReal.ofReal (A^2)*(∫⁻ y,∫⁻ x in ball y h,
      (ENNReal.ofReal (rootWedgeProjected N v x y))^2∂ν∂μ)) :=
      mul_le_mul_right (root_wedge_profile_joint_sum s μ ν h N v hNm hvm G hG A hA hGbd) _
    _ = _ := by
      unfold rootWedgeProjectedEnergy
      rw [←mul_assoc,←mul_assoc]
      congr 1
      dsimp [D,B]
      rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
        ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [pow_succ]
      field_simp
      ring


/-- For every point outside a positive distance from the actual source
carrier, the volume-point vector integral is eventually exactly the finite
annular sum. This is stronger than convergence needed in Fatou. -/
theorem root_wedge_dyadic_eventual_factor (μ:Measure S) (K:ℝ→ℝ) {t d:ℝ}
    (ht:0<t)(hd:0<d) (x:S) (α:S→S→ℝ) (G:S→ℝ) (N:S→F)
    (hsep:∀ᵐ y∂μ,d≤dist x y)
    (hI:∀j,Integrable (fun y=>(rootWedgeRadialFactor K t (rootWedgeDyadicRadius t j) α x y * G y) •
      directSphereTransport (y:F) (x:F) (N y)) μ) :
    ∀ᶠ k in atTop,
    (∑ j∈Finset.range k,∫ y,(rootWedgeRadialFactor K t (rootWedgeDyadicRadius t j) α x y * G y) •
      directSphereTransport (y:F) (x:F) (N y)∂μ)=
    ∫ y,(rootWedgeRadialFull K t x y*α x y*G y) • directSphereTransport (y:F) (x:F) (N y)∂μ := by
  have hZ : Tendsto (rootWedgeDyadicRadius t) atTop (𝓝 0) := by
    unfold rootWedgeDyadicRadius
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1))
  filter_upwards [hZ.eventually (Iio_mem_nhds hd)] with k hk
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards[hsep] with y hy
    have hl:d≤sphericalRotationDistance y x:=hy.trans (root_wedge_chord_le_angle x y)
    have hg:rootWedgeDyadicRadius t k≤sphericalRotationDistance y x:=hk.le.trans hl
    simp_rw [rootWedgeRadialFactor,mul_smul]
    rw [←Finset.sum_smul,root_wedge_dyadic_partition ht,rootWedgeRadialFull]
    simp [hg,hd.trans_le hl]
  · intro j hj; exact hI j


end YauGap.Rotation
