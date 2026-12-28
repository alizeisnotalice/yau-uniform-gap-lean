module

public import YauGap.Spectral.NormalChainPhysicalSignedRadial
public import YauGap.Spectral.NormalChainLimit

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ}

noncomputable def normalChainLimitDivergence (F : Lp ℝ 2 (sideMeasure (unitSphere n)))
    (G : Lp (E (n+2)) 2 (sideMeasure (unitSphere n))) :=
  normalChainDensity (sphereVolume n) (fun y=>(n:ℝ)*|F y| * ‖G y‖)

theorem normal_chain_limit_divergence_integrable (F : Lp ℝ 2 (sideMeasure (unitSphere n)))
    (G : Lp (E (n+2)) 2 (sideMeasure (unitSphere n))) :
    Integrable (fun y=>(n:ℝ)*|F y| * ‖G y‖) (sphereVolume n) := by
  have h : Integrable (fun y=>‖F y‖*‖G y‖) (sideMeasure (unitSphere n)) :=
    (Lp.memLp F).norm.integrable_mul (Lp.memLp G).norm
  have he : Integrable (fun y=>|F y| * ‖G y‖) (sphereVolume n) := by
    rw [← sideMeasure_unitSphere]
    simpa only [Real.norm_eq_abs] using h
  simpa only [mul_assoc] using he.const_mul (n:ℝ)

theorem normal_chain_limit_divergence_finite (F : Lp ℝ 2 (sideMeasure (unitSphere n)))
    (G : Lp (E (n+2)) 2 (sideMeasure (unitSphere n))) : IsFiniteMeasure (normalChainLimitDivergence F G) :=
  normal_chain_density_finite _ _ (normal_chain_limit_divergence_integrable F G) (ae_of_all _ fun _=>by positivity)

theorem normal_chain_limit_divergence_support (F : Lp ℝ 2 (sideMeasure (unitSphere n)))
    (G : Lp (E (n+2)) 2 (sideMeasure (unitSphere n))) :
    ∀ᵐ y ∂normalChainLimitDivergence F G,y∈sphere (0:E (n+2)) 1 :=
  normal_chain_density_ae _ _ (by rw [bessel_trace_sphere_volume_eq];exact ae_restrict_mem isClosed_sphere.measurableSet)

/-- True limiting radial bound at any interior chain index.  The signed
prelimit boundary source is the chainpair with the previous gradient
and the next potential. No convergence of the tensor-valued
Radon--Nikodym representatives is needed. -/
theorem normal_chain_actual_radial_limit
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (c : ∀ i,Separation.Round n→Bool)
    (hc : ∀ i,Separation.GlobalSides (Separation.wall (M i)) (c i))
    (r : ℕ→ℝ) (hr : ∀ i,0<r i)
    (g q u v : ∀ i,testSpace (hM i))
    (P : ∀ i,NormalChainPhysicalPair (hM i) (hc i) (r i) (g i) (q i))
    (Q : ∀ i,NormalChainPhysicalPair (hM i) (hc i) (r i) (q i) (u i))
    (R : ∀ i,NormalChainPhysicalPair (hM i) (hc i) (r i) (u i) (v i))
    (F : Lp ℝ 2 (sideMeasure (unitSphere n))) (G : Lp (E (n+2)) 2 (sideMeasure (unitSphere n)))
    (hF : Tendsto (fun i=>normalChainFullValue (normalChainBulkJet (hM i) (r i) (v i)) (R i).d) atTop (𝓝 F))
    (hG : ∀ z : Lp (E (n+2)) 2 (sideMeasure (unitSphere n)),
      Tendsto (fun i=>⟪sideGradientL2 (unitSphere n) (normalChainBulkJet (hM i) (r i) (q i)).val,z⟫_ℝ) atTop (𝓝 ⟪G,z⟫_ℝ))
    (hH : Tendsto (fun i=>2*B (hM i) (g i) (q i)) atTop (𝓝 0))
    (K L : ℝ) (hK : 0≤K) (hL : 0≤L)
    (hK' : ∀ i,‖sideGradientL2 (unitSphere n) (normalChainBulkJet (hM i) (r i) (q i)).val‖≤K)
    (hL' : ∀ i,(∫ y,((R i).v y)^2 ∂sphereVolume n)+(R i).bulkEnergy.real univ≤L)
    (hVol : Tendsto (fun i=>(Q i).divergenceVolume.real univ) atTop (𝓝 0))
    (η : Measure (BesselTraceSphere (E (n+2)))) [IsFiniteMeasure η]
    (hη : NormalChainWeakMeasure (fun i=>normalChainSphericalMeasure (Q i).bulkEnergy) η)
    (x : BesselTraceSphere (E (n+2))) :
    BesselTraceRadialBound η (normalChainSphericalMeasure (normalChainLimitDivergence F G)) n x := by
  intro b hb hs hB
  let ρ y := normalChainAngularRadius (x:E (n+2)) y
  let Y := besselTraceSphereCutoff (x:E (n+2)) b
  let A (y : BesselTraceSphere (E (n+2))) := Real.cos (ρ y)*normalChainRadialCutoff b (ρ y)
  let B₁ (y : BesselTraceSphere (E (n+2))) := Real.sin (ρ y)*b (ρ y)
  let Z (y : E (n+2)) := Real.sin (ρ y)*normalChainRadialCutoff b (ρ y)
  have hY : ContDiff ℝ ∞ Y := bessel_trace_sphere_cutoff_smooth _ hb hs
  have hYt (y : E (n+2)) (hy : ‖y‖=1) : ⟪y,Y y⟫_ℝ=0 :=
    (real_inner_comm _ _).trans (bessel_trace_sphere_cutoff_tangent _ y hy b)
  obtain ⟨C,hC⟩ := (isCompact_sphere (0:E (n+2)) 1).exists_bound_of_continuousOn hY.continuous.continuousOn
  have hCY (y : E (n+2)) (hy : ‖y‖=1) : ‖Y y‖≤C := hC y (by simpa [Metric.mem_sphere,dist_zero_right] using hy)
  have hD := normal_chain_chainpair_limit M hM c hc r hr g q u v P R Y hY hYt F G hF hG hH K L hK hL hK' hL'
  have he (i : ℕ) : (∫ y,(Q i).b y*⟪surfaceGradient (M i) (Q i).a y,Y y⟫_ℝ ∂surfaceMeasure (M i)) =
      ∫ y,(R i).a y*⟪surfaceGradient (M i) (P i).b y,Y y⟫_ℝ ∂surfaceMeasure (M i) := by
    have h₁ := eqOn_of_surfaceL2_eq (hM i) (Q i).hb.continuous (R i).ha.continuous
      ((Q i).bRep.symm.trans (R i).aRep)
    have h₂ := eqOn_of_surfaceL2_eq (hM i) (Q i).ha.continuous (P i).hb.continuous
      ((Q i).aRep.symm.trans (P i).bRep)
    have hgrad := surfaceGradient_congr (hM i).2.2.2.1 ((Q i).ha.differentiable (by simp))
      ((P i).hb.differentiable (by simp)) h₂
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure (E (n+2)))) (hM i).1.measurableSet] with y hy
    change (Q i).b y*⟪surfaceGradient (M i) (Q i).a y,Y y⟫_ℝ=_
    rw [h₁ hy,hgrad hy]
  have hSrc := hD.congr (fun i=>(he i).symm)
  have hCut := (normal_chain_radial_cutoff_smooth hb hs).1.continuous
  have hρ : Continuous (fun y : BesselTraceSphere (E (n+2))=>ρ y) :=
    bessel_trace_angular_radius_continuous x
  have hA : Continuous A := (Real.continuous_cos.comp hρ).mul (hCut.comp hρ)
  have hB' : Continuous B₁ := (Real.continuous_sin.comp hρ).mul (hb.continuous.comp hρ)
  obtain ⟨C₁,hC₁⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨C₂,hC₂⟩ := isCompact_univ.exists_bound_of_continuousOn hB'.continuousOn
  have hTA := hη A hA ⟨C₁,fun y=>by simpa only [Real.norm_eq_abs] using hC₁ y (mem_univ _)⟩
  have hTB := hη B₁ hB' ⟨C₂,fun y=>by simpa only [Real.norm_eq_abs] using hC₂ y (mem_univ _)⟩
  have hLeft := ((tendsto_const_nhds (x:=(n:ℝ))).mul hTA).sub hTB
  have hRight := hSrc.neg.add ((tendsto_const_nhds (x:=C)).mul hVol)
  have hfA : Measurable (fun t:ℝ=>Real.cos t*normalChainRadialCutoff b t) := (Real.continuous_cos.mul hCut).measurable
  have hfB : Measurable (fun t:ℝ=>Real.sin t*b t) := (Real.continuous_sin.mul hb.continuous).measurable
  have heA (μ : Measure (BesselTraceSphere (E (n+2)))) :
      (∫ t,Real.cos t*normalChainRadialCutoff b t ∂besselTraceRadialPush μ x) = ∫ y,A y ∂μ := by
    rw [besselTraceRadialPush,integral_map (bessel_trace_angular_radius_continuous x).measurable.aemeasurable hfA.aestronglyMeasurable]
    rfl
  have heB (μ : Measure (BesselTraceSphere (E (n+2)))) :
      (∫ t,Real.sin t*b t ∂besselTraceRadialPush μ x) = ∫ y,B₁ y ∂μ := by
    rw [besselTraceRadialPush,integral_map (bessel_trace_angular_radius_continuous x).measurable.aemeasurable hfB.aestronglyMeasurable]
    rfl
  have hLe := le_of_tendsto_of_tendsto' hLeft hRight (fun i=>by
    have ht := normal_chain_physical_signed_radial (Q i) (hr i) x b hb hs hB C hCY
    change (n:ℝ)*(∫ t,Real.cos t*normalChainRadialCutoff b t ∂besselTraceRadialPush
      (normalChainSphericalMeasure (Q i).bulkEnergy) x) -
      (∫ t,Real.sin t*b t ∂besselTraceRadialPush (normalChainSphericalMeasure (Q i).bulkEnergy) x) ≤ _ at ht
    rwa [heA,heB] at ht)
  have hZ : Continuous Z :=
    (Real.continuous_sin.comp (Real.continuous_arccos.comp (continuous_const.inner continuous_id))).mul
      (hCut.comp (Real.continuous_arccos.comp (continuous_const.inner continuous_id)))
  have hZNorm (y : E (n+2)) (hy : ‖y‖=1) : ‖Y y‖=Z y := by
    have hCut₀ : 0≤normalChainRadialCutoff b (ρ y) := integral_nonneg (indicator_nonneg fun t _=>(hB t).1)
    change ‖normalChainRadialCutoff b (ρ y) • normalChainRadialVector (x:E (n+2)) y‖=_
    rw [norm_smul,Real.norm_of_nonneg hCut₀,normal_chain_radial_vector_norm _ _
      (by simpa only [mem_sphere,dist_zero_right] using x.property) hy]
    exact mul_comm _ _
  have hfI := normal_chain_limit_divergence_integrable F G
  have hYB : ∀ᵐ y ∂sphereVolume n,‖Y y‖≤C := by
    rw [bessel_trace_sphere_volume_eq]
    exact (ae_restrict_mem isClosed_sphere.measurableSet).mono fun y hy=>hCY y (by simpa only [mem_sphere,dist_zero_right] using hy)
  have hZB : ∀ᵐ y ∂sphereVolume n,‖Z y‖≤C := by
    rw [bessel_trace_sphere_volume_eq] at hYB ⊢
    filter_upwards [hYB,ae_restrict_mem isClosed_sphere.measurableSet] with y h₁ h₂
    rw [← hZNorm y (by simpa only [mem_sphere,dist_zero_right] using h₂),Real.norm_of_nonneg (norm_nonneg _)]
    exact h₁
  have hFGI : Integrable (fun y=>F y*⟪G y,Y y⟫_ℝ) (sphereVolume n) := by
    let μ := sideMeasure (unitSphere n)
    have hYB' := hYB.filter_mono (ae_mono (le_of_eq (sideMeasure_unitSphere n)))
    have hTop : MemLp Y ∞ μ := memLp_top_of_bound hY.continuous.aestronglyMeasurable C hYB'
    have hProd : MemLp (fun y=>F y • Y y) 2 μ := (Lp.memLp F).smul hTop
    have hInt : Integrable (fun y=>⟪G y,F y • Y y⟫_ℝ) μ :=
      ((Lp.memLp G).norm.integrable_mul hProd.norm).mono'
        ((Lp.memLp G).aestronglyMeasurable.inner hProd.aestronglyMeasurable)
        (ae_of_all _ fun y=>abs_real_inner_le_norm _ _)
    rw [← sideMeasure_unitSphere]
    exact hInt.congr (ae_of_all _ fun y=>by change ⟪G y,F y • Y y⟫_ℝ=_;rw [real_inner_smul_right])
  rw [heA,heB]
  have hLast : -(n:ℝ)*(∫ y,F y*⟪G y,Y y⟫_ℝ ∂sphereVolume n) ≤
      ∫ y,((n:ℝ)*|F y| *‖G y‖)*Z y ∂sphereVolume n := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hFGI.const_mul _) (hfI.mul_bdd hZ.aestronglyMeasurable hZB)
    rw [bessel_trace_sphere_volume_eq]
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with y hy
    change -(n:ℝ)*(F y*⟪G y,Y y⟫_ℝ)≤_
    have h : -(F y*⟪G y,Y y⟫_ℝ) ≤ |F y| * (‖G y‖*‖Y y‖) := by
      calc
        _ ≤ |F y*⟪G y,Y y⟫_ℝ| := neg_le_abs _
        _ ≤ _ := by rw [abs_mul];exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    rw [← hZNorm y (by simpa only [mem_sphere,dist_zero_right] using hy)]
    nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)]
  have hZmeas : Measurable (fun t:ℝ=>Real.sin t*normalChainRadialCutoff b t) := (Real.continuous_sin.mul hCut).measurable
  rw [normal_chain_sphere_radial_integral _ (normal_chain_limit_divergence_support F G) x _ hZmeas,
    normalChainLimitDivergence,normal_chain_density_integral _ _ _ hfI.aemeasurable (ae_of_all _ fun _=>by positivity)]
  change _ ≤ ∫ y,((n:ℝ)*|F y| *‖G y‖)*Z y ∂sphereVolume n
  have hLe' : (n:ℝ)*(∫ y,A y ∂η)-(∫ y,B₁ y ∂η)≤-(n:ℝ)*(∫ y,F y*⟪G y,Y y⟫_ℝ ∂sphereVolume n) := by
    linarith only [hLe]
  exact hLe'.trans hLast

end YauGap.Spectral
