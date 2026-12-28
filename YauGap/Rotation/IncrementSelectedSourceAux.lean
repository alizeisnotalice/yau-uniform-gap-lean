module
public import YauGap.Rotation.IncrementSelectedPhysicalBridge
public import YauGap.Rotation.IncrementGroupedPhysicalMass
public import YauGap.Rotation.IncrementLowerOrderH1Scale

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling YauGap.Normalization YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
set_option maxHeartbeats 1800000

/-- Normalized gradient and literal compensation of an arbitrary actual
closed graph source supported in the physical patch, both at the
correct square-root source scale. -/
theorem increment_source_p_comp_budget (n:ℕ)(hn:0<n):
    ∃ C:ℝ,0<C∧∀ {M:Set (LocalAmbient n)}(hM:Hypersurface M)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    (A:graphClosure hM){P:Set (LocalAmbient n)}(hP:MeasurableSet P)(hPM:P⊆M)
    (hSupp:∀ᵐ q∂surfaceMeasure M,q∉P→A.val.fst q=0)
    {r κ:ℝ}, 0 < r → r ≤ 1/8 → 0 ≤ κ →
    (∀q∈P,∀s,0<s→s≤6*r→surfaceMeasure M (ball q s)≤ENNReal.ofReal (κ*s^n))→
    ‖actualPoissonH1PN hM A‖≤C*Real.sqrt (κ/r)*‖A.val.fst‖ ∧
    |spherePoissonCompensation A.val.fst|≤C*Real.sqrt (κ/r)*‖A.val.fst‖:=by
  obtain ⟨C₀,hC₀,hPnorm⟩:=increment_poisson_H1_tensor_scale n hn
  obtain ⟨C₁,hC₁,hComp⟩:=increment_physical_compensation n
  let W:ℝ:=(roundVolume n).real univ
  let C:=Real.sqrt W⁻¹*C₀+W⁻¹*Real.sqrt C₁+1
  have hW:0<W:=roundVolume_mass_pos n
  have hC:0<C:=by dsimp[C];positivity
  refine ⟨C,hC,?_⟩
  intro M hM c hc A P hP hPM hSupp r κ hr hrs hκ hGrow
  have h₀:0≤Real.sqrt W⁻¹*C₀:=by positivity
  have h₁:0≤W⁻¹*Real.sqrt C₁:=by positivity
  have hp:‖actualPoissonH1PN hM A‖≤C*Real.sqrt (κ/r)*‖A.val.fst‖:=by
    have h:= (hPnorm M hM c hc A P hP hPM hSupp r κ hr hrs hκ hGrow).1
    have he:‖actualPoissonH1PN hM A‖=Real.sqrt W⁻¹*‖sphereGradientVolume n (spherePoissonJet hM A.val.fst)‖:=by
      apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
      unfold actualPoissonH1PN normalizedVolumeL2
      rw [normalizedPullback_norm_sq,ENNReal.toReal_inv,mul_pow,Real.sq_sqrt (inv_nonneg.mpr hW.le)];rfl
    rw [he]
    refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans ?_
    have hDC:Real.sqrt W⁻¹*C₀≤C:=by dsimp[C];linarith only [h₁]
    calc
      _=(Real.sqrt W⁻¹*C₀)*Real.sqrt (κ/r)*‖A.val.fst‖:=by ring
      _≤_:=by gcongr
  let μ:=surfaceMeasure M
  letI:IsFiniteMeasure μ:=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let g:LocalAmbient n→ℝ:=P.indicator (A.val.fst)
  have hg:MemLp g 2 μ:=(Lp.memLp A.val.fst).indicator hP.nullMeasurableSet
  have hgAE:g=ᵐ[μ](A.val.fst:LocalAmbient n→ℝ):=hSupp.mono fun q hq=>by
    by_cases h:q∈P
    · exact indicator_of_mem h _
    · change P.indicator (A.val.fst:LocalAmbient n→ℝ) q=A.val.fst q;rw [indicator_of_notMem h,hq h]
  have hPS:P⊆unitSphere n:=fun q hq=>hM.2.2.1 q (hPM hq)
  have hGoff:∀q∉P,g q=0:=fun q hq=>indicator_of_notMem hq _
  have H:=hComp μ P hP hPS r κ hr hrs hκ hGrow g hg hGoff
  have hInt:(∫q,g q∂μ)=∫q,A.val.fst q∂μ:=integral_congr_ae hgAE
  have hInt2:(∫q,g q^2∂μ)=‖A.val.fst‖^2:=by
    refine (integral_congr_ae (hgAE.mono fun q hq=>by rw [hq])).trans ?_
    refine (integral_congr_ae (ae_of_all _ fun q=>?_)).trans (incrementVolume_Lp_norm_sq A.val.fst)
    change (A.val.fst q)^2=‖A.val.fst q‖^2
    rw [Real.norm_eq_abs,sq_abs]
  rw [hInt,hInt2] at H
  have hMean:|∫q,A.val.fst q∂μ|≤Real.sqrt C₁*Real.sqrt (κ/r)*‖A.val.fst‖:=by
    have h:=Real.sqrt_le_sqrt H
    rw [Real.sqrt_sq_eq_abs] at h
    refine h.trans_eq ?_
    rw [show C₁*κ/r*‖A.val.fst‖^2=(C₁*(κ/r))*‖A.val.fst‖^2 by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_mul hC₁.le,Real.sqrt_sq (norm_nonneg _)]
  have hCompEq:|spherePoissonCompensation A.val.fst|=W⁻¹*|∫q,A.val.fst q∂μ|:=by
    unfold spherePoissonCompensation
    rw [abs_div,abs_of_nonneg (sphereVolume_mass_pos n).le]
    have hW':(sphereVolume n).real univ=W:=by change ((sphereVolume n) univ).toReal=((roundVolume n) univ).toReal;rw [roundVolume_univ]
    rw [hW',div_eq_mul_inv,mul_comm]
  refine ⟨hp,?_⟩
  rw [hCompEq]
  refine (mul_le_mul_of_nonneg_left hMean (inv_nonneg.mpr hW.le)).trans ?_
  have hDC:W⁻¹*Real.sqrt C₁≤C:=by dsimp[C];linarith only [h₀]
  calc
    _=(W⁻¹*Real.sqrt C₁)*Real.sqrt (κ/r)*‖A.val.fst‖:=by ring
    _≤_:=by gcongr

end YauGap.Rotation
