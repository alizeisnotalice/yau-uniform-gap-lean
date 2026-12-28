module

public import YauGap.Normalization.PhysicalSelectionAssembly

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Geometry YauGap.Limit YauGap.Separation YauGap.Harmonic YauGap.Resolvent
open YauGap.Normal YauGap.Intrinsic YauGap.Frequency YauGap.Spectral YauGap.Hodge

namespace YauGap.Normalization

variable {n : ℕ}

theorem masked_amplitude_bound {L : ℕ} (hL : 0<L) (j : ℤ) (x : ℝ) :
    |x/amplitude j*logarithmicMask L j x|≤(2:ℝ)^(2*(L:ℝ)) := by
  have ha := amplitude_pos j
  have hR := logarithmicMask_range L j x
  by_cases hz : logarithmicMask L j x=0
  · rw [hz,mul_zero,abs_zero]; positivity
  have hx : x≠0 := by intro h; subst x; simp [logarithmicMask] at hz
  have hp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log x/Real.log 2-(j:ℝ)<2*(L:ℝ) := by
    by_contra! h
    have he := logProfile_zero_of_le hL (h.trans (le_abs_self _))
    exact hz (by simpa [logarithmicMask,hx] using he)
  have hlt : |x|<amplitude j*(2:ℝ)^(2*(L:ℝ)) := by
    apply lt_of_not_ge
    intro hbad
    have h := Real.log_le_log (show 0<amplitude j*(2:ℝ)^(2*(L:ℝ)) by positivity) hbad
    rw [Real.log_mul ha.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
      show Real.log (amplitude j)= (j:ℝ)*Real.log 2 by unfold amplitude; rw [Real.log_zpow],
      Real.log_rpow (by norm_num),Real.log_abs] at h
    have h' := (div_lt_iff₀ hp).mp (show Real.log x/Real.log 2<(j:ℝ)+2*(L:ℝ) by linarith)
    nlinarith only [h,h']
  rw [abs_mul,abs_div,abs_of_pos ha,abs_of_nonneg hR.1]
  calc
    _≤ |x|/amplitude j*1 := mul_le_mul_of_nonneg_left hR.2 (by positivity)
    _≤_ := by rw [mul_one];exact (div_le_iff₀ ha).mpr (by rw [mul_comm];exact hlt.le)

/-- The low-mean case constructs the actual selected smooth positive
majorant from the same absolute mask, and the masked bulk decay. -/
theorem physical_selected_masked (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀i,Hypersurface (M i))
    (u : ℕ→SmoothPhysicalTrace n) (r:ℕ→E (n+2)→ℝ) (hr:∀i,Continuous (r i))
    (s:ℕ→ℝ) (hs:∀i,0<s i)
    (hMass:∀i,(∫ x,(u i).value x^2∂areaProbability (M i))=1)
    (hLap:∀i,Green.IsLaplacian (M i) (u i).value
      (fun x=>-(r i x+(n:ℝ)/2*(u i).value x)))
    {E₀:ℝ} (hE:0≤E₀) (hEbd:∀i,dirichletEnergy (M i) (u i).value/area (M i)≤E₀)
    (hRes:Tendsto (fun i=>Real.sqrt (surfaceMass (M i) (r i)/area (M i))) atTop (𝓝 0))
    (hMean:Tendsto (fun i=>∫ x,|(u i).value x|∂areaProbability (M i)) atTop (𝓝 0))
    (hRef:Tendsto (fun i=>reflectionMass (hM i) (s i*area (M i))
      (u i).value (u i).smooth.continuous) atTop (𝓝 0))
    (hTail:∀δ>0,Tendsto (fun i=>scaledSquaredTail (areaProbability (M i)) (u i).value (s i) δ)
      atTop (𝓝 0)) : Nonempty (SelectedPhysicalData M hM) := by
  let t i := s i*area (M i)
  have ht (i:ℕ) : 0<t i := mul_pos (hs i) (area_pos (hM i))
  have hRN : Tendsto (fun i=>Real.sqrt (reflectionMass (hM i) (t i)
      (u i).value (u i).smooth.continuous)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hRef
  obtain ⟨k,L,j,ε,hL,hk,hLm,hsel,hAbs,hScale,hσ,hCost,hT⟩ :=
    exists_selected_surface_lowMean_graphParameter hn M hM s hs t ht
      (fun i=>(u i).value) r (fun i=>(u i).smooth) hr hLap hMass hE hEbd hRes hMean hRN hTail
  let a i := amplitude (j i)
  let q i := amplitudeWeight (areaProbability (M (k i))) (u (k i)).value (j i)
  let κ i := selectedAreaFactor (M (k i)) (a i) (q i)
  let σ i := selectedScale (s (k i)) (a i) (q i)
  let U i : SmoothPhysicalTrace n := ⟨fun x=>(ε i/a i)*signedMaskTrace (u (k i)).value (L i) (j i) x,
    contDiff_const.mul (signedMaskTrace_smooth (u (k i)).smooth (hL i) (j i))⟩
  let H i : SmoothPhysicalTrace n := ⟨fun x=>((1:ℝ)/a i)*absMaskTrace (u (k i)).value (L i) (j i) x,
    contDiff_const.mul (absMaskTrace_smooth (u (k i)).smooth (hL i) (j i))⟩
  have ha (i:ℕ) : 0<a i := amplitude_pos (j i)
  have hq (i:ℕ) : 0<q i := (hsel i).1
  have hκ (i:ℕ) : 0<κ i := selectedAreaFactor_pos (hM (k i)) (ha i) (hq i)
  have hσp (i:ℕ) : 0<σ i := (hsel i).2.2.1
  have hμ (i:ℕ) : selectedMeasure (areaProbability (M (k i))) (a i) (q i)=
      ENNReal.ofReal (κ i)•surfaceMeasure (M (k i)) := selectedMeasure_eq_scaled_area (hM (k i)) (hq i)
  have hTparam (i:ℕ) : σ i/κ i=t (k i) :=
    selectedScale_div_areaFactor (hM (k i)) (ha i) (hq i)
  have hD := normalizedSurfaceCost_tendsto_components hn (fun i=>M (k i)) (fun i=>hM (k i))
    a q (fun i=>t (k i)) ha hq (fun i=>(U i).value) (fun i=>(H i).value)
    (fun i=>(U i).smooth) (fun i=>(H i).smooth) hCost
  dsimp only at hD
  have h₁ := hD.1.congr (fun i=>by rw [hμ i])
  have h₂ := hD.2.1.congr (fun i=>by rw [hμ i])
  have h₃ := hD.2.2.1.congr (fun i=>by rw [hμ i])
  have h₄ := hD.2.2.2.1.congr (fun i=>by rw [hμ i])
  have h₅ : Tendsto (fun i=>(ENNReal.ofReal (κ i)•surfaceMeasure (M (k i))).real univ*
      reflectionMass (hM (k i)) (σ i/κ i) (U i).value (U i).smooth.continuous) atTop (𝓝 0) :=
    hD.2.2.2.2.congr (fun i=>by rw [hμ i,hTparam i])
  obtain ⟨C₁,hC₁⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hD.2.1)
  obtain ⟨C₂,hC₂⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hD.2.2.2.1)
  refine ⟨⟨k,hk,κ,σ,hκ,hσp,U,H,hσ,?_,h₁,h₃,h₅,?_,?_,?_,?_,?_⟩⟩
  · intro i
    rw [←hμ i]; exact (hsel i).2.2.2
  · intro i x
    exact (hAbs i x).ge
  · refine ⟨max (max C₁ C₂) 0+1,by positivity,fun i=>?_⟩
    rw [←hμ i]
    constructor
    · exact (le_abs_self _).trans ((hC₁ _ ⟨i,rfl⟩).trans (by linarith [le_max_left C₁ C₂,le_max_left (max C₁ C₂) 0]))
    · exact (le_abs_self _).trans ((hC₂ _ ⟨i,rfl⟩).trans (by linarith [le_max_right C₁ C₂,le_max_left (max C₁ C₂) 0]))
  · intro c hc
    obtain ⟨D,hD,hB⟩ := hT c hc
    exact ⟨D,hD,fun i=>by rw [←hμ i]; exact hB i⟩
  · intro c hc
    obtain ⟨D,hD,hB⟩ := hT c hc
    refine ⟨D,hD,fun i=>?_⟩
    rw [←hμ i,show (H i).value=fun x=>|(U i).value x| from funext (hAbs i)]
    exact hB i
  · right
    let B i := (2:ℝ)^(2*(L i:ℝ))
    refine ⟨B,fun i=>by dsimp [B];positivity,fun i x _=>?_,?_⟩
    · have hε : |ε i|=1 := by rcases (hsel i).2.1 with he|he <;> rw [he] <;> norm_num
      change |(ε i/a i)*signedMaskTrace (u (k i)).value (L i) (j i) x|≤B i
      rw [show (ε i/a i)*signedMaskTrace (u (k i)).value (L i) (j i) x =
          ε i*((u (k i)).value x/a i*logarithmicMask (L i) (j i) ((u (k i)).value x)) by unfold signedMaskTrace; ring,
        abs_mul,hε,one_mul]
      exact masked_amplitude_bound (hL i) (j i) ((u (k i)).value x)
    · apply masked_sigma_bound_decay σ (fun i=>(L i:ℝ)) (fun i=>(hσp i).le) (fun i=>by positivity)
      apply hScale.congr
      intro i
      rw [←Real.rpow_natCast, Nat.cast_mul,Nat.cast_ofNat]

end YauGap.Normalization
