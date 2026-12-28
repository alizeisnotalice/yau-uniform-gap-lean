module

public import YauGap.Normalization.PhysicalSelectionAssembly

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Geometry YauGap.Limit YauGap.Separation YauGap.Harmonic YauGap.Resolvent
open YauGap.Normal YauGap.Intrinsic YauGap.Frequency YauGap.Spectral YauGap.Hodge

namespace YauGap.Normalization

variable {n : ℕ}

theorem physical_selected_unmasked (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀i,Hypersurface (M i))
    (u : ℕ→SmoothPhysicalTrace n) (s:ℕ→ℝ) (hs:∀i,0<s i)
    (hs₀:Tendsto s atTop (𝓝 0))
    (hMass:∀i,(∫ x,(u i).value x^2∂areaProbability (M i))=1)
    (hMean:∀i,(∫ x,(u i).value x∂areaProbability (M i))=0)
    (hDef:Tendsto (fun i=>centeredIntrinsicDefect (M i) (areaProbability (M i))
      ((n:ℝ)/2) (u i).value) atTop (𝓝 0))
    (hRef:Tendsto (fun i=>reflectionMass (hM i) (s i*area (M i))
      (u i).value (u i).smooth.continuous) atTop (𝓝 0))
    {d:ℝ} (hd:0<d) (hFreq:∃ᶠ i in atTop,d≤∫ x,|(u i).value x|∂areaProbability (M i)) :
    Nonempty (SelectedPhysicalData M hM) := by
  let t i := s i*area (M i)
  have ht (i:ℕ) : 0<t i := mul_pos (hs i) (area_pos (hM i))
  obtain ⟨k,j,q₀,ε,hk,hq₀,hsel,hσ,hM₂,hD,hR,hT⟩ :=
    exists_selected_surface_unmasked_graphParameter hn M hM s hs hs₀ t ht
      (fun i=>(u i).value) (fun i=>(u i).smooth) hMass hMean hDef hRef hd hFreq
  let a := amplitude j
  let q i := amplitudeWeight (areaProbability (M (k i))) (u (k i)).value j
  let κ i := selectedAreaFactor (M (k i)) a (q i)
  let σ i := selectedScale (s (k i)) a (q i)
  let U i : SmoothPhysicalTrace n := ⟨fun x=>(ε i/a)*(u (k i)).value x,
    contDiff_const.mul (u (k i)).smooth⟩
  have ha : 0<a := amplitude_pos j
  have hq (i:ℕ) : 0<q i := hq₀.trans_le (hsel i).1
  have hκ (i:ℕ) : 0<κ i := selectedAreaFactor_pos (hM (k i)) ha (hq i)
  have hσp (i:ℕ) : 0<σ i := (hsel i).2.2.1
  have hμ (i:ℕ) : selectedMeasure (areaProbability (M (k i))) a (q i)=
      ENNReal.ofReal (κ i)•surfaceMeasure (M (k i)) := selectedMeasure_eq_scaled_area (hM (k i)) (hq i)
  have hTparam (i:ℕ) : σ i/κ i=t (k i) :=
    selectedScale_div_areaFactor (hM (k i)) ha (hq i)
  obtain ⟨hSmooth,hMajor,hGrad,hErr,C,hC,hB⟩ :=
    unmasked_positive_majorant hn (fun i=>M (k i)) (fun i=>hM (k i)) a q₀ ha hq₀ q
      (fun i=>(hsel i).1) (fun i=>(U i).value) (fun i=>(U i).smooth)
      (fun i=>(hM₂ i).1) (fun i=>(hM₂ i).2) hD
  let H (i:ℕ) : SmoothPhysicalTrace n := ⟨unmaskedPositiveScalar (1/((i:ℝ)+1)) ∘ (U i).value,hSmooth i⟩
  dsimp only at hD hR hM₂ hT hB
  have h₁ : Tendsto (fun i=>centeredIntrinsicDefect (M (k i))
      (ENNReal.ofReal (κ i)•surfaceMeasure (M (k i))) ((n:ℝ)/2) (U i).value) atTop (𝓝 0) :=
    hD.congr (fun i=>by rw [hμ i])
  have h₅ : Tendsto (fun i=>(ENNReal.ofReal (κ i)•surfaceMeasure (M (k i))).real univ*
      reflectionMass (hM (k i)) (σ i/κ i) (U i).value (U i).smooth.continuous) atTop (𝓝 0) :=
    hR.congr (fun i=>by rw [hμ i,hTparam i])
  refine ⟨⟨k,hk,κ,σ,hκ,hσp,U,H,hσ,?_,h₁,?_,h₅,?_,?_,?_,?_,?_⟩⟩
  · intro i
    rw [←hμ i]; exact (hsel i).2.2.2
  · refine tendsto_const_nhds.congr (fun i=>?_ )
    rw [←hμ i,meanConstantMass,show (∫ x,(U i).value x ∂selectedMeasure
      (areaProbability (M (k i))) a (q i))=0 from (hM₂ i).1]
    simp
  · intro i x
    exact (hMajor i x).2.1
  · exact ⟨C,hC,fun i=>by rw [←hμ i];exact ⟨(hB i).2.2.2.1,(hB i).2.2.2.2.1⟩⟩
  · intro c hc
    exact ⟨c^(-1/2:ℝ)/q₀,by positivity,fun i=>by rw [←hμ i];exact hT c hc i⟩
  · intro c hc
    exact ⟨c^(-1/2:ℝ)*C,by positivity,fun i=>by rw [←hμ i];exact (hB i).2.2.2.2.2 c hc⟩
  · left
    refine ⟨Real.sqrt (1/q₀),Real.sqrt_nonneg _,fun i=>?_⟩
    have h := (hM₂ i).2
    rw [hμ i,integral_smul_measure,ENNReal.toReal_ofReal (hκ i).le,smul_eq_mul] at h
    change κ i*surfaceMass (M (k i)) (U i).value=1/q i at h
    rw [←surfaceL2_norm_sq (hM (k i)) (U i).smooth.continuous] at h
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt (hκ i).le,Real.sq_sqrt (by positivity)]
    change κ i*‖surfaceL2 (hM (k i)) (U i).value (U i).smooth.continuous‖^2≤_
    rw [h]
    exact one_div_le_one_div_of_le hq₀ (hsel i).1

end YauGap.Normalization
