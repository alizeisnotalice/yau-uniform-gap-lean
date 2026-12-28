module

public import YauGap.Frequency.PhysicalPrebulkChain
public import YauGap.Spectral.BesselTraceAreaJet

/-! # Trace interpolation against arbitrary uniformly growing actual measures -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace MeasureTheory

namespace YauGap.Frequency

open YauGap.Geometry Harmonic Limit Spectral

variable {n : ℕ}


theorem bessel_trace_growth_jet (n : ℕ) (hn : 0<n) {β : ℝ}
    (hβ₀ : 1/2<β) (hβ₁ : β<1) :
    ∃ C D : ℝ≥0∞,C≠⊤ ∧ D≠⊤ ∧
      ∀ (η : Measure (BesselTraceSphere (E (n+2)))) (K : ℝ),0≤K→
      (∀ (x:(BesselTraceSphere (E (n+2)))) (r:ℝ), 0 < r → r ≤ 1 → η (ball x r) ≤ ENNReal.ofReal (K*r^n))→
      ∀ (p : sphereMeanZeroSpace n) (g : E (n+2)→ℝ),Continuous g→
      (sphereValueL2 n p.val : E (n+2)→ℝ)=ᵐ[sphereVolume n] g→
      (∫⁻ x:(BesselTraceSphere (E (n+2))),ENNReal.ofReal (‖g x.val‖^2)∂η)≤
        C*ENNReal.ofReal K*(ENNReal.ofReal (‖sphereValueL2 n p.val‖^2))^(1-β)*
          (ENNReal.ofReal (‖sphereValueL2 n p.val‖^2)+
            D*ENNReal.ofReal ((‖p‖+1)^2))^β := by
  have hDim : Module.finrank ℝ (E (n+2))=(n+1)+1:=by simp [E,Nat.add_assoc]
  obtain ⟨C,D,hC,hD,hT⟩:=bessel_trace_continuous_atlas n hn hDim hβ₀ hβ₁
  refine ⟨C,D,hC,hD,?_⟩
  intro η K hK hGrowth p g hg hRep
  obtain ⟨f,hf,hLim,hB⟩:=bessel_trace_actual_sphere_jet_approx p g hg hRep
  have hBound := hT η K hK hGrowth g hg f hf hLim _ hB
  have hEq : (∫⁻ x in sphere (0:E (n+2)) 1,ENNReal.ofReal (‖g x‖^2)
      ∂(μHE[n+1]:Measure (E (n+2))))=ENNReal.ofReal (‖sphereValueL2 n p.val‖^2) := by
    rw [←bessel_trace_sphere_volume_eq,←sideMeasure_unitSphere,←bessel_trace_lp_energy]
    exact lintegral_congr_ae ((hRep.filter_mono (ae_mono (le_of_eq (sideMeasure_unitSphere n)))).mono
      fun x hx=>congrArg (fun z:ℝ=>ENNReal.ofReal (‖z‖^2)) hx.symm)
  rw [hEq] at hBound
  exact hBound

theorem bessel_trace_growth_jet_tendsto_zero (hn : 0<n)
    (η : ℕ→Measure (BesselTraceSphere (E (n+2)))) (K : ℝ) (hK : 0≤K)
    (hGrowth : ∀ (i:ℕ) (x:(BesselTraceSphere (E (n+2)))) (r:ℝ), 0 < r → r ≤ 1 → η i (ball x r) ≤ ENNReal.ofReal (K*r^n))
    (p : ℕ→sphereMeanZeroSpace n) (w : ℕ→E (n+2)→ℝ)
    (hw : ∀ i,Continuous (w i))
    (hRep : ∀i,(sphereValueL2 n (p i).val : E (n+2)→ℝ)=ᵐ[sphereVolume n] w i)
    (N : ℝ) (hN : 0≤N) (hp : ∀i,‖p i‖≤N)
    (hSmall : Tendsto (fun i=>sphereValueL2 n (p i).val) atTop (𝓝 0)) :
    Tendsto (fun i=>∫⁻ x:(BesselTraceSphere (E (n+2))),ENNReal.ofReal ((w i x.val)^2)∂η i) atTop (𝓝 0) := by
  obtain ⟨C,D,hC,hD,H⟩:=bessel_trace_growth_jet n hn (β:=3/4) (by norm_num) (by norm_num)
  let C':=C*ENNReal.ofReal K
  have hC' : C'≠⊤:=ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  let B:=ENNReal.ofReal ((N+1)^2)
  let s (i:ℕ):=ENNReal.ofReal (‖sphereValueL2 n (p i).val‖^2)
  let e (i:ℕ):=C'*(s i)^(1-(3/4:ℝ))*(s i+D*B)^(3/4:ℝ)
  have hS : Tendsto s atTop (𝓝 0) := by
    simpa only [norm_zero,zero_pow (by norm_num : 2≠0),ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hSmall.norm.pow 2)
  have hs₀ : Tendsto (fun i=>(s i)^(1-(3/4:ℝ))) atTop (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : 0<1-(3/4:ℝ))] using hS.ennrpow_const (1-(3/4:ℝ))
  have hs₁ : Tendsto (fun i=>(s i+D*B)^(3/4:ℝ)) atTop (𝓝 ((D*B)^(3/4:ℝ))) := by
    simpa only [zero_add] using (hS.add (tendsto_const_nhds (x:=D*B))).ennrpow_const (3/4:ℝ)
  have hDB : (D*B)^(3/4:ℝ)≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top)
  have hs₂ : Tendsto (fun i=>C'*(s i)^(1-(3/4:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top) hs₀ (Or.inr hC')
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e,zero_mul] using ENNReal.Tendsto.mul hs₂ (Or.inr hDB) hs₁ (Or.inr ENNReal.zero_ne_top)
  have hb (i:ℕ) : (∫⁻ x:(BesselTraceSphere (E (n+2))),ENNReal.ofReal ((w i x.val)^2)∂η i)≤e i := by
    have h := H (η i) K hK (hGrowth i) (p i) (w i) (hw i) (hRep i)
    simp only [Real.norm_eq_abs,sq_abs] at h
    refine h.trans ?_
    have hB : ENNReal.ofReal ((‖p i‖+1)^2)≤B :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by linarith [hp i]) 2)
    change C'*(s i)^(1-(3/4:ℝ))*(s i+D*ENNReal.ofReal ((‖p i‖+1)^2))^(3/4:ℝ)≤e i
    exact mul_le_mul_right (ENNReal.rpow_le_rpow (add_le_add_right (mul_le_mul_right hB D) (s i))
      (by norm_num : 0≤(3/4:ℝ))) _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he (.of_forall fun _=>zero_le) (.of_forall hb)

end YauGap.Frequency
