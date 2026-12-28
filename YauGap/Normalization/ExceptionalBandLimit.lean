module

public import YauGap.Normalization.ExceptionalBandTest
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Intrinsic YauGap.Resolvent

namespace YauGap.Normalization

variable {n : ℕ}

/-- The high-band envelope divided by the physical truncation radius
vanishes, with the cutoff radius tending to infinity only after the
sequence limit. -/
theorem highBand_envelope_div_tendsto_zero (K B H D:ℝ) (n:ℕ) :
    Tendsto (fun R:ℝ=>K/R*((n:ℝ)*(R*B*((R/2)^(-1/2:ℝ)*H)+
        (R*B)^2*((R/2)^(-3/2:ℝ)*H)/2)+D)) atTop (𝓝 0) := by
  have hR : Tendsto (fun R:ℝ=>R/2) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨2*b,fun a ha=>?_⟩
    linarith
  have hp : Tendsto (fun R:ℝ=>(R/2)^(-1/2:ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div, neg_one_mul,Function.comp_def] using (tendsto_rpow_neg_atTop (show 0<(1/2:ℝ) by norm_num)).comp hR
  have hi : Tendsto (fun R:ℝ=>K*D/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h := (hp.const_mul (K*(n:ℝ)*(B*H+B^2*H))).add hi
  rw [mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have hh : R*(R/2)^(-3/2:ℝ)=2*(R/2)^(-1/2:ℝ) := by
    have he : (R/2)^(-3/2:ℝ)*(R/2)^(1:ℝ)=(R/2)^(-1/2:ℝ) := by
      rw [←Real.rpow_add (by positivity : 0<R/2),show (-3/2:ℝ)+1= -1/2 by norm_num]
    rw [Real.rpow_one] at he
    linarith only [he]
  change K*(n:ℝ)*(B*H+B^2*H)*(R/2)^(-1/2:ℝ)+K*D/R = _
  have he : (R/2)^(-3/2:ℝ)=2*(R/2)^(-1/2:ℝ)/R :=
    (eq_div_iff hR.ne').mpr (by rw [mul_comm];exact hh)
  rw [he]
  field_simp [hR.ne']


/-- Actual V5 (exception): the positive-band intrinsic energy on the
exceptional set tends to zero for each fixed positive difference threshold.
The only hypotheses are the filtered centered residual, H¹ difference,
and uniform truncated 3/2 tails. Uniform global L² of f is not assumed. -/
theorem exceptional_band_energy_tendsto (hn:0<n)
    (M:ℕ→Set (E (n+2))) (hM:∀i,Hypersurface (M i))
    (κ:ℕ→ℝ) (hκ:∀i,0<κ i)
    (f d:ℕ→E (n+2)→ℝ) (hf:∀i,ContDiff ℝ ∞ (f i)) (hd:∀i,ContDiff ℝ ∞ (d i))
    (hmean:∀i,(∫ x,f i x ∂areaProbability (M i))=0)
    (hDef:Tendsto (fun i=>centeredIntrinsicDefect (M i)
      (exceptionalArea (M i) (κ i)) ((n:ℝ)/2) (f i)) atTop (𝓝 0))
    (hU:Tendsto (fun i=>∫ x,(d i x)^2∂exceptionalArea (M i) (κ i)) atTop (𝓝 0))
    (hV:Tendsto (fun i=>∫ x,‖surfaceGradient (M i) (d i) x‖^2∂exceptionalArea (M i) (κ i)) atTop (𝓝 0))
    (hTail:∀c>0,∃ H:ℝ,0≤H ∧ ∀i,(∫ x in {x | c < |f i x|},|f i x|^(3/2:ℝ)
      ∂exceptionalArea (M i) (κ i))≤H)
    {ε:ℝ} (hε:0<ε) :
    Tendsto (fun i=>∫ x in {x | 1/4≤f i x ∧ f i x≤4 ∧ ε < |d i x|},
      ‖surfaceGradient (M i) (f i) x‖^2∂exceptionalArea (M i) (κ i)) atTop (𝓝 0) := by
  let μ i := exceptionalArea (M i) (κ i)
  let a i := Real.sqrt (κ i*area (M i))
  have ha (i:ℕ) : 0<a i := Real.sqrt_pos.mpr (mul_pos (hκ i) (area_pos (hM i)))
  have hμ (i:ℕ) : selectedMeasure (areaProbability (M i)) (a i) 1=μ i :=
    exceptional_area_eq_selected (hM i) (hκ i)
  let df i := centeredIntrinsicDefect (M i) (μ i) ((n:ℝ)/2) (f i)
  have hdf (i:ℕ) : 0≤df i := by
    dsimp [df];rw [←hμ i]
    exact centeredIntrinsicDefect_selectedMeasure_nonneg (hM i) hn (ha i) (by norm_num) (hf i)
  obtain ⟨D₀,hD₀⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hDef)
  let D₁:=max D₀ 0
  have hD₁:0≤D₁:=le_max_right _ _
  have hDb (i:ℕ) : df i≤D₁ := (le_abs_self _).trans ((hD₀ _ ⟨i,rfl⟩).trans (le_max_left _ _))
  obtain ⟨H,hH,hHb⟩ := hTail 1 (by norm_num)
  obtain ⟨B₁,hB₁,hHigh⟩ := exists_highBand_energy_envelope hn hD₁ hH
  obtain ⟨φ,B,hB,hφ,hφB,hzero,hder,hband⟩ :=
    exists_valueBand_primitive (c:=1/4) (C:=4) (by norm_num) (by norm_num)
  have hzero' (x:ℝ) (hx:|x|≤1/8) : φ x=0 := hzero x (by linarith)
  obtain ⟨D,hD,hbump⟩ := exists_amplitudeBump_deriv_bound
  let L:=D/(ε/2)
  have hL:0≤L:=by dsimp [L];positivity
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hEnv := highBand_envelope_div_tendsto_zero (B*D) B₁ H D₁ n
  obtain ⟨R,hR,hRenv⟩ := (show ∀ᶠ R:ℝ in atTop,4<R ∧
      (B*D)/R*((n:ℝ)*(R*B₁*((R/2)^(-1/2:ℝ)*H)+
        (R*B₁)^2*((R/2)^(-3/2:ℝ)*H)/2)+D₁)<δ/4 from
      (eventually_gt_atTop _).and (hEnv.eventually (gt_mem_nhds (by positivity)))).exists
  have hRp:0<R:=by linarith
  let J i := ∫ x in {x | R≤|f i x| ∧ |f i x|≤2*R},‖surfaceGradient (M i) (f i) x‖^2∂μ i
  let E i := ∫ x in {x | 1/8≤|f i x| ∧ |f i x|≤2*R},‖surfaceGradient (M i) (f i) x‖^2∂μ i
  have hJ (i:ℕ) : B*D/R*J i≤(B*D)/R*((n:ℝ)*(R*B₁*((R/2)^(-1/2:ℝ)*H)+
      (R*B₁)^2*((R/2)^(-3/2:ℝ)*H)/2)+D₁) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp [J];rw [←hμ i]
    apply hHigh R hRp (M i) (hM i) (f i) (hf i) (a i) 1 (ha i) (by norm_num)
      (by rw [hμ i];exact hDb i) (hmean i)
    rw [hμ i]
    apply le_trans _ (hHb i)
    apply setIntegral_mono_set
      (exceptional_integrable (hM i) ((hf i).continuous.abs.rpow_const (fun _=>Or.inr (by norm_num))).continuousOn (κ i)).integrableOn
      (ae_of_all _ fun x=>Real.rpow_nonneg (abs_nonneg _) _)
    exact ae_of_all _ fun x hx=>show 1 < |f i x| from by linarith [show R/2 < |f i x| from hx]
  obtain ⟨H₂,hH₂,hHb₂⟩ := hTail (1/16) (by norm_num)
  obtain ⟨C,hC,hBound⟩ := exists_actual_valueBand_bound hn (c:=1/8) (C:=2*R) (by norm_num) (by linarith)
    hD₁ (Q:=0) (by norm_num) hH₂
  have hE (i:ℕ) : E i≤C := by
    dsimp [E];rw [←hμ i]
    apply hBound (M i) (hM i) (f i) (hf i) (a i) 1 (ha i) (by norm_num)
      (by rw [hμ i];exact hDb i)
    · let : IsProbabilityMeasure (areaProbability (M i)) := YauGap.Normal.area_probability (hM i)
      rw [meanConstantMass_selectedMeasure (hM i) (ha i) (by norm_num),
        meanConstantMass_prob (areaProbability (M i)) (f i),hmean i]
      simp
    · rw [hμ i]
      simpa only [show (1/8:ℝ)/2=1/16 by norm_num] using hHb₂ i
  let A:=1+B*(D/R)
  let U i := ∫ x,(d i x)^2∂μ i
  let V i := ∫ x,‖surfaceGradient (M i) (d i) x‖^2∂μ i
  let η:=δ/(8*(1+B*L)*(1+C))
  have hη:0<η:=by dsimp [η];positivity
  have hηbd : (B*L)*(η*C)≤δ/8 := by
    dsimp [η]
    have hden : 0<8*(1+B*L)*(1+C) := by positivity
    field_simp [hden.ne']
    nlinarith only [mul_nonneg hB hL,hC]
  have hSmall : Tendsto (fun i=>Real.sqrt (df i*(2*A^2*C+2*(B*L)^2))+
      ((n:ℝ)/2)*(2*R*B*(4/ε^2)*U i)+(B*L)*(V i/η)) atTop (𝓝 0) := by
    have hS := Real.continuous_sqrt.continuousAt.tendsto.comp (hDef.mul_const (2*A^2*C+2*(B*L)^2))
    have hU' := (hU.const_mul (2*R*B*(4/ε^2))).const_mul ((n:ℝ)/2)
    have hV' := (hV.div_const η).const_mul (B*L)
    simpa only [zero_mul,Real.sqrt_zero,mul_zero,zero_div,zero_add,Function.comp_def] using (hS.add hU').add hV'
  filter_upwards [hSmall.eventually (gt_mem_nhds (show 0<δ/2 by positivity)),
    hV.eventually (gt_mem_nhds zero_lt_one)] with i hi hVi
  have h := exceptional_band_fixed_estimate hn (hM i) (hκ i) (hf i) (hd i) (hmean i)
    hε hR hη hB hD hbump hφ hφB hzero' hder hband
  have hsqrt : Real.sqrt (df i*(2*A^2*E i+2*(B*L)^2*V i))≤
      Real.sqrt (df i*(2*A^2*C+2*(B*L)^2)) := by
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (hdf i)
    have h1 := mul_le_mul_of_nonneg_left (hE i) (by positivity : 0≤2*A^2)
    have h2 := mul_le_mul_of_nonneg_left hVi.le (by positivity : 0≤2*(B*L)^2)
    linarith
  have hCross : (B*L)*(η*E i+V i/η)≤δ/8+(B*L)*(V i/η) := by
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hE i) hη.le) (mul_nonneg hB hL)
    linarith
  have hh := (hJ i).trans_lt hRenv
  let X i := ∫ x in {x | 1/4≤f i x ∧ f i x≤4 ∧ ε < |d i x|},
    ‖surfaceGradient (M i) (f i) x‖^2∂μ i
  change dist (X i) 0<δ
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _=>sq_nonneg _)]
  change X i≤Real.sqrt (df i*(2*A^2*E i+2*(B*L)^2*V i))+
      ((n:ℝ)/2)*(2*R*B*(4/ε^2)*U i)+(B*L)*(η*E i+V i/η)+(B*D/R)*J i at h
  change X i<δ
  have he1 := add_le_add (add_le_add hsqrt (le_refl ((n:ℝ)/2*(2*R*B*(4/ε^2)*U i)))) hCross
  have he2 := add_le_add he1 (le_refl (B*D/R*J i))
  apply lt_of_le_of_lt (h.trans he2)
  calc
    _= (Real.sqrt (df i*(2*A^2*C+2*(B*L)^2))+
        ((n:ℝ)/2)*(2*R*B*(4/ε^2)*U i)+(B*L)*(V i/η))+δ/8+(B*D/R)*J i := by ring
    _<δ/2+δ/8+δ/4 := add_lt_add (add_lt_add_of_lt_of_le hi (le_refl (δ/8))) hh
    _<δ := by linarith

end YauGap.Normalization
