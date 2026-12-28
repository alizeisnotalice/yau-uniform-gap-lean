module

public import YauGap.Limit.LowRegionIntegral

@[expose] public noncomputable section

open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace Classical
open Filter MeasureTheory Metric Set Function
namespace YauGap.Limit
open YauGap.Normal Resolvent Harmonic

variable {n:ℕ}{M:Set (E (n+2))}

/-- Positive low-value mixing mass (4.9), with the literal low set and
actual high-parameter normal Markov operator. The constants are chosen
uniformly before the configuration; no total mass bound is required. -/
theorem uniform_fullP_low_mixing {q W:ℝ}(hq:0<q)(hW:0≤W):
    ∃c₀:ℝ,0<c₀∧∀ {n:ℕ}{M:Set (E (n+2))}(hM:Hypersurface M)
      {s κ α:ℝ},0<s→0≤κ→1024≤α→
      ∀{f:E (n+2)→ℝ}(hf:ContDiff ℝ ∞ f){C:Set (E (n+2))}(hC:MeasurableSet C),
      let μ:=ENNReal.ofReal κ • surfaceMeasure M
      let L:={x:E (n+2)|f x<1/32}
      q≤μ.real C→(∀x∈C,f x≤9/4)→
      κ*‖reflection hM s (surfaceL2 hM f hf.continuous)‖^2≤q/16384→
      (∫ x in {x|1/4≤|f x|},|f x|^(3/2:ℝ)∂μ)≤W→
      c₀≤∫ x in C,fullP hM (α*s) (surfaceIndicator hM L (measurableSet_lt hf.continuous.measurable measurable_const)) x∂μ:=by
  let a:=128*(W+1)/q+1
  let J:=a^2
  have ha:0<a:=by dsimp[a];positivity
  have hJ:0<J:=sq_pos_of_pos ha
  have hA:1≤a:=by
    dsimp[a]
    have H:0≤128*(W+1)/q:=by positivity
    linarith
  have hJ1:1≤J:=by dsimp[J];nlinarith
  refine ⟨q/(128*(J+1/32)),div_pos hq (by positivity),?_⟩
  intro n M hM s κ α hs hκ hα f hf C hC μ L hMass hBand hE hTail
  have hT:0<α*s:=mul_pos (by linarith) hs
  let v:=fullP hM (α*s) (surfaceIndicator hM C hC)
  let b:=∫ x in L,v x∂μ
  have hL:MeasurableSet L:=measurableSet_lt hf.continuous.measurable measurable_const
  have hTailJ:(∫ x in {x:E (n+2)|J < |f x|},|f x|^(3/2:ℝ)∂μ)≤W:=by
    have hI:Integrable (fun x=>|f x|^(3/2:ℝ)) μ:=
      (surface_integrable_of_continuousOn hM (hf.continuous.abs.rpow_const
        (fun _=>Or.inr (by norm_num))).continuousOn).smul_measure ENNReal.ofReal_ne_top
    refine (setIntegral_mono_set hI.integrableOn (Eventually.of_forall fun x=>
      Real.rpow_nonneg (abs_nonneg _) _) (Eventually.of_forall fun x hx=>?_)).trans hTail
    exact (show (1/4:ℝ)≤J by linarith).trans (show J < |f x| from hx).le
  have hK:(1/Real.sqrt J)*(∫ x in {x:E (n+2)|J < |f x|},|f x|^(3/2:ℝ)∂μ)≤q/128:=by
    refine (mul_le_mul_of_nonneg_left hTailJ (by positivity)).trans ?_
    rw[show Real.sqrt J=a by dsimp[J];exact Real.sqrt_sq ha.le]
    rw[one_div,mul_comm,←div_eq_mul_inv,div_le_iff₀ ha]
    dsimp[a]
    field_simp[hq.ne']
    nlinarith
  have hUp:=fullP_high_centerIntegral_le hM hs hκ hα hq hf hC hMass hBand hE
  have hLo:=fullP_lowIntegral_lower hM hT hκ hJ hf hC
  change μ.real C/32-(J+1/32)*b-(1/Real.sqrt J)*
      (∫ x in {x:E (n+2)|J < |f x|},|f x|^(3/2:ℝ)∂μ)≤_ at hLo
  have hPos:0<128*(J+1/32):=by positivity
  have hB:q/(128*(J+1/32))≤b:=(div_le_iff₀ hPos).2 (by
    rw[mul_comm b]
    change _≤μ.real C/64 at hUp
    nlinarith only[hMass,hUp,hLo,hK])
  rw[actual_fullP_indicator_cross hM hT hκ hC hL]
  exact hB

/-- Fixed positive mixing along the normalized physical sequence, with
α fixed before all late indices. -/
theorem physical_low_mixing_sequence (P:PhysicalNormalSequence n)
    {q W:ℝ}(hq:0<q)(hW:0≤W)
    (s:ℕ→ℝ)(hs:∀i,0<s i)
    (C:ℕ→Set (E (n+2)))(hC:∀i,MeasurableSet (C i))
    (hMass:∀ᶠ i in atTop,q≤(P.area i).real (C i))
    (hBand:∀i x,x∈C i→P.f i x≤9/4)
    (hReflect:Tendsto (fun i=>P.κ i*‖reflection (P.hM i) (s i)
      (surfaceL2 (P.hM i) (P.f i) (P.hf i).continuous)‖^2) atTop (𝓝 0))
    (hTail:∀ᶠ i in atTop,(∫ x in {x|1/4≤|P.f i x|},|P.f i x|^(3/2:ℝ)∂P.area i)≤W):
    ∃c₀:ℝ,0<c₀∧∀ᶠ i in atTop,c₀≤
      ∫ x in C i,fullP (P.hM i) (1024*s i)
        (surfaceIndicator (P.hM i) {x|P.f i x<1/32}
          (measurableSet_lt (P.hf i).continuous.measurable measurable_const)) x∂P.area i:=by
  obtain ⟨c₀,hc₀,H⟩:=uniform_fullP_low_mixing hq hW
  refine ⟨c₀,hc₀,?_⟩
  filter_upwards[hMass,hTail,(hReflect.eventually_lt_const (by positivity:0<q/16384))] with i hm ht he
  exact H (P.hM i) (hs i) (P.hκ i) le_rfl (P.hf i) (hC i) hm (hBand i) he.le ht

end YauGap.Limit
