module

public import YauGap.Normalization.ScaleExclusion

/-! # Elementary transfer from the actual filtered positive traces -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace YauGap.Frequency

open YauGap.Normalization

theorem high_tail_scalar {s δ u v : ℝ} (hs : 0≤s) (hδ : 0<δ)
    (h : δ<Real.sqrt s*|u|) :
    u^2≤4*(v-u)^2+(4/δ^2)*(s*v^2*u^2) := by
  have hδ2 : 0<δ^2:=sq_pos_of_pos hδ
  by_cases hbad : |u|/2< |v-u|
  · have hh := (sq_le_sq₀ (by positivity : 0≤|u|/2) (abs_nonneg _)).mpr hbad.le
    rw [div_pow,sq_abs,sq_abs] at hh
    have hPos : 0≤(4/δ^2)*(s*v^2*u^2):=by positivity
    linarith
  · have hn : |v-u|≤|u|/2:=le_of_not_gt hbad
    have htr : |u|≤|v|+|v-u| := by
      have H:=abs_add_le v (u-v)
      rw [show v+(u-v)=u by ring,abs_sub_comm u v] at H
      exact H
    have hhalf : |u|/2≤|v|:=by linarith
    have hLower : δ/2≤Real.sqrt s*|v| := by
      calc
        _≤(Real.sqrt s*|u|)/2:=by linarith
        _=Real.sqrt s*(|u|/2):=by ring
        _≤_:=mul_le_mul_of_nonneg_left hhalf (Real.sqrt_nonneg _)
    have hSq := (sq_le_sq₀ (half_pos hδ).le (by positivity)).mpr hLower
    rw [div_pow,mul_pow,Real.sq_sqrt hs,sq_abs] at hSq
    have hV : 1≤4/δ^2*(s*v^2) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hδ2]
      linarith
    have hh:=mul_le_mul_of_nonneg_right hV (sq_nonneg u)
    have hPos : 0≤4*(v-u)^2:=by positivity
    rw [one_mul,mul_assoc] at hh
    linarith

theorem scaledSquaredTail_filtered_bound {X : Type*} [MeasurableSpace X] (τ : Measure X)
    (u v : X→ℝ) (hu : Measurable u) (hv : Measurable v) {s δ : ℝ} (hs : 0≤s) (hδ : 0<δ) :
    scaledSquaredTail τ u s δ≤
      ENNReal.ofReal 4*(∫⁻ x,ENNReal.ofReal ((v x-u x)^2)∂τ)+
      ENNReal.ofReal (4/δ^2)*(∫⁻ x,ENNReal.ofReal (s*(v x)^2*(u x)^2)∂τ) := by
  let T:={x | δ<Real.sqrt s*|u x|}
  have hT : MeasurableSet T:=measurableSet_lt measurable_const (measurable_const.mul (continuous_abs.measurable.comp hu))
  unfold scaledSquaredTail
  rw [←lintegral_indicator hT]
  have hM : Measurable (fun x=>ENNReal.ofReal 4*ENNReal.ofReal ((v x-u x)^2)) :=
    measurable_const.mul ((hv.sub hu).pow_const 2).ennreal_ofReal
  calc
    _≤∫⁻ x,ENNReal.ofReal 4*ENNReal.ofReal ((v x-u x)^2)+
      ENNReal.ofReal (4/δ^2)*ENNReal.ofReal (s*(v x)^2*(u x)^2)∂τ := by
      apply lintegral_mono
      intro x
      by_cases hx:x∈T
      · rw [indicator_of_mem hx]
        change ENNReal.ofReal (u x^2)≤ENNReal.ofReal 4*ENNReal.ofReal ((v x-u x)^2)+
          ENNReal.ofReal (4/δ^2)*ENNReal.ofReal (s*(v x)^2*(u x)^2)
        rw [←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),
          ←ENNReal.ofReal_mul (by positivity : 0≤4/δ^2),←ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (high_tail_scalar hs hδ hx)
      · rw [indicator_of_notMem hx];exact zero_le
    _=_:=by
      have hV : Measurable (fun x=>ENNReal.ofReal ((v x-u x)^2)):=
        ((hv.sub hu).pow_const 2).ennreal_ofReal
      have hW : Measurable (fun x=>ENNReal.ofReal (s*(v x)^2*(u x)^2)):=
        ((measurable_const.mul (hv.pow_const 2)).mul (hu.pow_const 2)).ennreal_ofReal
      rw [lintegral_add_left hM,lintegral_const_mul _ hV,lintegral_const_mul _ hW]

/-- The physical weighted high-tail hypothesis required for the actual
dyadic selection follows from genuine filtered closeness and one
weighted trace limit. -/
theorem scaledSquaredTail_filtered_tendsto_zero {X : Type*} [MeasurableSpace X]
    (τ : ℕ→Measure X) (u v : ℕ→X→ℝ) (hu : ∀i,Measurable (u i)) (hv : ∀i,Measurable (v i))
    (s : ℕ→ℝ) (hs : ∀i,0≤s i)
    (hDiff : Tendsto (fun i=>∫⁻ x,ENNReal.ofReal ((v i x-u i x)^2)∂τ i) atTop (𝓝 0))
    (hWeighted : Tendsto (fun i=>∫⁻ x,ENNReal.ofReal (s i*(v i x)^2*(u i x)^2)∂τ i) atTop (𝓝 0)) :
    ∀ δ>0,Tendsto (fun i=>scaledSquaredTail (τ i) (u i) (s i) δ) atTop (𝓝 0) := by
  intro δ hδ
  have h₁ : Tendsto (fun i=>ENNReal.ofReal 4*(∫⁻ x,ENNReal.ofReal ((v i x-u i x)^2)∂τ i)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top) hDiff (Or.inr ENNReal.ofReal_ne_top)
  have h₂ : Tendsto (fun i=>ENNReal.ofReal (4/δ^2)*(∫⁻ x,ENNReal.ofReal (s i*(v i x)^2*(u i x)^2)∂τ i)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top) hWeighted (Or.inr ENNReal.ofReal_ne_top)
  have h := h₁.add h₂
  rw [zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (.of_forall fun _=>zero_le)
    (.of_forall fun i=>scaledSquaredTail_filtered_bound (τ i) (u i) (v i) (hu i) (hv i) (hs i) hδ)

end YauGap.Frequency
