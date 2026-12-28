module
public import YauGap.Sampling.LocalNormalizedPositiveStep
public import YauGap.Sampling.LocalConformalPotentialLimit

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic
open Metric Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable def localNestedRadius (R : ℝ) (j : ℕ) : ℝ := R/(16*2^j)

theorem localNestedRadius_pos {R : ℝ} (hR : 0<R) (j : ℕ) : 0<localNestedRadius R j := by
  unfold localNestedRadius
  positivity

theorem localNestedRadius_le {R : ℝ} (hR : 0<R) (j : ℕ) : localNestedRadius R j≤R/16 := by
  unfold localNestedRadius
  exact div_le_div_of_nonneg_left hR.le (by norm_num)
    (by nlinarith [one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=j)])

theorem localNestedRadius_succ (R : ℝ) (j : ℕ) : localNestedRadius R (j+1)=localNestedRadius R j/2 := by
  unfold localNestedRadius
  rw [pow_succ]
  ring

theorem localNestedRadius_ratio {R : ℝ} (hR : 0<R) (j : ℕ) :
    R/(localNestedRadius R j/2)=16*2^(j+1) := by
  unfold localNestedRadius
  rw [pow_succ]
  field_simp [hR.ne'] <;> ring

theorem localENNReal_remove_epsilon (D J v : ℝ≥0∞) (hD : D≠⊤)
    (h : ∀ ε : ℝ,0<ε→v≤D*(J+ENNReal.ofReal ε)) : v≤D*J := by
  have hε : Tendsto (fun j:ℕ=>ENNReal.ofReal (localConformalRegularScale j)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal localConformalRegularScale_tendsto
  have hJ : Tendsto (fun j:ℕ=>J+ENNReal.ofReal (localConformalRegularScale j)) atTop (𝓝 J) := by
    simpa only [add_zero] using tendsto_const_nhds.add hε
  exact ge_of_tendsto (ENNReal.Tendsto.const_mul hJ (Or.inr hD)) (Eventually.of_forall fun j=>h _ (localConformalRegularScale_pos j))

variable {n : ℕ}

/-- Actual physical nested smoothing for the whole sequence after its
genuine backward Harnack budgets. The constant is chosen before the
surface, density, radius, and profiles. No positive center-value
assumption is needed: the finite source is normalized at J+ε and the
actual ε→0 limit is taken. -/
theorem localPositive_nested_values (n : ℕ) (hn : 2≤n) :
    ∃ D : ℝ≥0∞,D≠⊤∧
    ∀ {M : Set (E (n+2))} (hM : Hypersurface M)
      (c : ℝ≥0∞) (hc : c≠⊤) (p : E (n+2)) {R : ℝ} (hR : 0<R) (hR1 : R≤1)
      (m : ℕ) (hm : n+1≤m) (Z : ℕ→E (n+2)→ℝ)
      (hZ : ∀ j,ContinuousOn (Z j) (unitSphere n)) (hZm : ∀ j,Measurable (Z j))
      (hZ0 : ∀ j y,y∈unitSphere n→0≤Z j y)
      (U : Set (E (n+2))) (hU : closedBall p R∩unitSphere n⊆U)
      (hEq : ∀ j,localPositiveSourceDistribution (c•surfaceMeasure M) U (Z (j+1)) (fun y=>Z j y-Z (j+1) y))
      (J : ℝ≥0∞) (hJ : J≠⊤)
      (hMass : (c•surfaceMeasure M) (ball p (R/4))≠0),
      let ρ:=c•surfaceMeasure M
      let μ:=localNormalizedTrace ρ p R
      let ν:=localNormalizedVolume p R
      let δ:=μ univ
      (∀ j<m,(∫⁻ y,δ^(m-j)*ENNReal.ofReal (Z j y) ∂μ)≤δ*J)→
      (∀ j,1≤j→j≤m→(∫⁻ y,δ^(m-j)*ENNReal.ofReal (Z j y) ∂ν)≤J)→
      ∀ k,n+1≤k→k≤m→∀ z∈localSphereCapSet p (localNestedRadius R (n+1)),
        δ^(m-k)*ENNReal.ofReal (Z k z)≤D*J := by
  obtain ⟨A,B,hA,hB,hStep⟩:=localNormalized_positive_step n hn
  let C:=Real.exp ((n:ℝ)/4)*16^n
  let V₀:=ENNReal.ofReal (A*(16*2^(n+1))^(n+1))
  obtain ⟨D,hD,hIter⟩:=local_scaled_kernel_uniform_iteration_coeff (X:=E (n+2)) n (by omega)
    C (by dsimp [C];positivity) V₀ 1 1 (ENNReal.ofReal B) ENNReal.ofReal_ne_top (by norm_num)
    (by norm_num) ENNReal.ofReal_ne_top
  refine ⟨D,hD,?_⟩
  intro M hM c hc p R hR hR1 m hm Z hZ hZm hZ0 U hU hEq J hJ hMass
  dsimp only
  intro hTrace hVol k hk hkm z hz
  let ρ:=c•surfaceMeasure M
  let μ:=localNormalizedTrace ρ p R
  let ν:=localNormalizedVolume p R
  let δ:=μ univ
  let η:=localInnerMeasure ρ p R
  let : IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure ρ:=⟨by change c*surfaceMeasure M univ<⊤;exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  let : IsFiniteMeasure η:=⟨(localInnerMeasure_growth hM c hc p hR hR1 hMass).1.trans_lt (by norm_num)⟩
  have hρ:=actualSurface_supported_sphere hM c
  have hAtom (x:E (n+2)) : ρ {x}=0 := by
    unfold ρ
    rw [Measure.smul_apply,Absorption.surfaceMeasure_singleton (show 0<n by omega),smul_zero]
  have ⟨hη,hScale⟩:=localInnerMeasure_scale_exact ρ hρ p hR (by omega : 1≤n)
  have ⟨hηMass,hηGrowth⟩:=localInnerMeasure_growth hM c hc p hR hR1 hMass
  let base:=k-(n+1)
  have hb : base+(n+1)=k:=by dsimp [base];omega
  change δ^(m-k)*ENNReal.ofReal (Z k z)≤D*J
  apply localENNReal_remove_epsilon D J _ hD
  intro e he
  let T:=J+ENNReal.ofReal e
  have hT : T≠0 := (show 0<T from (ENNReal.ofReal_pos.mpr he).trans_le le_add_self).ne'
  have hT' : T≠⊤ := ENNReal.add_ne_top.mpr ⟨hJ,ENNReal.ofReal_ne_top⟩
  let ξ:=T⁻¹
  let α:=fun j:ℕ=>ξ*δ^(m-j)
  have hξ : ξ*J≤1 := (mul_le_mul_right (show J≤T from le_self_add) _).trans_eq
    (ENNReal.inv_mul_cancel hT hT')
  have hV (j:ℕ) (hj:1≤j) (hjm:j≤m) : (∫⁻ y,α j*ENNReal.ofReal (Z j y) ∂ν)≤1 := by
    simp_rw [α,mul_assoc]
    have hM : Measurable (fun y=>δ^(m-j)*ENNReal.ofReal (Z j y)) := measurable_const.mul (hZm j).ennreal_ofReal
    rw [lintegral_const_mul _ hM]
    exact (mul_le_mul_right (hVol j hj hjm) _).trans hξ
  have hI (j:ℕ) (hj:j<m) : (∫⁻ y,α j*ENNReal.ofReal (Z j y) ∂η)≤1 := by
    apply localInnerMeasure_trace_budget ρ hρ p hR hMass _ 1
    simp_rw [α,mul_assoc]
    have hM : Measurable (fun y=>δ^(m-j)*ENNReal.ofReal (Z j y)):=measurable_const.mul (hZm j).ennreal_ofReal
    rw [lintegral_const_mul _ hM]
    refine (mul_le_mul_right (hTrace j hj) _).trans ?_
    rw [show ξ*(δ*J)=δ*(ξ*J) by ac_rfl,mul_one]
    simpa only [mul_one] using mul_le_mul_right hξ δ
  let F:=fun j:ℕ=>(localSphereCapSet p (localNestedRadius R j)).indicator
    (fun y=>α (base+j)*ENNReal.ofReal (Z (base+j) y))
  have hFm (j:ℕ) : Measurable (F j) :=
    (measurable_const.mul (hZm (base+j)).ennreal_ofReal).indicator (measurableSet_localSphereCapSet p _)
  have hF0 : (∫⁻ y,F 0 y ∂η)≤1 := by
    refine (lintegral_mono (fun y=>indicator_le_self _ (fun y=>α (base+0)*ENNReal.ofReal (Z (base+0) y)) y)).trans ?_
    exact hI _ (by omega)
  have hRec (j:ℕ) (hj:j≤n) (y:E (n+2)) :
      F (j+1) y≤V₀+ENNReal.ofReal B*localKernelAction η
        (localScaledInversePower ((n:ℝ)-1) R) (F j) y := by
    by_cases hy:y∈localSphereCapSet p (localNestedRadius R (j+1))
    · have hNext : y∈localSphereCapSet p (localNestedRadius R j/2):=by rwa [localNestedRadius_succ] at hy
      have hPos : 1≤base+j+1:=by omega
      have hLim : base+j+1≤m:=by omega
      have hRel : α (base+j+1)*δ=α (base+j) := by
        unfold α
        rw [mul_assoc,←pow_succ]
        congr 2
        omega
      have hUj := hEq (base+j)
      have hStep' := hStep ρ η hρ hη hAtom p y hR hR1 (localNestedRadius_pos hR j)
        (localNestedRadius_le hR j) hNext δ (α (base+j+1)) (α (base+j)) 1 hRel hScale
        (Z (base+j+1)) (Z (base+j)) (hZ _) (hZ _) (hZm _) (hZm _) (hZ0 _) (hZ0 _) U hUj hU (hV _ hPos hLim)
      have hRatio : R/(localNestedRadius R j/2)≤16*2^(n+1) := by
        rw [localNestedRadius_ratio hR j]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega)) (by norm_num)
      have hCoef := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg hR.le (div_nonneg (localNestedRadius_pos hR j).le (by norm_num))) hRatio (n+1)) hA.le)
      change (localSphereCapSet p (localNestedRadius R (j+1))).indicator
        (fun y=>α (base+(j+1))*ENNReal.ofReal (Z (base+(j+1)) y)) y≤_
      rw [indicator_of_mem hy,←Nat.add_assoc]
      exact hStep'.trans (add_le_add (by simpa only [mul_one,V₀] using hCoef) le_rfl)
    · change (localSphereCapSet p (localNestedRadius R (j+1))).indicator _ y≤_
      rw [indicator_of_notMem hy];exact bot_le
  have hFinal:=hIter η hηMass hR hηGrowth F hFm hF0 hRec z
  change (localSphereCapSet p (localNestedRadius R (n+1))).indicator
    (fun y=>α (base+(n+1))*ENNReal.ofReal (Z (base+(n+1)) y)) z≤D at hFinal
  rw [indicator_of_mem hz,hb] at hFinal
  have hFinal' := mul_le_mul_right hFinal T
  change T*(T⁻¹*δ^(m-k)*ENNReal.ofReal (Z k z))≤T*D at hFinal'
  rw [←mul_assoc,←mul_assoc,ENNReal.mul_inv_cancel hT hT',one_mul,mul_comm T D] at hFinal'
  exact hFinal'

end YauGap.Sampling
