module
public import YauGap.Sampling.LocalPositiveNestedValues

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic
open Metric Set Filter MeasureTheory
open scoped ENNReal

variable {n : ℕ}
theorem localPositive_nested_values_all (n : ℕ) (hn : 2≤n) :
    ∃ D : ℝ≥0∞,D≠⊤∧
    ∀ {M : Set (E (n+2))} (hM : Hypersurface M)
      (c : ℝ≥0∞) (hc : c≠⊤) (p : E (n+2)) {R : ℝ} (hR : 0<R) (hR1 : R≤1)
      (m : ℕ) (hm : n+1≤m) (Z : ℕ→E (n+2)→ℝ)
      (hZ : ∀ j,ContinuousOn (Z j) (unitSphere n)) (hZm : ∀ j,Measurable (Z j))
      (hZ0 : ∀ j y,y∈unitSphere n→0≤Z j y)
      (U : Set (E (n+2))) (hU : closedBall p R∩unitSphere n⊆U)
      (hEq : ∀ j,localPositiveSourceDistribution (c•surfaceMeasure M) U (Z (j+1)) (fun y=>Z j y-Z (j+1) y))
      (J : ℝ≥0∞) (hJ : J≠⊤)
      ,
      let ρ:=c•surfaceMeasure M
      let μ:=localNormalizedTrace ρ p R
      let ν:=localNormalizedVolume p R
      let δ:=μ univ
      (∀ j<m,(∫⁻ y,δ^(m-j)*ENNReal.ofReal (Z j y) ∂μ)≤δ*J)→
      (∀ j,1≤j→j≤m→(∫⁻ y,δ^(m-j)*ENNReal.ofReal (Z j y) ∂ν)≤J)→
      ∀ k,n+1≤k→k≤m→∀ z∈localSphereCapSet p (localNestedRadius R (n+1)),
        δ^(m-k)*ENNReal.ofReal (Z k z)≤D*J  := by
  obtain ⟨D,hD,hMain⟩:=localPositive_nested_values n hn
  obtain ⟨A,B,hA,hB,hStep⟩:=localNormalized_positive_step n hn
  let E₀:=ENNReal.ofReal (A*(32:ℝ)^(n+1))
  let D':=max D E₀
  refine ⟨D',(max_lt_iff.mpr ⟨hD.lt_top,ENNReal.ofReal_lt_top⟩).ne,?_⟩
  intro M hM c hc p R hR hR1 m hm Z hZ hZm hZ0 U hU hEq J hJ
  dsimp only
  intro hTrace hVol k hk hkm z hz
  let ρ:=c•surfaceMeasure M
  let μ:=localNormalizedTrace ρ p R
  let ν:=localNormalizedVolume p R
  let δ:=μ univ
  let : IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure ρ:=⟨by change c*surfaceMeasure M univ<⊤;exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  have hρ:=actualSurface_supported_sphere hM c
  by_cases hMass:ρ (ball p (R/4))≠0
  · exact (hMain hM c hc p hR hR1 m hm Z hZ hZm hZ0 U hU hEq J hJ hMass hTrace hVol k hk hkm z hz).trans
      (mul_le_mul_left (le_max_left _ _) _)
  · have hMass0 : ρ (ball p (R/4))=0 := not_not.mp hMass
    have hδ : δ=0 := by
      change localNormalizedTrace ρ p R univ=0
      rw [localNormalizedTrace_mass ρ hρ,hMass0,mul_zero]
    change δ^(m-k)*ENNReal.ofReal (Z k z)≤D'*J
    by_cases hkm':k=m
    · subst k
      rw [Nat.sub_self,pow_zero,one_mul]
      have hAtom (x:E (n+2)) : ρ {x}=0 := by
        unfold ρ
        rw [Measure.smul_apply,Absorption.surfaceMeasure_singleton (show 0<n by omega),smul_zero]
      have hDzero : ρ.restrict (localSphereCapSet p (R/16))=0 := by
        apply Measure.restrict_eq_zero.mpr
        exact (measure_mono (show localSphereCapSet p (R/16)⊆ball p (R/4) from fun y hy=>ball_subset_ball (by linarith) hy.1)).trans_eq hMass0 |>.antisymm bot_le
      have hScale : ρ.restrict (localSphereCapSet p (R/16))=(δ*ENNReal.ofReal (R^((n:ℝ)-1)))•(0:Measure (E (n+2))) := by
        rw [hDzero,smul_zero]
      have hz' : z∈localSphereCapSet p ((R/16)/2) := by
        refine ⟨ball_subset_ball ?_ hz.1,hz.2⟩
        unfold localNestedRadius
        have hPow : (2:ℝ)≤2^(n+1):=by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤n+1 by omega)
        rw [show R/16/2=R/32 by ring]
        apply div_le_div_of_nonneg_left hR.le (by positivity)
        nlinarith
      have hVm : (∫⁻ y,(1:ℝ≥0∞)*ENNReal.ofReal (Z m y) ∂ν)≤J := by
        simpa only [Nat.sub_self,pow_zero] using hVol m (by omega) le_rfl
      have hm1 : m-1+1=m:=by omega
      have hE := hEq (m-1)
      rw [hm1] at hE
      have hStep' := hStep ρ 0 hρ (by simp) hAtom p z hR hR1
        (show 0<R/16 by positivity) le_rfl hz' δ 1 0 J (by rw [hδ,mul_zero]) hScale
        (Z m) (Z (m-1)) (hZ m) (hZ _) (hZm m) (hZm _) (hZ0 _) (hZ0 _) U hE hU hVm
      have hrEq : R/(R/16/2)=32 := by field_simp [hR.ne'] <;> ring
      rw [hrEq,one_mul] at hStep'
      simp only [localKernelAction,lintegral_zero_measure,mul_zero,add_zero] at hStep'
      exact hStep'.trans (mul_le_mul_left (le_max_right _ _) _)
    · rw [hδ,zero_pow (by omega : m-k≠0),zero_mul]
      exact bot_le

end YauGap.Sampling
