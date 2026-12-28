module
public import YauGap.Sampling.LocalPhysicalMixedHarnack
public import YauGap.Sampling.LocalScaledKernelRow

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic
open Metric Set Filter MeasureTheory
open scoped ENNReal

variable {n : ℕ} {M : Set (E (n+2))}

noncomputable def localInnerMeasure (μ : Measure (E (n+2))) (p : E (n+2)) (R : ℝ) : Measure (E (n+2)) :=
  (μ (ball p (R/4)))⁻¹•μ.restrict (localSphereCapSet p (R/16))

/-- Normalize only by the actual inner area mass. All constants are
independent of that mass. Recenter every ambient test ball on an
actual surface point of the restricted support. -/
theorem localInnerMeasure_growth (hM : Hypersurface M) (c : ℝ≥0∞) (hc : c≠⊤)
    (p : E (n+2)) {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hMass : (c•surfaceMeasure M) (ball p (R/4))≠0) :
    let μ:=c•surfaceMeasure M
    let η:=localInnerMeasure μ p R
    η univ≤1 ∧
    ∀ z:E (n+2),∀ s:ℝ,0<s→s≤2*R→
      η (ball z s)≤ENNReal.ofReal (Real.exp ((n:ℝ)/4)*16^n*(s/R)^n) := by
  dsimp only
  let μ:=c•surfaceMeasure M
  let D:=localSphereCapSet p (R/16)
  let S:=ball p (R/4)
  let m:=μ S
  let η:=localInnerMeasure μ p R
  let : IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure μ:=⟨by change c*surfaceMeasure M univ<⊤;exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  have hm : m≠0 := hMass
  have hmt : m≠⊤ := measure_ne_top _ _
  have hmr : 0<m.toReal:=ENNReal.toReal_pos hm hmt
  have hSub:D⊆S:=fun y hy=>ball_subset_ball (by linarith) hy.1
  have hηMass : η univ≤1 := by
    change m⁻¹•μ.restrict D univ≤1
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul]
    exact (mul_le_mul_right (measure_mono hSub) _).trans_eq (ENNReal.inv_mul_cancel hm hmt)
  refine ⟨hηMass,?_⟩
  intro z s hs hsR
  by_cases hsmall:s≤R/16
  · change (m⁻¹•μ.restrict D) (ball z s)≤_
    rw [Measure.smul_apply,Measure.restrict_apply measurableSet_ball,smul_eq_mul]
    by_cases hN:(ball z s∩D).Nonempty
    · obtain ⟨y,hy⟩:=hN
      have hB : ball z s∩D⊆ball y (2*s) := by
        intro w hw
        have ht:=dist_triangle w z y
        rw [dist_comm z y] at ht
        exact mem_ball.mpr (ht.trans_lt (by linarith [mem_ball.mp hw.1,mem_ball.mp hy.1]))
      have hB' : ball y (R/8)⊆S := by
        intro w hw
        exact mem_ball.mpr ((dist_triangle w y p).trans_lt (by linarith [mem_ball.mp hw,mem_ball.mp hy.2.1]))
      have hMon := volumeMinimal_open_ball_growth hM y hy.2.2 c hc (show 0<2*s by positivity)
        (show 2*s≤R/8 by linarith) (show R/8≤1 by linarith)
      have hMass' := measureReal_mono hB' (measure_ne_top μ S)
      change μ.real (ball y (2*s))≤Real.exp ((n:ℝ)/4)*(2*s/(R/8))^n*μ.real (ball y (R/8)) at hMon
      have hMon' : μ (ball y (2*s))≤ENNReal.ofReal (Real.exp ((n:ℝ)/4)*16^n*(s/R)^n)*m := by
        rw [←ENNReal.ofReal_toReal (measure_ne_top μ (ball y (2*s))),
          ←ENNReal.ofReal_toReal hmt,←ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        refine hMon.trans ((mul_le_mul_of_nonneg_left hMass' (by positivity)).trans_eq ?_)
        congr 1
        rw [show 2*s/(R/8)=16*(s/R) by ring,mul_pow]
        exact (by ring : Real.exp ((n:ℝ)/4)*(16^n*(s/R)^n)=Real.exp ((n:ℝ)/4)*16^n*(s/R)^n)
      calc
        _≤m⁻¹*μ (ball y (2*s)) := mul_le_mul_right (measure_mono hB) _
        _≤m⁻¹*(ENNReal.ofReal (Real.exp ((n:ℝ)/4)*16^n*(s/R)^n)*m) := mul_le_mul_right hMon' _
        _=ENNReal.ofReal (Real.exp ((n:ℝ)/4)*16^n*(s/R)^n) := by
          rw [show m⁻¹*(ENNReal.ofReal (Real.exp ((n:ℝ)/4)*16^n*(s/R)^n)*m)=
            (m⁻¹*m)*ENNReal.ofReal (Real.exp ((n:ℝ)/4)*16^n*(s/R)^n) by ac_rfl,
            ENNReal.inv_mul_cancel hm hmt,one_mul]
    · rw [Set.not_nonempty_iff_eq_empty.mp hN,measure_empty,mul_zero]
      exact bot_le
  · have hs' : 1≤16*(s/R) := by rw [show 16*(s/R)=16*s/R by ring];apply (one_le_div₀ hR).2;linarith [le_of_not_ge hsmall]
    have hPow := one_le_pow₀ hs' (n:=n)
    have hExp : 1≤Real.exp ((n:ℝ)/4):=Real.one_le_exp_iff.2 (by positivity)
    have hC : 1≤Real.exp ((n:ℝ)/4)*16^n*(s/R)^n := by
      rw [show Real.exp ((n:ℝ)/4)*16^n*(s/R)^n=Real.exp ((n:ℝ)/4)*(16*(s/R))^n by rw [mul_pow];ring]
      exact one_le_mul_of_one_le_of_one_le hExp hPow
    exact ((measure_mono (subset_univ _)).trans hηMass).trans (by simpa using ENNReal.ofReal_le_ofReal hC)

end YauGap.Sampling
