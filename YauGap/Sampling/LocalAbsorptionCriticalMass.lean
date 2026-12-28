module

public import YauGap.Sampling.VolumeDensityMinimal

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry
open Filter Set MeasureTheory Metric
open scoped ENNReal

variable {n : ℕ} {M : Set (E (n+2))}

/-- Critical radius of the actual trace measure, rather than a formal
density parameter, provides the lower mass at every larger small
radius by the true radial mass growth theorem. -/
theorem localAbsorption_critical_mass (hM : Hypersurface M) (hn : 0<n)
    (c : ℝ≥0∞) (hc : c≠⊤) {σ d₀ : ℝ} (hσ : 0<σ) (hd₀ : 0<d₀) (hd₁ : d₀≤1)
    (x : sphere (0 : E (n+2)) 1) {r : ℝ}
    (hBelow : densityRadius (volumeSphereTraceMeasure M c) n σ d₀ x < d₀)
    (hR : densityRadius (volumeSphereTraceMeasure M c) n σ d₀ x ≤ r)
    (hr1 : r≤1) :
    (Real.exp ((n:ℝ)/4)*2^n)⁻¹*σ*r^(n-1) ≤
      (c•surfaceMeasure M).real (closedBall x.val r) := by
  let μ:=volumeSphereTraceMeasure M c
  let d:=densityRadius μ n σ d₀ x
  let A:=Real.exp ((n:ℝ)/4)*2^n
  let : IsFiniteMeasure μ:=volumeSphereTraceMeasure_isFinite hM hc
  obtain ⟨⟨l,hl,hPos⟩,_⟩ := volumeMinimal_densityRadius_basic hM hn c hc hσ hd₀ hd₁
  have hd : 0<d := hl.trans_le (hPos x)
  have hr : 0<r := hd.trans_le hR
  have hCrit := densityRadius_critical_of_lt_cap hσ.le hd₀.le hd hBelow
  have hMass : σ*d^(n-1)≤μ.real (closedBall x d) := by
    have h := ENNReal.toReal_mono (measure_ne_top μ _) hCrit.2
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hGrowth := radialMassGrowth_volumeSphereTraceMeasure hM c hc (le_rfl : (1:ℝ)≤1)
  have h := hMass.trans (hGrowth x d r hd hR hr1)
  have hA : 0<A := by dsimp [A];positivity
  have hμR : μ.real (closedBall x r)=(c•surfaceMeasure M).real (closedBall x.val r) := by
    rw [←map_volumeSphereTraceMeasure hM c,measureReal_def,measureReal_def,
      MeasurableEmbedding.subtypeVal (isClosed_sphere.measurableSet : MeasurableSet (sphere (0:E (n+2)) 1)) |>.map_apply]
    rfl
  rw [←hμR]
  have hq : 0<d/r:=div_pos hd hr
  have hRpow : 0<r^(n-1):=pow_pos hr _
  have hDpow : 0<d^(n-1):=pow_pos hd _
  have h' : σ*r^(n-1)≤A*μ.real (closedBall x r) := by
    let t:=(d/r)^(n-1)
    have ht : 0<t := pow_pos hq _
    have hRatio : d/r≤1 := (div_le_one hr).2 hR
    have hPow : (d/r)^n≤t := by
      nth_rw 1 [show n=(n-1)+1 by omega]
      rw [pow_succ]
      exact mul_le_of_le_one_right ht.le hRatio
    have h1 : σ*d^(n-1)≤(A*μ.real (closedBall x r))*t :=
      h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hA.le)
        (measureReal_nonneg)).trans_eq (by ring))
    have hEq : σ*d^(n-1)=(σ*r^(n-1))*t := by
      dsimp [t];rw [div_pow];field_simp [hr.ne']
    rw [hEq] at h1
    exact (mul_le_mul_iff_left₀ ht).1 h1

  have hFinal := (div_le_iff₀ hA).2 (h'.trans_eq (mul_comm _ _))
  simpa [A,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hFinal

end YauGap.Sampling
