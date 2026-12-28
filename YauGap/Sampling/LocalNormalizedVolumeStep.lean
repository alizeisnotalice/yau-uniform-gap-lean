module
public import YauGap.Sampling.LocalNormalizedSourceStep

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic
open Metric Set Filter MeasureTheory
open scoped ENNReal

variable {n : ℕ}

/-- The volume contribution of a genuinely local nested upper estimate,
expressed in the same physical normalized volume budget as Harnack. -/
theorem localNormalized_volume_step (n : ℕ) (p z : E (n+2)) {R r A : ℝ}
    (hR : 0<R) (hr : 0<r) (hrR : r≤R/16) (hA : 0≤A)
    (hz : z∈ball p (r/2)) (Z : E (n+2)→ℝ)
    (hZ : ContinuousOn Z (unitSphere n)) (hZm : Measurable Z) (hZ0 : ∀ y∈unitSphere n,0≤Z y)
    (α V : ℝ≥0∞)
    (hV : (∫⁻ y,α*ENNReal.ofReal (Z y) ∂localNormalizedVolume p R)≤V) :
    α*ENNReal.ofReal (A/(r/2)^(n+1)*(∫ y in closedBall z (r/2),Z y ∂sphereVolume n))≤
      ENNReal.ofReal (A*(R/(r/2))^(n+1))*V := by
  let ν:=sphereVolume n
  let : IsFiniteMeasure ν:=finite_sphereVolume n
  let E₀:=localSphereCapSet p (R/4)
  let t:=r/2
  have ht : 0<t:=by dsimp [t];positivity
  have hOn : ∀ᵐ y ∂ν,y∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hI:=local_integrable_continuousOn_sphere ν hOn Z hZ
  have hNon : 0≤ᵐ[ν.restrict (closedBall z t)] Z:=ae_restrict_of_ae (hOn.mono hZ0)
  have hSub : closedBall z t∩unitSphere n⊆E₀ := by
    intro y hy
    refine ⟨mem_ball.mpr ?_,hy.2⟩
    have hdist:=dist_triangle y z p
    have h1:=mem_closedBall.mp hy.1
    have h2:=mem_ball.mp hz
    dsimp [t] at h1
    linarith
  have hRest : ν.restrict (closedBall z t)≤ν.restrict E₀ := by
    have he : ν.restrict (closedBall z t)=ν.restrict (closedBall z t∩unitSphere n) := by
      apply Measure.restrict_congr_set
      filter_upwards [hOn] with y hy
      simp [hy]
    rw [he]
    exact Measure.restrict_mono hSub le_rfl
  have hV' : ENNReal.ofReal ((R^(n+1))⁻¹)*(∫⁻ y,α*ENNReal.ofReal (Z y) ∂ν.restrict E₀)≤V := by
    simpa only [localNormalizedVolume_integral] using hV
  have hIntBound : (∫⁻ y,α*ENNReal.ofReal (Z y) ∂ν.restrict E₀)≤ENNReal.ofReal (R^(n+1))*V := by
    have hp : 0<R^(n+1):=pow_pos hR _
    have h:=mul_le_mul_right hV' (ENNReal.ofReal (R^(n+1)))
    rw [←mul_assoc,←ENNReal.ofReal_mul hp.le,mul_inv_cancel₀ hp.ne',ENNReal.ofReal_one,one_mul] at h
    exact h
  have hIntSmall : (∫⁻ y,α*ENNReal.ofReal (Z y) ∂ν.restrict (closedBall z t))≤ENNReal.ofReal (R^(n+1))*V :=
    (lintegral_mono' hRest le_rfl).trans hIntBound
  have hCoef : 0≤A/t^(n+1):=div_nonneg hA (pow_nonneg ht.le _)
  change α*ENNReal.ofReal (A/t^(n+1)*(∫ y,Z y ∂ν.restrict (closedBall z t)))≤_
  rw [ENNReal.ofReal_mul hCoef,ofReal_integral_eq_lintegral_ofReal hI.restrict hNon]
  calc
    _=ENNReal.ofReal (A/t^(n+1))*(∫⁻ y,α*ENNReal.ofReal (Z y) ∂ν.restrict (closedBall z t)) := by
      rw [lintegral_const_mul _ hZm.ennreal_ofReal]
      ac_rfl
    _≤ENNReal.ofReal (A/t^(n+1))*(ENNReal.ofReal (R^(n+1))*V) := mul_le_mul_right hIntSmall _
    _=_ := by
      rw [←mul_assoc,←ENNReal.ofReal_mul hCoef]
      congr 2
      change A/t^(n+1)*R^(n+1)=A*(R/t)^(n+1)
      rw [div_pow R t,div_mul_eq_mul_div, mul_div_assoc]

end YauGap.Sampling
