module
public import YauGap.Limit.PhysicalDensityGeometry
public import YauGap.Sampling.LocalPositiveCapGrowth

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Sampling

/-- Full (unrestricted) closed-ball growth for the actual physical
normalized measure on a sufficiently small cap. This follows from
the already proved true density radius, not from a new assumed
surface bound. -/
theorem physicalDensity_full_cap_growth {n:ℕ}{M:Set (E (n+2))}
    (hM:Hypersurface M)(hn:0<n){κ σ δ₀:ℝ}(hκ:0≤κ)(hσ:0<σ)(hδ₀:0<δ₀)(hδ₁:δ₀≤1)
    (p:sphere (0:E (n+2)) 1){R:ℝ}(hR:0<R)
    (hRsmall:16*R≤physicalDensityRadius M κ σ δ₀ p.val):
    let d:=physicalDensityRadius M κ σ δ₀ p.val
    let A:=2*Real.exp ((n:ℝ)/4)*2^n*2^n*2^n
    let μ:=ENNReal.ofReal σ⁻¹ • (ENNReal.ofReal κ•surfaceMeasure M)
    ∀y∈localSphereCapSet p.val (R/4),∀r:ℝ,0<r → r≤2*R →
      μ.real (closedBall y r)≤(A/d)*r^n:=by
  intro d A μ y hy r hr hrR
  let a:=ENNReal.ofReal κ
  let ν:=volumeSphereTraceMeasure M a
  let ρ:=a•surfaceMeasure M
  let y':sphere (0:E (n+2)) 1:=⟨y,mem_sphere_zero_iff_norm.mpr hy.2⟩
  have hd:0<d:=(show 0<16*R by positivity).trans_le hRsmall
  have hdEq:d=densityRadius ν n σ δ₀ p:=physicalDensityRadius_eq_subtype hM κ σ δ₀ p
  obtain ⟨_,hGrowth⟩:=volumeMinimal_densityRadius_basic hM hn a ENNReal.ofReal_ne_top hσ hδ₀ hδ₁
  have hyNear:dist y' p≤densityRadius ν n σ δ₀ p/4:=by
    rw[←hdEq]
    change dist y p.val≤d/4
    nlinarith[mem_ball.mp hy.1]
  have hrSmall:2*r≤densityRadius ν n σ δ₀ p/4:=by rw[←hdEq];linarith
  have hB:ρ.real (ball y (2*r))≤(2*Real.exp ((n:ℝ)/4)*2^n*2^n)*(σ/d)*(2*r)^n:=by
    have hh:=(hGrowth p y' hyNear).2.2 (2*r) (by positivity) hrSmall
    rw[←actualSurface_density_ball_eq hM a y' (2*r),←hdEq] at hh
    exact (show ρ.real (ball y (2*r))≤2*(Real.exp ((n:ℝ)/4)*2^n)*2^n*(σ/d)*(2*r)^n from hh).trans_eq (by ring)
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure ρ:=Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hSub:closedBall y r⊆ball y (2*r):=fun z hz=>mem_ball.mpr
    ((mem_closedBall.mp hz).trans_lt (by linarith))
  have hMbd:μ.real (closedBall y r)=σ⁻¹*ρ.real (closedBall y r):=by
    change (ENNReal.ofReal σ⁻¹ •ρ).real _=_
    rw[measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (inv_nonneg.mpr hσ.le)]
  rw[hMbd]
  calc
    _≤σ⁻¹*ρ.real (ball y (2*r)):=mul_le_mul_of_nonneg_left
      (measureReal_mono hSub (measure_ne_top _ _)) (inv_nonneg.mpr hσ.le)
    _≤σ⁻¹*((2*Real.exp ((n:ℝ)/4)*2^n*2^n)*(σ/d)*(2*r)^n):=mul_le_mul_of_nonneg_left hB
      (inv_nonneg.mpr hσ.le)
    _=_:=by dsimp[A];rw[mul_pow];field_simp[hd.ne',hσ.ne'] <;> ring

end YauGap.Limit
