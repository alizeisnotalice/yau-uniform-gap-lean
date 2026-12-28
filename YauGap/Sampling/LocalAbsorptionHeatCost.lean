module

public import YauGap.Sampling.LocalAbsorptionHeatLaw
public import YauGap.Sampling.LocalRadialCancellationFirstOrder
public import YauGap.Sampling.LocalAbsorptionMeanDefect

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ}

/-- The actual heat-law growth controls the column integral of the
order-one potential on every ambient center, including those outside
the hypersurface. -/
theorem localAbsorption_heat_column (n : ℕ) (hn : 2≤n)
    (π : Measure (E (n+2))) {r : ℝ} (hr : 0<r)
    (hGrowth : ∀ (z : E (n+2)) s,0<s→π (ball z s)≤
      ENNReal.ofReal (Real.exp (1/4+(n:ℝ)^2/2)*2^n*(s/r)^n)) :
      ∀ y,(∫⁻ p,localInversePower ((n:ℝ)-1) (r/2) p y ∂π)≤
        ENNReal.ofReal (Real.exp (1/4+(n:ℝ)^2/2)*2^n*2^n/r^(n-1)) := by
  let K:=Real.exp (1/4+(n:ℝ)^2/2)*2^n/r^n
  have hK : 0≤K := by dsimp [K];positivity
  intro y
  simp_rw [localInversePower_symm ((n:ℝ)-1) (r/2) _ y]
  have h := localInversePower_firstOrder_bound π n (by omega) y hK (by positivity : 0<r/2)
    (fun s hs _ => (hGrowth y s hs).trans_eq (by congr 1; dsimp [K];rw [div_pow];ring))
  refine h.trans_eq ?_
  congr 1
  dsimp [K]
  rw [show n=(n-1)+1 by omega,pow_succ r]
  field_simp [hr.ne']
  congr 1 <;> omega

/-- Heat law domination is retained on a measurable region containing
all of its actual mass. No density representative has to be chosen. -/
theorem localAbsorption_heat_integral_dom (μ π : Measure (E (n+2)))
    [IsFiniteMeasure μ] [IsFiniteMeasure π] (hμ : ∀ᵐ y ∂μ,y∈unitSphere n)
    (B V : Set (E (n+2))) (hV : MeasurableSet V) (hB : 0<μ B)
    (hπ : π≤(μ B)⁻¹•μ) (hSupp : ∀ᵐ y ∂π,y∈V)
    (Z : E (n+2)→ℝ) (hZ : ContinuousOn Z (unitSphere n))
    (hZ0 : ∀ y∈unitSphere n,0≤Z y) :
    (∫ y,Z y ∂π)≤(∫ y in V,Z y ∂μ)/(μ.real B) := by
  let μ':=μ.restrict V
  let ν:=(μ B)⁻¹•μ'
  have hDom : π≤ν := by
    rw [←Measure.restrict_eq_self_of_ae_mem hSupp]
    change π.restrict V≤(μ B)⁻¹•μ.restrict V
    rw [←Measure.restrict_smul]
    exact Measure.restrict_mono Subset.rfl hπ
  have hOn : ∀ᵐ y ∂μ',y∈unitSphere n := ae_restrict_of_ae hμ
  have hI := local_integrable_continuousOn_sphere μ' hOn Z hZ
  have hFin : (μ B)⁻¹≠⊤ := ENNReal.inv_ne_top.mpr hB.ne'
  have hN : 0≤ᵐ[ν] Z := Measure.ae_smul_measure (hOn.mono hZ0) _
  have hInt : Integrable Z ν := hI.smul_measure hFin
  have h := integral_mono_measure hDom hN hInt
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul] at h
  simpa [μ',div_eq_mul_inv,mul_comm,Measure.real] using h

end YauGap.Sampling
