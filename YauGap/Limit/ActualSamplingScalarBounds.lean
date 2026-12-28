module
public import YauGap.Limit.ActualSamplingProfileTest
public import YauGap.Rotation.IncrementGroupedPhysicalMass

@[expose] public noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling
namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)}
local notation "V" => LocalAmbient n
local notation "W" => Measure.real (roundVolume n) univ

/-- The removed mean error is bounded with the real physical
per-scale support mass and square-list integral. The trace-scale
support mass is derived here by the actual constant test. -/
theorem actualSampling_removed_mean_sum (n:ℕ):
    ∃C:ℝ,0<C∧∀(μ:Measure (LocalAmbient n))[IsFiniteMeasure μ]
    {ι τ:Type*}(I:Finset ι)(J:Finset τ)(P:ι→Set (LocalAmbient n))
    (r:ι→ℝ){σ D b:ℝ}(hσ:0<σ)(hD:0≤D)(hb:0≤b)
    (hP:∀i∈I,MeasurableSet (P i)∧P i⊆unitSphere n)
    (hr:∀i∈I,0<r i∧r i≤1/8)
    (hGrowth:∀i∈I,∀q∈P i,∀s,0<s→s≤6*r i→μ (ball q s)≤ENNReal.ofReal ((D*σ/r i)*s^n))
    (G:ι→τ→LocalAmbient n→ℝ)
    (hG:∀i∈I,∀m∈J,MemLp (G i m) 2 μ)
    (hSupp:∀i∈I,∀m∈J,∀ᵐ q∂μ,q∉P i→G i m q=0),
    (∑i∈I,∑m∈J,(b*r i)^2*(∫x,|G i m x|∂μ)^2)≤
      C*D*b^2*σ*(∑i∈I,∑m∈J,∫x,(G i m x)^2∂μ):=by
  obtain ⟨C,hC,hComp⟩:=increment_physical_compensation n
  refine ⟨C,hC,?_⟩
  intro μ _ ι τ I J P r σ D b hσ hD hb hP hr hGrowth G hG hSupp
  have hOne (i:ι)(hi:i∈I)(m:τ)(hm:m∈J):
      (b*r i)^2*(∫x,|G i m x|∂μ)^2≤C*D*b^2*σ*(∫x,(G i m x)^2∂μ):=by
    let F:LocalAmbient n→ℝ:=(P i).indicator (fun x=>|G i m x|)
    have hF:MemLp F 2 μ:=((hG i hi m hm).abs.indicator (hP i hi).1.nullMeasurableSet)
    have hEq:F=ᵐ[μ] fun x=>|G i m x|:=by
      filter_upwards [hSupp i hi m hm] with x hx
      by_cases h:x∈P i
      · exact indicator_of_mem h _
      · simp [F,indicator_of_notMem h,hx h]
    have h0:∀x∉P i,F x=0:=fun x hx=>indicator_of_notMem hx _
    have hc:=hComp μ (P i) (hP i hi).1 (hP i hi).2 (r i) (D*σ/r i)
      (hr i hi).1 (hr i hi).2 (div_nonneg (mul_nonneg hD hσ.le) (hr i hi).1.le)
      (hGrowth i hi) F hF h0
    have hI:(∫x,F x∂μ)=∫x,|G i m x|∂μ:=integral_congr_ae hEq
    have hI₂:(∫x,(F x)^2∂μ)=∫x,(G i m x)^2∂μ:=by
      apply integral_congr_ae
      filter_upwards [hEq] with x hx
      rw [hx,sq_abs]
    rw [hI,hI₂] at hc
    apply (mul_le_mul_of_nonneg_left hc (sq_nonneg (b*r i))).trans_eq
    have hri:0<r i:=(hr i hi).1
    field_simp
    <;> ring
  calc
    _≤∑i∈I,∑m∈J,C*D*b^2*σ*(∫x,(G i m x)^2∂μ):=
      sum_le_sum fun i hi=>sum_le_sum fun m hm=>hOne i hi m hm
    _=_:=by simp_rw [Finset.mul_sum]

/-- The list-independent compact scalar pairing is an actual
pointwise Cauchy--Schwarz estimate on the finite profiles. -/
theorem actualSampling_scalar_pair_sum {ι τ:Type*}
    (μ:Measure V)[IsFiniteMeasure μ](I:Finset ι)(J:Finset τ)
    (χ:ι→V→ℝ)(f:V→ℝ)(φ:τ→ℝ→ℝ)(a:ι→τ→V→ℝ)
    {C b A:ℝ}(hC:0≤C)(hb:0≤b)
    (hχ:∀i∈I,Integrable (χ i) μ)
    (hχ0:∀i∈I,∀ᵐ x∂μ,0≤χ i x)
    (hΦ:∀u,∑m∈J,φ m u^2≤1)
    (hA:∑i∈I,∫x,χ i x∂μ≤A)
    (hList:∀i∈I,∀ᵐ x∂μ,Real.sqrt (∑m∈J,(a i m x)^2)≤C*b)
    (hI:∀i∈I,∀m∈J,Integrable (fun x=>χ i x*φ m (f x)*a i m x) μ):
    |∑i∈I,∑m∈J,∫x,χ i x*φ m (f x)*a i m x∂μ|≤C*b*A:=by
  have hOne(i:ι)(hi:i∈I):
      |∑m∈J,∫x,χ i x*φ m (f x)*a i m x∂μ|≤C*b*(∫x,χ i x∂μ):=by
    rw [←integral_finsetSum J (fun m hm=>hI i hi m hm),←Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le ((hχ i hi).const_mul (C*b)) ?_).trans_eq
    · rw [integral_const_mul]
    · filter_upwards [hχ0 i hi,hList i hi] with x hx hd
      rw [show (∑m∈J,χ i x*φ m (f x)*a i m x)=χ i x*(∑m∈J,φ m (f x)*a i m x) by
        rw [Finset.mul_sum];apply sum_congr rfl;intro m hm;ring]
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hx]
      have he:|∑m∈J,φ m (f x)*a i m x|≤C*b:=by
        calc
          _≤∑m∈J,|φ m (f x)*a i m x|:=Finset.abs_sum_le_sum_abs _ _
          _=∑m∈J,|φ m (f x)| * |a i m x|:=by simp_rw [abs_mul]
          _≤Real.sqrt (∑m∈J,|φ m (f x)|^2)*Real.sqrt (∑m∈J,|a i m x|^2):=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
          _≤C*b:=by
            simp only [sq_abs]
            have h1:Real.sqrt (∑m∈J,φ m (f x)^2)≤1:=by
              simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hΦ (f x))
            exact ((mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans_eq (one_mul _)).trans hd
      nlinarith only [mul_le_mul_of_nonneg_left he hx]
  calc
    _≤∑i∈I,|∑m∈J,∫x,χ i x*φ m (f x)*a i m x∂μ|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑i∈I,C*b*(∫x,χ i x∂μ):=sum_le_sum fun i hi=>hOne i hi
    _=C*b*(∑i∈I,∫x,χ i x∂μ):=by rw [Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left hA (mul_nonneg hC hb)

end YauGap.Limit
