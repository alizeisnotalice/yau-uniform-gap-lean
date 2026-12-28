module
public import YauGap.Limit.ActualSamplingPairSum

@[expose] public noncomputable section
open Finset MeasureTheory Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling
namespace YauGap.Limit
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Exact unrotated mixed list, using the genuine common trace w. -/
def actualProfileSamplingUnrotated (Q:PhysicalNormalSequence n)
    (I:ℕ→Finset ℤ)(χ:ℕ→ℤ→V→ℝ)(J:Finset ℝ)(φ:ℝ→ℝ→ℝ)(i:ℕ):ℝ:=
  ∑j∈I i,∑m∈J,∫x,(χ i j x*φ m (Q.f i x))*
    (χ i j x*φ m ((Q.A i).value x))∂Q.area i

/-- The unrotated scalar replacement costs only the true trace L²
distance. The constant may depend on this fixed list, as the term
will tend to zero before refining the list. -/
theorem actualSampling_unrotated_fixed {X:Type*}[MeasurableSpace X]
    (μ:Measure X)[IsFiniteMeasure μ]{ι τ:Type*}
    (I:Finset ι)(J:Finset τ)(χ:ι→X→ℝ)(f j:X→ℝ)(φ:τ→ℝ→ℝ)
    (hf:Measurable f)(hj:Measurable j)(hDiff:MemLp (fun x=>j x-f x) 2 μ)
    (hχ:∀r∈I,Measurable (χ r))(hχB:∀r∈I,∀x,0≤χ r x∧χ r x≤1)
    {A N L:ℝ}(hA:0≤A)(hN:0≤N)(hL:0≤L)
    (hMass:∑r∈I,∫x,χ r x∂μ≤A)
    (hOverlap:∀ᵐ x∂μ,∑r∈I,χ r x≤N)
    (hφ:∀m∈J,Continuous (φ m))
    (hφB:∀m∈J,∀u,0≤φ m u∧φ m u≤1)
    (hφLip:∀m∈J,∀v u,|φ m v-φ m u|≤L*|v-u|):
    |(∑r∈I,∑m∈J,∫x,(χ r x*φ m (f x))*(χ r x*φ m (j x))∂μ)-
      (∑r∈I,∑m∈J,∫x,(χ r x*φ m (f x))^2∂μ)|≤
      L*(J.card:ℝ)*Real.sqrt (N*A)*Real.sqrt (∫x,(j x-f x)^2∂μ):=by
  let S(x:X):ℝ:=∑r∈I,χ r x
  have hS0(x:X):0≤S x:=sum_nonneg fun r hr=>(hχB r hr x).1
  have hSm:Measurable S:=Finset.measurable_sum _ hχ
  have hSM:MemLp S 2 μ:=(memLp_const N).mono' hSm.aestronglyMeasurable
    (hOverlap.mono fun x hx=>by rw [Real.norm_of_nonneg (hS0 x)];exact hx)
  have hχI(r:ι)(hr:r∈I):Integrable (χ r) μ:=
    Integrable.of_bound (hχ r hr).aestronglyMeasurable 1 (ae_of_all _ fun x=>by
      rw [Real.norm_of_nonneg (hχB r hr x).1];exact (hχB r hr x).2)
  have hS2:(∫x,(S x)^2∂μ)≤N*A:=by
    calc
      _≤∫x,N*S x∂μ:=integral_mono_ae hSM.integrable_sq ((hSM.integrable (by norm_num)).const_mul _)
        (hOverlap.mono fun x hx=>by change S x^2≤N*S x; rw [pow_two];exact mul_le_mul_of_nonneg_right hx (hS0 x))
      _=N*(∑r∈I,∫x,χ r x∂μ):=by rw [integral_const_mul,←integral_finsetSum _ hχI]
      _≤_:=mul_le_mul_of_nonneg_left hMass hN
  have hG(r:ι)(hr:r∈I)(m:τ)(hm:m∈J):
      Integrable (fun x=>(χ r x*φ m (f x))*(χ r x*φ m (j x))) μ:=by
    apply Integrable.of_bound ((hχ r hr).mul ((hφ m hm).measurable.comp hf) |>.mul
      ((hχ r hr).mul ((hφ m hm).measurable.comp hj))).aestronglyMeasurable 1
    apply ae_of_all
    intro x
    change ‖(χ r x*φ m (f x))*(χ r x*φ m (j x))‖≤1
    rw [norm_mul,norm_mul,norm_mul]
    have hχ' : ‖χ r x‖≤1:=by rw [Real.norm_of_nonneg (hχB r hr x).1];exact (hχB r hr x).2
    have hf':‖φ m (f x)‖≤1:=by rw [Real.norm_of_nonneg (hφB m hm _).1];exact (hφB m hm _).2
    have hj':‖φ m (j x)‖≤1:=by rw [Real.norm_of_nonneg (hφB m hm _).1];exact (hφB m hm _).2
    have hA:‖χ r x‖*‖φ m (f x)‖≤1:=(mul_le_mul hχ' hf' (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    have hB:‖χ r x‖*‖φ m (j x)‖≤1:=(mul_le_mul hχ' hj' (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    exact (mul_le_mul hA hB (by positivity) (by norm_num)).trans_eq (one_mul _)
  have hH(r:ι)(hr:r∈I)(m:τ)(hm:m∈J):
      Integrable (fun x=>(χ r x*φ m (f x))^2) μ:=by
    have hMe:Measurable (fun x=>χ r x*φ m (f x)):=(hχ r hr).mul ((hφ m hm).measurable.comp hf)
    apply Integrable.of_bound (hMe.pow_const 2).aestronglyMeasurable 1
    apply ae_of_all
    intro x
    change ‖(χ r x*φ m (f x))^2‖≤1
    rw [norm_pow,norm_mul]
    have hχ':‖χ r x‖≤1:=by rw [Real.norm_of_nonneg (hχB r hr x).1];exact (hχB r hr x).2
    have hf':‖φ m (f x)‖≤1:=by rw [Real.norm_of_nonneg (hφB m hm _).1];exact (hφB m hm _).2
    exact pow_le_one₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      ((mul_le_mul hχ' hf' (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  have hInt:Integrable (fun x=>S x*|j x-f x|) μ:=hSM.integrable_mul hDiff.abs
  have hPt(x:X)(r:ι)(hr:r∈I)(m:τ)(hm:m∈J):
      |(χ r x*φ m (f x))*(χ r x*φ m (j x))-(χ r x*φ m (f x))^2|
        ≤L*(χ r x*|j x-f x|):=by
    rw [show (χ r x*φ m (f x))*(χ r x*φ m (j x))-(χ r x*φ m (f x))^2=
      χ r x^2*φ m (f x)*(φ m (j x)-φ m (f x)) by ring,abs_mul,abs_mul,
      abs_of_nonneg (sq_nonneg _),abs_of_nonneg (hφB m hm _).1]
    have hχ1:χ r x^2≤χ r x:=by nlinarith only [mul_le_mul_of_nonneg_left (hχB r hr x).2 (hχB r hr x).1]
    have hB:χ r x^2*φ m (f x)≤χ r x:=
      (mul_le_of_le_one_right (sq_nonneg _) (hφB m hm _).2).trans hχ1
    exact (mul_le_mul hB (hφLip m hm _ _) (abs_nonneg _) (hχB r hr x).1).trans_eq (by ring)
  have hSum: |(∑r∈I,∑m∈J,∫x,(χ r x*φ m (f x))*(χ r x*φ m (j x))∂μ)-
      (∑r∈I,∑m∈J,∫x,(χ r x*φ m (f x))^2∂μ)|≤
      L*(J.card:ℝ)*(∫x,S x*|j x-f x|∂μ):=by
    let F(r:ι)(m:τ)(x:X):ℝ:=(χ r x*φ m (f x))*(χ r x*φ m (j x))-(χ r x*φ m (f x))^2
    have hF(r:ι)(hr:r∈I)(m:τ)(hm:m∈J):Integrable (F r m) μ:=(hG r hr m hm).sub (hH r hr m hm)
    have he(r:ι)(hr:r∈I):(∑m∈J,∫x,(χ r x*φ m (f x))*(χ r x*φ m (j x))∂μ)-
      (∑m∈J,∫x,(χ r x*φ m (f x))^2∂μ)=∫x,∑m∈J,F r m x∂μ:=by
      rw [←sum_sub_distrib,integral_finsetSum J (fun m hm=>hF r hr m hm)]
      apply sum_congr rfl
      intro m hm
      exact (integral_sub (hG r hr m hm) (hH r hr m hm)).symm
    rw [←sum_sub_distrib]
    have hEq:(∑r∈I,((∑m∈J,∫x,(χ r x*φ m (f x))*(χ r x*φ m (j x))∂μ)-
      (∑m∈J,∫x,(χ r x*φ m (f x))^2∂μ)))=∫x,∑r∈I,∑m∈J,F r m x∂μ:=by
      rw [integral_finsetSum I (fun r hr=>integrable_finsetSum J (fun m hm=>hF r hr m hm))]
      exact sum_congr rfl he
    rw [hEq]
    rw [←Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le ((hInt.const_mul (L*(J.card:ℝ)))) ?_).trans_eq
    · rw [integral_const_mul]
    · apply ae_of_all
      intro x
      rw [Real.norm_eq_abs]
      change |∑r∈I,∑m∈J,F r m x|≤_
      calc
        _≤∑r∈I,|∑m∈J,F r m x|:=abs_sum_le_sum_abs _ _
        _≤∑r∈I,∑m∈J,L*(χ r x*|j x-f x|):=sum_le_sum fun r hr=>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm=>hPt x r hr m hm)
        _=L*(J.card:ℝ)*(S x*|j x-f x|):=by
          unfold S
          simp only [sum_const, nsmul_eq_mul]
          rw [Finset.sum_mul,Finset.mul_sum]
          apply sum_congr rfl
          intro r hr
          ring
  have hc:=increment_integral_mul_Cauchy hSM hDiff.abs
  have hI0:0≤∫x,S x*|j x-f x|∂μ:=integral_nonneg fun x=>mul_nonneg (hS0 x) (abs_nonneg _)
  have hc':(∫x,S x*|j x-f x|∂μ)≤Real.sqrt (N*A)*Real.sqrt (∫x,(j x-f x)^2∂μ):=by
    change ‖∫x,S x*|j x-f x|∂μ‖≤Real.sqrt (∫x,S x^2∂μ)*Real.sqrt (∫x,|j x-f x|^2∂μ) at hc
    rw [Real.norm_of_nonneg hI0] at hc
    simp only [sq_abs] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hS2) (Real.sqrt_nonneg _))
  exact hSum.trans ((mul_le_mul_of_nonneg_left hc' (by positivity)).trans_eq (by ring))

end YauGap.Limit

namespace YauGap.Limit
open YauGap.Normalization YauGap.Frequency
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The actual unrotated list replacement on the selected sequence.
Both trace functions belong to P and its genuine filtered chamber. -/
theorem actualSampling_unrotated_selected {M:ℕ→Set V}{hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM)(hn:0<n)
    (I:ℕ→Finset ℤ)(χ:ℕ→ℤ→V→ℝ)(J:Finset ℝ)(φ:ℝ→ℝ→ℝ)
    {A N L:ℝ}(hA:0≤A)(hN:0≤N)(hL:0≤L)
    (hχ:∀ᶠ i in atTop,∀r∈I i,Measurable (χ i r)∧∀x,0≤χ i r x∧χ i r x≤1)
    (hMass:∀ᶠ i in atTop,∑r∈I i,∫x,χ i r x∂(P.filtered hn).area i≤A)
    (hOverlap:∀ᶠ i in atTop,∀x∈M (P.k i),∑r∈I i,χ i r x≤N)
    (hφ:∀m∈J,Continuous (φ m))
    (hφB:∀m∈J,∀u,0≤φ m u∧φ m u≤1)
    (hφLip:∀m∈J,∀v u,|φ m v-φ m u|≤L*|v-u|):
    Tendsto (fun i=>actualProfileSamplingUnrotated (P.filtered hn) I χ J φ i-
      actualProfileSamplingLHS (P.filtered hn) I χ J φ i) atTop (𝓝 0):=by
  let Q:=P.filtered hn
  have hBound:∀ᶠ i in atTop,|actualProfileSamplingUnrotated Q I χ J φ i-
      actualProfileSamplingLHS Q I χ J φ i|≤
      L*(J.card:ℝ)*Real.sqrt (N*A)*Real.sqrt (∫x,(Q.a i x-Q.f i x)^2∂Q.area i):=by
    filter_upwards [hχ,hMass,hOverlap] with i hχi hMi hOi
    letI:IsFiniteMeasure (Q.area i):=Q.area_finite i
    have hDiff:MemLp (fun x=>Q.a i x-Q.f i x) 2 (Q.area i):=
      ((memLp_surface (Q.hM i) (Q.ha i).continuous).sub (memLp_surface (Q.hM i) (Q.hf i).continuous)).smul_measure ENNReal.ofReal_ne_top
    have hMμ:∀ᵐ x∂Q.area i,x∈Q.M i:=
      Measure.ae_smul_measure (ae_restrict_mem (Q.hM i).1.measurableSet) _
    have hOi':∀ᵐ x∂Q.area i,∑r∈I i,χ i r x≤N:=hMμ.mono hOi
    have he:=actualSampling_unrotated_fixed (Q.area i) (I i) J (χ i) (Q.f i) (Q.a i) φ
      (Q.hf i).continuous.measurable (Q.ha i).continuous.measurable hDiff
      (fun r hr=>(hχi r hr).1) (fun r hr=>(hχi r hr).2)
      hA hN hL hMi hOi' hφ hφB hφLip
    unfold actualProfileSamplingUnrotated actualProfileSamplingLHS
    have hU(r:ℤ)(hr:r∈I i)(m:ℝ)(hm:m∈J):
        (∫x,(χ i r x*φ m (Q.f i x))*(χ i r x*φ m ((Q.A i).value x))∂Q.area i)=
          ∫x,(χ i r x*φ m (Q.f i x))*(χ i r x*φ m (Q.a i x))∂Q.area i:=by
      apply integral_congr_ae
      filter_upwards [hMμ] with x hx
      rw [(Q.A i).eqOn_value hx]
    have heq:(∑r∈I i,∑m∈J,∫x,(χ i r x*φ m (Q.f i x))*(χ i r x*φ m ((Q.A i).value x))∂Q.area i)=
      ∑r∈I i,∑m∈J,∫x,(χ i r x*φ m (Q.f i x))*(χ i r x*φ m (Q.a i x))∂Q.area i:=
      sum_congr rfl (fun r hr=>sum_congr rfl (fun m hm=>hU r hr m hm))
    rw [heq]
    exact he
  have hT:=((Real.continuous_sqrt.continuousAt.tendsto.comp (actualProduct_selected_difference P hn).1).const_mul
    (L*(J.card:ℝ)*Real.sqrt (N*A)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_
    (by simpa only [Real.sqrt_zero,mul_zero] using hT)
  exact hBound.mono fun i hi=>by simpa only [Real.norm_eq_abs,Function.comp_apply] using hi

end YauGap.Limit
