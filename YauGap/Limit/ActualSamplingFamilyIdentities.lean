module
public import YauGap.Limit.ActualSamplingFixedFamily
public import YauGap.Hodge.ActualProductTestProfileConstants

@[expose] public noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling
namespace YauGap.Limit
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G₀" => orthogonalStabilizer (0:V)
local notation "vol" => sphereVolume n
local notation "W" => Measure.real (roundVolume n) univ

namespace ActualSamplingFixedFamily
set_option maxHeartbeats 3000000
theorem index_sum (F:ActualSamplingFixedFamily n)(i:ℕ)(g:ℤ→ℝ→ℝ):
    (∑j:F.Index i,g j.1 j.2)=∑r∈F.I i,∑m∈F.J,g r m:=by
  rw [Fintype.sum_prod_type]
  have he(r:↥(F.I i)):(∑m:↥F.J,g r m)=∑m∈F.J,g r m:=
    Finset.sum_coe_sort F.J (g r)
  simp_rw [he]
  exact Finset.sum_coe_sort (F.I i) (fun r=>∑m∈F.J,g r m)

theorem trace_decomposition (F:ActualSamplingFixedFamily n) (i:ℕ):
    (∑j:F.Index i,∫x,⟪intrinsicTraceGradient (F.Q.M i) (F.charge i j) x,F.traceDerivative i j x⟫_ℝ∂F.Q.area i)=
      F.traceMain i+F.traceCut i:=
  actualSampling_surface_pair (ι:=F.Index i) (F.Q.hM i) (F.Q.hc i) (F.Q.κ i) (F.Q.hf i) (fun j=>F.χ i j.1)
    (fun j=>F.Kχ i j.1) (fun j=>F.hχ i _ j.1.property) (fun j=>F.φ j.2) (fun j=>F.φ_smooth _ j.2.property)
    (F.coefficient i) (F.traceDerivative i) (F.data i)

theorem weak_decomposition (F:ActualSamplingFixedFamily n) [IsProbabilityMeasure F.μ] (i:ℕ):
    actualProfileSamplingRHS F.Q F.μ F.I F.r F.χ F.J F.φ F.b i-actualProfileSamplingUnrotated F.Q F.I F.χ F.J F.φ i=
      F.volumeMain i+F.volumeCut i:=by
  have hOne(j:F.Index i):F.Q.σ i*(∫x,⟪gradient (radialExtension (F.coefficient i j)) x,
        gradient (radialExtension (F.test i j)) x⟫_ℝ∂vol)=
      (∫x,actualProfileSingleAt F.μ (F.b*F.r i j.1) (F.χ i j.1) (F.Q.A i).value (F.Q.f i) (F.φ j.2) x∂F.Q.area i)-
      (∫x,F.charge i j x*F.test i j x∂F.Q.area i):=by
    obtain ⟨K,hK⟩:=F.charge_lipschitz i j
    obtain ⟨L,hL⟩:=F.test_lipschitz i j
    letI:=F.shortLaw i j
    have he:=actualSamplingCompact_test (F.Q.hM i) (F.Q.hc i) F.hn hK hL
      (F.charge_measurable i j) (F.test_measurable i j)
      (D:=1) (E:=1)
      (fun x _=>by rw [Real.norm_of_nonneg (F.charge_range i j x).1];exact (F.charge_range i j x).2)
      (fun x _=>by rw [Real.norm_of_nonneg (F.test_range i j x).1];exact (F.test_range i j x).2)
      (F.kernel i _ j.1.property) (mul_pos F.hb (F.hr i _ j.1.property).1)
      F.hC (F.Q.hκ i) (F.Q.hσ i)
    exact he
  have hSum:(∑j:F.Index i,F.Q.σ i*(∫x,⟪gradient (radialExtension (F.coefficient i j)) x,
        gradient (radialExtension (F.test i j)) x⟫_ℝ∂vol))=
      ∑j:F.Index i,((∫x,actualProfileSingleAt F.μ (F.b*F.r i j.1) (F.χ i j.1) (F.Q.A i).value (F.Q.f i) (F.φ j.2) x∂F.Q.area i)-
      (∫x,F.charge i j x*F.test i j x∂F.Q.area i)):=sum_congr rfl (fun j _=>hOne j)
  rw [←mul_sum,sum_sub_distrib] at hSum
  have hV:=actualSampling_volume_pair (F.Q.hM i) (F.Q.hc i) (F.Q.A i) (fun j:F.Index i=>F.χ i j.1)
    (fun j=>F.Kχ i j.1) (fun j=>F.hχ i _ j.1.property) (fun j=>F.φ j.2)
    (fun j=>F.φ_smooth _ j.2.property) (F.coefficient i) (fun j=>(F.data i j).toActualProductWeakCoefficientData)
  change (∑j:F.Index i,∫x,⟪gradient (radialExtension (F.coefficient i j)) x,
    gradient (radialExtension (F.test i j)) x⟫_ℝ∂vol)=_ at hV
  rw [hV,mul_add] at hSum
  change F.volumeMain i+F.volumeCut i=_ at hSum
  rw [hSum]
  unfold actualProfileSamplingRHS actualProfileSamplingUnrotated
  have hA:=F.index_sum i (fun r m=>∫x,actualProfileSingleAt F.μ (F.b*F.r i r) (F.χ i r)
    (F.Q.A i).value (F.Q.f i) (F.φ m) x∂F.Q.area i)
  have hB:=F.index_sum i (fun r m=>∫x,(F.χ i r x*F.φ m (F.Q.f i x))*
    (F.χ i r x*F.φ m ((F.Q.A i).value x))∂F.Q.area i)
  change _-_=(∑j:F.Index i,∫x,actualProfileSingleAt F.μ (F.b*F.r i j.1) (F.χ i j.1)
      (F.Q.A i).value (F.Q.f i) (F.φ j.2) x∂F.Q.area i)-
      ∑j:F.Index i,∫x,(F.χ i j.1 x*F.φ j.2 (F.Q.f i x))*
        (F.χ i j.1 x*F.φ j.2 ((F.Q.A i).value x))∂F.Q.area i
  rw [hA,hB]

theorem angular_sum (F:ActualSamplingFixedFamily n) [IsProbabilityMeasure F.μ][IsHaarMeasure F.μ][IsMulRightInvariant F.μ]
    [IsProbabilityMeasure F.ν][IsHaarMeasure F.ν][IsMulLeftInvariant F.ν](i:ℕ):
    0≤(1/2:ℝ)*(∑j:F.Index i,F.increment i j)+2*(F.traceMain i+F.traceCut i)-
      (n:ℝ)*F.scalarPair i+F.meanBound i:=by
  have hOne(j:F.Index i):0≤(1/2:ℝ)*F.increment i j+
      2*(∫x,⟪intrinsicTraceGradient (F.Q.M i) (F.charge i j) x,F.traceDerivative i j x⟫_ℝ∂F.Q.area i)-
      (n:ℝ)*(∫x,F.charge i j x*F.coefficient i j x∂F.Q.area i)+
      (n:ℝ)*F.C/(W*F.Q.σ i)*(F.b*F.r i j.1)^2*(∫x,|F.charge i j x|∂F.Q.area i)^2:=by
    letI:=F.shortLaw i j
    exact actualSampling_angular_one (F.Q.hM i) (F.Q.hc i) F.hn
      (Classical.choose_spec (F.charge_lipschitz i j)) (F.charge_measurable i j)
      (fun x _=>F.charge_range i j x) F.hw F.haw (F.kernel i _ j.1.property)
      (mul_pos F.hb (F.hr i _ j.1.property).1) (F.hr i _ j.1.property).2 F.hC (F.Q.hκ i) (F.Q.hσ i)
  have h:=sum_nonneg (s:=univ) (fun j (_:j∈(univ:Finset (F.Index i)))=>hOne j)
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,
    F.trace_decomposition] at h
  exact h

end ActualSamplingFixedFamily
end YauGap.Limit
