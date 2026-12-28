module
public import YauGap.Limit.ActualSamplingFamilyIdentities

@[expose] public noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling
namespace YauGap.Limit
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "vol" => sphereVolume n
local notation "W" => Measure.real (roundVolume n) univ

namespace ActualSamplingFixedFamily
set_option maxHeartbeats 2000000

/-- True total square-list source mass, uniformly in the number
of value profiles. -/
theorem charge_square_mass (F:ActualSamplingFixedFamily n)(i:ℕ):
    (∑j:F.Index i,∫x,(F.charge i j x)^2∂F.Q.area i)≤
      ∑j∈F.I i,∫x,F.χ i j x∂F.Q.area i:=by
  let μ:=F.Q.area i
  letI:IsFiniteMeasure μ:=F.Q.area_finite i
  have he:=F.index_sum i (fun r m=>∫x,(F.χ i r x*F.φ m (F.Q.f i x))^2∂μ)
  change (∑j:F.Index i,∫x,(F.χ i j.1 x*F.φ j.2 (F.Q.f i x))^2∂μ)≤_
  rw [he]
  apply sum_le_sum
  intro r hr
  let R:↥(F.I i):=⟨r,hr⟩
  have hI(m:ℝ)(hm:m∈F.J):Integrable (fun x=>(F.χ i r x*F.φ m (F.Q.f i x))^2) μ:=by
    let j:F.Index i:=(R,⟨m,hm⟩)
    apply Integrable.of_bound ((F.charge_measurable i j).pow_const 2).aestronglyMeasurable 1
    apply ae_of_all
    intro x
    change ‖(F.charge i j x)^2‖≤1
    rw [norm_pow,Real.norm_of_nonneg (F.charge_range i j x).1]
    exact pow_le_one₀ (F.charge_range i j x).1 (F.charge_range i j x).2
  have hχI:Integrable (F.χ i r) μ:=Integrable.of_bound
    (F.χ_measurable i r hr).aestronglyMeasurable 1
    (ae_of_all _ fun x=>by rw [Real.norm_of_nonneg (F.χ_range i r hr x).1];exact (F.χ_range i r hr x).2)
  -- use a typed subtype sum before exchanging the integral
  rw [←integral_finsetSum _ hI]
  apply integral_mono_ae (integrable_finsetSum _ hI) hχI
  apply ae_of_all
  intro x
  change (∑m∈F.J,(F.χ i r x*F.φ m (F.Q.f i x))^2)≤F.χ i r x
  simp_rw [mul_pow]
  rw [←mul_sum]
  have hχ:=F.χ_range i r hr x
  refine (mul_le_mul_of_nonneg_left (F.square_list (F.Q.f i x)) (sq_nonneg _)).trans ?_
  rw [mul_one]
  nlinarith only [mul_le_mul_of_nonneg_left hχ.2 hχ.1]

/-- Actual normalized removed mean bound for the finite family.
The normalization by σ is cancelled by the actual trace-scale
physical support mass. -/
theorem exists_mean_bound_constant (dim:ℕ):
    ∃C₀:ℝ,0<C₀∧∀(F:ActualSamplingFixedFamily dim)(i:ℕ){D A:ℝ}
      (hD:0≤D)(hA:0≤A)
      (hR:∀r∈F.I i,F.r i r≤1/8)
      (P:ℤ→Set (LocalAmbient dim))
      (hP:∀r∈F.I i,MeasurableSet (P r)∧P r⊆unitSphere dim)
      (hGrowth:∀r∈F.I i,∀q∈P r,∀s,0<s→s≤6*F.r i r→
        F.Q.area i (ball q s)≤ENNReal.ofReal ((D*F.Q.σ i/F.r i r)*s^dim))
      (hSupp:∀r∈F.I i,∀ᵐ x∂F.Q.area i,x∉P r→F.χ i r x=0)
      (hMass:∑r∈F.I i,∫x,F.χ i r x∂F.Q.area i≤A),
      F.meanBound i≤(dim:ℝ)*F.C/(Measure.real (roundVolume dim) univ)*C₀*D*A*F.b^2:=by
  obtain ⟨C₀,hC₀,hComp⟩:=actualSampling_removed_mean_sum dim
  refine ⟨C₀,hC₀,?_⟩
  intro F i D A hD hA hR P hP hGrowth hSupp hMass
  let μ:=F.Q.area i
  letI:IsFiniteMeasure μ:=F.Q.area_finite i
  let G(r:ℤ)(m:ℝ)(x:LocalAmbient dim):ℝ:=F.χ i r x*F.φ m (F.Q.f i x)
  have hG(r:ℤ)(hr:r∈F.I i)(m:ℝ)(hm:m∈F.J):MemLp (G r m) 2 μ:=by
    let j:F.Index i:=(⟨r,hr⟩,⟨m,hm⟩)
    exact (memLp_const (1:ℝ)).mono' (F.charge_measurable i j).aestronglyMeasurable
      (ae_of_all _ fun x=>by change ‖F.charge i j x‖≤1;rw [Real.norm_of_nonneg (F.charge_range i j x).1];exact (F.charge_range i j x).2)
  have hS(r:ℤ)(hr:r∈F.I i)(m:ℝ)(hm:m∈F.J):∀ᵐ x∂μ,x∉P r→G r m x=0:=by
    filter_upwards [hSupp r hr] with x hx
    intro he
    dsimp [G]
    rw [hx he,zero_mul]
  have h:=hComp μ (F.I i) F.J P (F.r i) (F.Q.hσ i) hD F.hb.le hP
    (fun r hr=>⟨(F.hr i r hr).1,hR r hr⟩) hGrowth G hG hS
  have hSq:(∑r∈F.I i,∑m∈F.J,∫x,(G r m x)^2∂μ)≤A:=by
    have hE:(∑j:F.Index i,∫x,(F.charge i j x)^2∂μ)=
        ∑r∈F.I i,∑m∈F.J,∫x,(G r m x)^2∂μ:=by
      exact F.index_sum i (fun r m=>∫x,(G r m x)^2∂μ)
    rw [←hE]
    exact (F.charge_square_mass i).trans hMass
  have hW:0<(Measure.real (roundVolume dim) univ):=roundVolume_mass_pos dim
  have hσ:0<F.Q.σ i:=F.Q.hσ i
  let A₀:ℝ:=(dim:ℝ)*F.C/((Measure.real (roundVolume dim) univ)*F.Q.σ i)
  have hA₀:0≤A₀:=by dsimp [A₀]; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) F.hC) (mul_nonneg hW.le hσ.le)
  have he:F.meanBound i=A₀*(∑r∈F.I i,∑m∈F.J,(F.b*F.r i r)^2*(∫x,|G r m x|∂μ)^2):=by
    have he:=F.index_sum i (fun r m=>A₀*(F.b*F.r i r)^2*(∫x,|G r m x|∂μ)^2)
    change (∑j:F.Index i,A₀*(F.b*F.r i j.1)^2*(∫x,|G j.1 j.2 x|∂μ)^2)=_
    rw [he]
    simp_rw [Finset.mul_sum,mul_assoc]
  rw [he]
  refine (mul_le_mul_of_nonneg_left h hA₀).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSq (by positivity)) hA₀).trans_eq ?_
  dsimp [A₀]
  field_simp
  <;> ring

end ActualSamplingFixedFamily
end YauGap.Limit

namespace YauGap.Limit.ActualSamplingFixedFamily
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped ENNReal InnerProductSpace Topology BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Only active radius/profile pairs are used; this total extension
is equivalent to the literal coefficient on the two finite sets. -/
def coefficientAt (F:ActualSamplingFixedFamily n)(i:ℕ)(r:ℤ)(m:ℝ):V→ℝ:=
  if h:r∈F.I i∧m∈F.J then F.coefficient i (⟨r,h.1⟩,⟨m,h.2⟩) else 0

theorem coefficientAt_eq (F:ActualSamplingFixedFamily n)(i:ℕ)(r:↥(F.I i))(m:↥F.J):
    F.coefficientAt i r.val m.val=F.coefficient i (r,m):=by
  unfold coefficientAt
  rw [dif_pos ⟨r.property,m.property⟩]

/-- Actual scalar term, using exactly the physical coefficient list
bound supplied by the Green kernel row estimate. -/
theorem scalar_pair_bound (F:ActualSamplingFixedFamily n)(i:ℕ)
    {A D:ℝ}(hD:0≤D)
    (hMass:∑r∈F.I i,∫x,F.χ i r x∂F.Q.area i≤A)
    (hList:∀r∈F.I i,∀ᵐ x∂F.Q.area i,Real.sqrt (∑m∈F.J,(F.coefficientAt i r m x)^2)≤D*F.b):
    |F.scalarPair i|≤D*F.b*A:=by
  let μ:=F.Q.area i
  letI:IsFiniteMeasure μ:=F.Q.area_finite i
  have hI(r:ℤ)(hr:r∈F.I i)(m:ℝ)(hm:m∈F.J):
      Integrable (fun x=>F.χ i r x*F.φ m (F.Q.f i x)*F.coefficientAt i r m x) μ:=by
    let j:F.Index i:=(⟨r,hr⟩,⟨m,hm⟩)
    have he:F.coefficientAt i r m=F.coefficient i j:=F.coefficientAt_eq i j.1 j.2
    rw [he]
    have hA:MemLp (F.coefficient i j) 2 μ:=
      (actualProduct_weak_value_memLp (F.Q.hM i) (F.data i j).toActualProductWeakCoefficientData).smul_measure ENNReal.ofReal_ne_top
    exact (hA.integrable (by norm_num)).bdd_mul (F.charge_measurable i j).aestronglyMeasurable
      (ae_of_all _ fun x=>by change ‖F.charge i j x‖≤1;rw[Real.norm_of_nonneg (F.charge_range i j x).1];exact (F.charge_range i j x).2)
  have hChi(r:ℤ)(hr:r∈F.I i):Integrable (F.χ i r) μ:=Integrable.of_bound
    (F.χ_measurable i r hr).aestronglyMeasurable 1 (ae_of_all _ fun x=>by
      rw [Real.norm_of_nonneg (F.χ_range i r hr x).1];exact (F.χ_range i r hr x).2)
  have he:F.scalarPair i=∑r∈F.I i,∑m∈F.J,∫x,F.χ i r x*F.φ m (F.Q.f i x)*F.coefficientAt i r m x∂μ:=by
    rw [←F.index_sum i (fun r m=>∫x,F.χ i r x*F.φ m (F.Q.f i x)*F.coefficientAt i r m x∂μ)]
    unfold scalarPair
    apply sum_congr rfl
    intro j _
    rw [F.coefficientAt_eq i j.1 j.2]
    rfl
  rw [he]
  exact actualSampling_scalar_pair_sum μ (F.I i) F.J (F.χ i) (F.Q.f i) F.φ
    (F.coefficientAt i) hD F.hb.le hChi
    (fun r hr=>ae_of_all _ fun x=>(F.χ_range i r hr x).1) F.square_list hMass hList hI

end YauGap.Limit.ActualSamplingFixedFamily
