module
public import YauGap.Limit.ActualSamplingVolumeKernel
public import YauGap.Rotation.ProjectedGradientDistanceMeasurable

@[expose] public noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling YauGap.Normalization
namespace YauGap.Limit
variable {n:ℕ}{M:ℕ→Set (LocalAmbient n)}{hM:∀i,Hypersurface (M i)}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G₀" => orthogonalStabilizer (0:V)
local notation "W" => Measure.real (roundVolume n) univ
local notation "vol" => sphereVolume n

namespace ActualSamplingFixedFamily
set_option maxHeartbeats 3500000
/-- Literal original (6.5) differentiated spatial cutoff volume
error from the actual signed kernel. The leading constant does not
depend on the finite list of scalar profiles. -/
theorem volume_cut_bound (F:ActualSamplingFixedFamily n)(i:ℕ){A:ℝ}(hA:0≤A)
    (hLip:∀r∈F.I i,∀x∈unitSphere n,∀y∈unitSphere n,
      |F.χ i r y-F.χ i r x|≤A/F.r i r*dist y x):
    |F.volumeCut i|≤(2*A*sphericalRadialAreaRatio V n*F.C)*F.b*
      (∑r∈F.I i,∫x,F.χ i r x∂F.Q.area i):=by
  let weight:=sphericalRadialAreaRatio V n
  let μ:=F.Q.area i
  letI:IsFiniteMeasure μ:=F.Q.area_finite i
  letI:IsFiniteMeasure vol:=finite_sphereVolume n
  let K(r:ℤ)(p:V×V):V:=actualSpatialGradientKernel
    (radialCompactGreen n weight (F.b*F.r i r) (shortHaarKernel F.μ F.ν F.w (F.b*F.r i r))) (F.b*F.r i r) p.1 p.2
  let g(r:ℤ):V→V:=(unitSphere n).indicator (gradient (radialExtension (F.χ i r)))
  let φ(m:ℝ)(x:V):ℝ:=F.φ m (F.Q.f i x)
  let ψ(m:ℝ)(x:V):ℝ:=F.φ m ((F.Q.A i).value x)
  let B(r:ℤ)(m:ℝ):ℝ:=∫x,ψ m x*⟪g r x,actualSpatialKernelAction μ (F.χ i r) (φ m) (K r) x⟫_ℝ∂vol
  have hW:0<W:=roundVolume_mass_pos n
  have hWeight:0<weight:=sphericalRadialAreaRatio_pos n
  have hS:∀ᵐ x∂vol,x∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hOne(j:F.Index i):F.Q.σ i*(∫x,F.φ j.2 ((F.Q.A i).value x)*
      ⟪gradient (radialExtension (F.χ i j.1)) x,gradient (radialExtension (F.coefficient i j)) x⟫_ℝ∂vol)=
      -(1/W)*B j.1 j.2:=by
    rw [←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hS,F.volume_coefficient_kernel i j] with x hx h
    change F.Q.σ i*(ψ j.2 x*⟪gradient (radialExtension (F.χ i j.1)) x,
      gradient (radialExtension (F.coefficient i j)) x⟫_ℝ)=
      -(1/W)*(ψ j.2 x*⟪g j.1 x,actualSpatialKernelAction μ (F.χ i j.1) (φ j.2) (K j.1) x⟫_ℝ)
    have hG:g j.1 x=gradient (radialExtension (F.χ i j.1)) x:=indicator_of_mem hx _
    rw [hG]
    calc
      _=ψ j.2 x*⟪gradient (radialExtension (F.χ i j.1)) x,
        F.Q.σ i•gradient (radialExtension (F.coefficient i j)) x⟫_ℝ:=by rw [real_inner_smul_right];ring
      _=_:=by rw [h,real_inner_smul_right];ring
  have he:F.volumeCut i=-(1/W)*(∑r∈F.I i,∑m∈F.J,B r m):=by
    unfold volumeCut
    rw [mul_sum,←F.index_sum i B,mul_sum]
    exact sum_congr rfl fun j _=>hOne j
  rw [he,abs_mul,abs_neg,abs_of_nonneg (one_div_nonneg.mpr hW.le)]
  have hBound(r:ℤ)(hr:r∈F.I i):
      |∑m∈F.J,B r m|≤(2*A/F.r i r)*(W*weight*F.C*(F.b*F.r i r))*(∫x,F.χ i r x∂μ):=by
    have hR:0<F.r i r:=(F.hr i r hr).1
    have ht:0<F.b*F.r i r:=mul_pos F.hb hR
    have K:=F.kernel i r hr
    have hgm:Measurable (g r):=(gradient_measurable_projDist _).indicator (isCompact_unitSphere n).measurableSet
    have hg:∀x,‖g r x‖≤2*A/F.r i r:=by
      intro x
      by_cases hx:x∈unitSphere n
      · rw [show g r x=gradient (radialExtension (F.χ i r)) x from indicator_of_mem hx _]
        exact (actualSpatial_radial_gradient_bound hx (F.χ i r) (div_nonneg hA hR.le) (hLip r hr x hx)).trans_eq (by ring)
      · rw [show g r x=0 from indicator_of_notMem hx _,norm_zero]
        positivity
    have hKm:Measurable (K r):=actualSpatialGradientKernel_measurable _ _
    have hRow:∀ᵐ y∂μ,(∫⁻x,ENNReal.ofReal ‖K r (y,x)‖∂vol)≤ENNReal.ofReal (W*weight*F.C*(F.b*F.r i r)):=by
      filter_upwards [F.Q.area_ae_sphere i] with y hy
      exact actualSpatialGradientKernel_physical_row n ⟨y,mem_sphere_zero_iff_norm.mpr hy⟩ _ ht K.t_pi F.hC K.deriv
    exact actualSpatial_profile_volume_error μ vol F.J (F.χ i r)
      (F.χ_measurable i r hr) (F.χ_range i r hr) φ ψ
      (fun m hm=>((F.φ_smooth m hm).continuous.comp (F.Q.hf i).continuous).measurable)
      (fun m hm=>(F.φ_smooth m hm).continuous.measurable.comp (F.Q.A i).measurable_value)
      (fun x=>F.square_list (F.Q.f i x)) (fun x=>F.square_list ((F.Q.A i).value x))
      (g r) hgm (K r) hKm (div_nonneg (mul_nonneg (by norm_num) hA) hR.le)
      (mul_nonneg (mul_nonneg (mul_nonneg hW.le hWeight.le) F.hC) ht.le) hg hRow
  have hSum:|∑r∈F.I i,∑m∈F.J,B r m|≤
      (2*A*W*weight*F.C*F.b)*(∑r∈F.I i,∫x,F.χ i r x∂μ):=by
    calc
      _≤∑r∈F.I i,|∑m∈F.J,B r m|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑r∈F.I i,(2*A*W*weight*F.C*F.b)*(∫x,F.χ i r x∂μ):=by
        apply sum_le_sum
        intro r hr
        refine (hBound r hr).trans_eq ?_
        have hR:0<F.r i r:=(F.hr i r hr).1
        field_simp [hR.ne']
        <;> ring
      _=_:=(mul_sum _ _ _).symm
  refine (mul_le_mul_of_nonneg_left hSum (one_div_nonneg.mpr hW.le)).trans_eq ?_
  field_simp [hW.ne']
  <;> ring
end ActualSamplingFixedFamily

/-- The selected χ2 bound with leading constant chosen before the
rotation fraction and fixed profile list. -/
theorem actualSamplingFrame_volume_uniform
    {P:SelectedPhysicalData M hM}{hn:2≤n}(T:ActualSelectedSamplingFrame P hn)
    {μ:Measure G₀}{a:S}{ν:Measure (orthogonalStabilizer (a:V))}{w:V}
    (D:ActualSelectedSamplingKernelData T μ ν w):
    ∃C:ℝ,0≤C∧∀ (b:ℝ)(hb:0<b)(hbb:b≤D.b₀)
      (J:Finset ℝ)(φ:ℝ→ℝ→ℝ)
      (hφ:∀m∈J,ContDiff ℝ ∞ (φ m)∧HasCompactSupport (φ m)∧∀u,0≤φ m u)
      (hSq:∀u,∑m∈J,φ m u^2≤1),
      ∀ᶠ i in atTop,|(D.family b hb hbb J φ hφ hSq).volumeCut i|≤C*b:=by
  obtain ⟨A,hA,hMass⟩:=T.F.actualSpatial_family_mass T.Kpos T.δpos T.Bnonneg T.Lcpos
  let C:=2*D.A*sphericalRadialAreaRatio V n*D.C*A
  refine ⟨C,by dsimp [C];exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) D.Apos.le) (sphericalRadialAreaRatio_pos n).le) D.Cpos.le) hA.le,?_⟩
  intro b hb hbb J φ hφ hSq
  let F:=D.family b hb hbb J φ hφ hSq
  filter_upwards [hMass] with i hi
  have h:=F.volume_cut_bound i D.Apos.le (D.lip i)
  refine h.trans ((mul_le_mul_of_nonneg_left hi.1 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) D.Apos.le) (sphericalRadialAreaRatio_pos n).le) D.Cpos.le) hb.le)).trans_eq ?_)
  dsimp [C,F,ActualSelectedSamplingKernelData.family]
  ring
end YauGap.Limit
