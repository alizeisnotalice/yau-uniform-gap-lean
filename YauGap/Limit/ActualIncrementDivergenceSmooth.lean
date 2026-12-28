module
public import YauGap.Limit.ActualIncrementDivergenceColumns
public import YauGap.Rotation.IncrementWeakDivCoordinate
public import YauGap.Hodge.ProductTest

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation

namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

theorem actual_covariant_projected_column_test {φ:V→ℝ}(hφ:ContDiff ℝ ∞ φ)(e:V)
    {q:V}(hq:‖q‖=1):
    covariantDerivative (fun y=>φ y • sphereTangentProjection y e) q=
      -(φ q*⟪q,e⟫_ℝ) • sphereTangentProjection q+
        (innerSL ℝ (roundGradient φ q)).smulRight (sphereTangentProjection q e):=by
  have hq0:q≠0:=by intro h; simp [h] at hq
  have he : radialTangentField (fun y=>φ y • sphereTangentProjection y e)
      =ᶠ[𝓝 q] radialTangentField (fun y=>φ y • e):=by
    filter_upwards [isOpen_compl_singleton.mem_nhds hq0] with y hy
    have hy0:y≠0:=hy
    let r:=radialRetraction y
    have hr:‖r‖=1:=by
      dsimp [r,radialRetraction]
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_pos_iff.mpr hy0).ne']
    have hP:∀v:V,roundProjection r v=sphereTangentProjection r v:=by
      intro v
      rw [roundProjection,sphereTangentProjection_apply,real_inner_comm r v]
    have hPP:sphereTangentProjection r (sphereTangentProjection r e)=sphereTangentProjection r e:=by
      nth_rw 1 [sphereTangentProjection_apply]
      rw [show ⟪r,sphereTangentProjection r e⟫_ℝ=0 from
        (real_inner_comm _ _).trans (inner_sphereTangentProjection_position hr _),zero_smul,sub_zero]
    change roundProjection r (φ r • sphereTangentProjection r e)=roundProjection r (φ r • e)
    rw [hP,hP,map_smul,map_smul,hPP]
  have hEqual:covariantDerivative (fun y=>φ y • sphereTangentProjection y e) q=
      covariantDerivative (fun y=>φ y • e) q:=by
    unfold covariantDerivative;rw [he.fderiv_eq]
  rw [hEqual,covariantDerivative_smul hq (hφ.differentiable (by simp) q)
    (contDiffAt_const (c:=e)),increment_covariant_const hq e,
    smul_smul,poissonTensor_constant_tangent q e hq]
  congr 1
  ring

theorem actual_projected_column_pair (A:B)(q e w:V)(t:ℝ)(hRad:A q=0)
    (hTan:⟪A w,q⟫_ℝ=0)(hSymm:⟪A w,e⟫_ℝ=⟪A e,w⟫_ℝ):
    ⟪covariantCoordinates A,covariantCoordinates (-(t*⟪q,e⟫_ℝ) • sphereTangentProjection q+
        (innerSL ℝ w).smulRight (sphereTangentProjection q e))⟫_ℝ=
      ⟪A e,w⟫_ℝ-t*⟪q,e⟫_ℝ*traceCLM n A:=by
  rw [←covariantCoordinatesCLM_apply (-(t*⟪q,e⟫_ℝ) • sphereTangentProjection q+
        (innerSL ℝ w).smulRight (sphereTangentProjection q e)),map_add,map_smul,
    inner_add_right,real_inner_smul_right]
  simp only [covariantCoordinatesCLM_apply]
  rw [actualTensor_trace_projection_pair A q hRad,actualTensor_pair_rankOne_general,
    sphereTangentProjection_apply,inner_sub_right,real_inner_smul_right,hTan,mul_zero,sub_zero,hSymm]
  ring

set_option maxHeartbeats 2000000 in
/-- The ambient column divergence of a genuine smooth compensated
Poisson profile. Constant compensation is retained through the actual
tensor trace. -/
theorem actual_smooth_poisson_column_weak
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {d:ℝ}(F:ActualSmoothPoissonCharge M c d)
    {φ:V→ℝ}(hφ:ContDiff ℝ ∞ φ)(e:V):
    (∫x:S,⟪poissonTensorField M c F.f x e,roundGradient φ x⟫_ℝ∂ρ)=
      (∫x:S,φ x*(⟪(x:V),e⟫_ℝ*traceCLM n (poissonTensorField M c F.f x)-
        (n:ℝ)*⟪poissonVectorField M c F.f x,e⟫_ℝ)∂ρ)+
      ∫x:S,φ x*⟪physicalSurfaceGradient M F.b x,e⟫_ℝ∂sphericalSurfaceMeasure M:=by
  let Y(q:V):V:=φ q • sphereTangentProjection q e
  have hY:ContDiff ℝ ∞ Y:=hφ.smul (sphereTangentProjection_smooth.clm_apply contDiff_const)
  have hYt(q:V)(hq:‖q‖=1):⟪q,Y q⟫_ℝ=0:=by
    change ⟪q,φ q • sphereTangentProjection q e⟫_ℝ=0
    rw [real_inner_smul_right,show ⟪q,sphereTangentProjection q e⟫_ℝ=0 from (real_inner_comm _ _).trans (inner_sphereTangentProjection_position hq _),mul_zero]
  have hWeak:=normalized_poisson_weak_divergence hM hc F.hf F.radial F.laplace F.ha F.hb F.trace F.charge hY hYt
  let T(x:S):B:=poissonTensorField M c F.f x
  let p(x:S):V:=poissonVectorField M c F.f x
  let J(x:S):V:=physicalSurfaceGradient M F.b x
  let A(x:S):ℝ:=⟪T x e,roundGradient φ x⟫_ℝ
  let K(x:S):ℝ:=φ x*⟪(x:V),e⟫_ℝ*traceCLM n (T x)
  let Q(x:S):ℝ:=φ x*⟪p x,e⟫_ℝ
  let Z(x:S):ℝ:=φ x*⟪J x,e⟫_ℝ
  have hPair(x:S):⟪covariantCoordinates (T x),covariantCoordinates (covariantDerivative Y x)⟫_ℝ=A x-K x:=by
    have hq:=mem_sphere_zero_iff_norm.mp x.property
    have h:=actual_covariant_projected_column_test hφ e hq
    change covariantDerivative Y x=_ at h
    rw [h]
    have ht:⟪T x (roundGradient φ x),(x:V)⟫_ℝ=0:=poissonTensorField_range_tangent F.f x _
    have hs:⟪T x (roundGradient φ x),e⟫_ℝ=⟪T x e,roundGradient φ x⟫_ℝ:=by
      classical
      unfold T poissonTensorField glueSphereRegions Set.piecewise
      have hCl:∀s:Bool,(x:V)∈closure (region M c s)→
          ⟪covariantDerivative (gradient (F.f s)) x (roundGradient φ x),e⟫_ℝ=
            ⟪covariantDerivative (gradient (F.f s)) x e,roundGradient φ x⟫_ℝ:=by
        intro s hs
        exact (real_inner_comm _ _).trans ((covariantDerivative_gradient_symm ((F.hf s _ hs).of_le (by simp)) hq e (roundGradient φ x)).trans (real_inner_comm _ _))
      split
      · rename_i hs; exact hCl false (subset_closure hs)
      · rename_i hs
        by_cases hm:(x:V)∈M
        · exact hCl true (by rw [hc.region_closure hM true];exact Or.inr hm)
        · have hU:(x:V)∈region M c false∪region M c true:=by rw [region_union];exact ⟨x.property,hm⟩
          exact hCl true (subset_closure (hU.resolve_left hs))
    exact actual_projected_column_pair (T x) x e (roundGradient φ x) (φ x)
      (poissonTensorField_radial_zero F.f x) ht hs
  have hP(x:S):⟪p x,Y x⟫_ℝ=Q x:=by
    change ⟪p x,φ x • sphereTangentProjection x e⟫_ℝ=_
    rw [real_inner_smul_right,sphereTangentProjection_apply,inner_sub_right,real_inner_smul_right]
    have ht:⟪p x,(x:V)⟫_ℝ=0:=by
      unfold p poissonVectorField glueSphereRegions Set.piecewise
      split <;> exact (real_inner_comm _ _).trans (inner_radialTangentField_position _ _)
    rw [ht,mul_zero,sub_zero]
  have hJ(x:S):⟪J x,Y x⟫_ℝ=Z x:=by
    change ⟪J x,φ x • sphereTangentProjection x e⟫_ℝ=_
    rw [real_inner_smul_right,sphereTangentProjection_apply,inner_sub_right,real_inner_smul_right]
    have ht:⟪J x,(x:V)⟫_ℝ=0:=(real_inner_comm _ _).trans (physicalSurfaceGradient_tangent hM F.hb x)
    rw [ht,mul_zero,sub_zero]
  change (∫x:S,⟪covariantCoordinates (T x),covariantCoordinates (covariantDerivative Y x)⟫_ℝ∂ρ)+
    (n:ℝ)*(∫x:S,⟪p x,Y x⟫_ℝ∂ρ)=∫x:S,⟪J x,Y x⟫_ℝ∂sphericalSurfaceMeasure M at hWeak
  simp_rw [hPair,hP,hJ] at hWeak
  obtain ⟨hp,hT,C,hC,hBound⟩:=physical_poisson_chamber_bounds hM hc F.hf
  have hTm:(∀x:S,‖T x‖≤C):=fun x=>(hBound x).2
  have hpM:(∀x:S,‖p x‖≤C):=fun x=>(hBound x).1
  obtain ⟨P,hP0,hPB⟩:=continuous_sphere_bounded (hφ.continuous.comp continuous_subtypeVal:
    Continuous (fun x:S=>φ x))
  obtain ⟨L,hL,hLB⟩:=continuous_sphere_bounded ((continuous_roundGradient (hφ.of_le (by simp))).comp continuous_subtypeVal:
    Continuous (fun x:S=>roundGradient φ x))
  have hTi:Integrable A ρ:=by
    apply Integrable.of_bound (((ContinuousLinearMap.apply ℝ V e).continuous.measurable.comp hT).inner
      ((continuous_roundGradient (hφ.of_le (by simp))).comp continuous_subtypeVal).measurable).aestronglyMeasurable (C*‖e‖*L)
    refine ae_of_all _ fun x=>?_
    change ‖⟪T x e,roundGradient φ x⟫_ℝ‖≤_
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
      ((T x).le_opNorm e |>.trans (mul_le_mul_of_nonneg_right (hTm x) (norm_nonneg _)))
      (hLB x) (norm_nonneg _) (by positivity))
  have hKi:Integrable K ρ:=by
    apply Integrable.of_bound ((hφ.continuous.measurable.comp measurable_subtypeVal).mul
      ((continuous_subtypeVal.inner continuous_const).measurable) |>.mul ((traceCLM n).continuous.measurable.comp hT)).aestronglyMeasurable
      (P*‖e‖*(‖traceCLM n‖*C))
    refine ae_of_all _ fun x=>?_
    change ‖φ x*⟪(x:V),e⟫_ℝ*traceCLM n (T x)‖≤_
    have hq:=mem_sphere_zero_iff_norm.mp x.property
    have hI:=abs_real_inner_le_norm (x:V) e
    rw [hq,one_mul] at hI
    simp only [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul (hPB x) hI (abs_nonneg _) hP0)
      (((traceCLM n).le_opNorm (T x)).trans (mul_le_mul_of_nonneg_left (hTm x) (norm_nonneg _)))
      (abs_nonneg _) (by positivity)
  have hQi:Integrable Q ρ:=by
    apply Integrable.of_bound ((hφ.continuous.measurable.comp measurable_subtypeVal).mul
      (hp.inner measurable_const)).aestronglyMeasurable (P*(C*‖e‖))
    refine ae_of_all _ fun x=>?_
    change ‖φ x*⟪p x,e⟫_ℝ‖≤_
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul (hPB x) ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hpM x) (norm_nonneg _))) (abs_nonneg _) hP0
  rw [integral_sub hTi hKi] at hWeak
  have he : (∫x:S,φ x*(⟪(x:V),e⟫_ℝ*traceCLM n (T x)-(n:ℝ)*⟪p x,e⟫_ℝ)∂ρ)=
      (∫x:S,K x∂ρ)-(n:ℝ)*(∫x:S,Q x∂ρ):=by
    have he : (fun x:S=>φ x*(⟪(x:V),e⟫_ℝ*traceCLM n (T x)-(n:ℝ)*⟪p x,e⟫_ℝ)) =
        (fun x=>K x-(n:ℝ)*Q x):=by funext x;dsimp [K,Q];ring
    rw [he,integral_sub hKi (hQi.const_mul _),integral_const_mul]
  change (∫x:S,A x∂ρ)= (∫x:S,φ x*(⟪(x:V),e⟫_ℝ*traceCLM n (T x)-(n:ℝ)*⟪p x,e⟫_ℝ)∂ρ)+∫x:S,Z x∂sphericalSurfaceMeasure M
  rw [he]; linarith

end YauGap.Limit
