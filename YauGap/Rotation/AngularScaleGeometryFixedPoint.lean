module
public import YauGap.Rotation.AngularScaleGeometryLower
public import YauGap.Rotation.ProjectedGradientRegularAngle
public import YauGap.Rotation.SurfaceDivergenceNormal

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge
set_option maxHeartbeats 4000000

theorem angularScale_unit_sine_le_diff {F:Type*}[NormedAddCommGroup F][InnerProductSpace ℝ F]
    {u v:F} (hu:‖u‖=1) (hv:‖v‖=1) :
    1-⟪u,v⟫_ℝ^2≤‖u-v‖^2 := by
  rw [norm_sub_sq_real,hu,hv]
  nlinarith [sq_nonneg (1-⟪u,v⟫_ℝ)]

/-- For fixed Lipschitz normal data the actual joint Haar density gains
t² from the normal angle. Constants depend on the fixed normal Lipschitz
bound; no sequence-uniform curvature bound is introduced. -/
theorem angularScale_joint_fixed_upper (n:ℕ) (hn:2≤n) :
    ∃ δ C:ℝ,0<δ∧0<C∧∀ (a:RoundSphere n) (w:LocalAmbient n),‖w‖=1→⟪(a:LocalAmbient n),w⟫_ℝ=0→
    ∀ {μ:Measure (orthogonalStabilizer (0:LocalAmbient n))}[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {ν:Measure (orthogonalStabilizer (a:LocalAmbient n))}[IsHaarMeasure ν][IsProbabilityMeasure ν]
    {t:ℝ},0<t→t<δ→MeasurableSet (shortRotationBall (LocalAmbient n) t)→
    ∀ (y x:RoundSphere n) (u z:LocalAmbient n) (L:ℝ),0≤L→
      ‖u‖=1→‖z‖=1→⟪y.val,z⟫_ℝ=0→‖u-z‖≤L*dist y.val x.val→
      jointAngularReceiver μ ν w t y x u z≤
        if sphericalRotationDistance y x<t then C*((L+2)^2+1)*t^2/t^(n+1) else 0 := by
  obtain ⟨δ,cK,CK,cA,CA,hδ,hcK,hCK,hcA,hCA,hComp⟩:=sphericalShortHaarKernel_comparison n hn
  refine ⟨min δ 1,CK*CA,lt_min hδ zero_lt_one,mul_pos hCK hCA,?_⟩
  intro a w hw haw μ _ _ ν _ _ t ht htδ hBall y x u z L hL hu hz hyz hDiff
  let l:=sphericalRotationDistance y x
  obtain ⟨v,hv,hyv⟩:=exists_referenceSphericalTangent n (EuclideanSpace.basisFun (Fin (n+2)) ℝ) y
  let νy:=compactHaarProbability (orthogonalStabilizer (y:LocalAmbient n))
  rw [jointAngularReceiver_eq (μ:=μ) hw haw y x hv hyv (νy:=νy) hBall u z,sphericalAngularReceiver_eq_product]
  let K:=sphericalShortHaarKernel μ νy v t x
  let A:=sphericalShortHaarAngle νy v t x u z
  have hCmp:=hComp (EuclideanSpace.basisFun (Fin (n+2)) ℝ) y x hv hyv (μ:=μ) (ν:=νy) ht
    (htδ.trans_le (min_le_left _ _))
  have hK:0≤K:=div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  by_cases hl:l<t
  · rw [if_pos hl]
    have ht1:t≤1:=htδ.le.trans (min_le_right _ _)
    have hl1:l<1:=hl.trans_le ht1
    have hD:=projectedRegular_chord_le_rotationDistance y x
    have hErr:‖directSphereTransport (y:LocalAmbient n) (x:LocalAmbient n) z-z‖≤2*l:=by
      have h:=projectedRegular_transport_error (mem_sphere_zero_iff_norm.mp y.property)
        (mem_sphere_zero_iff_norm.mp x.property) hyz (hD.trans hl1.le)
      rw [hz,mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left hD (by norm_num))
    have hT:‖directSphereTransport (y:LocalAmbient n) (x:LocalAmbient n) z‖=1:=(directSphereTransport_norm y x hyz).trans hz
    have hDiff':‖u-directSphereTransport (y:LocalAmbient n) (x:LocalAmbient n) z‖≤(L+2)*t:=by
      rw [show u-directSphereTransport (y:LocalAmbient n) (x:LocalAmbient n) z=(u-z)-(directSphereTransport (y:LocalAmbient n) (x:LocalAmbient n) z-z) by abel]
      refine (norm_sub_le _ _).trans ?_
      have h1:=hDiff.trans (mul_le_mul_of_nonneg_left hD hL)
      nlinarith [mul_le_mul_of_nonneg_left hl.le hL]
    have hTheta:1-⟪u,directSphereTransport (y:LocalAmbient n) (x:LocalAmbient n) z⟫_ℝ^2≤(L+2)^2*t^2:=
      (angularScale_unit_sine_le_diff hu hT).trans (by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hDiff' 2)
    have hVor:directSphereTransport (y:LocalAmbient n) (x:LocalAmbient n) z=
      planarTransport (y:LocalAmbient n) (sphericalPlaneDirection y v x) z l:=
      directSphereTransport_eq_planar y x hv hyv hyz (hl1.trans (by linarith [Real.pi_gt_three]))
    have hA:= (hCmp.2.2 hl u z hu hz hyz).2
    change A≤CA*(1-⟪u,planarTransport (y:LocalAmbient n) (sphericalPlaneDirection y v x) z l⟫_ℝ^2+
      t^2*(1-l/t)) at hA
    rw [←hVor] at hA
    have hA':A≤CA*(((L+2)^2+1)*t^2):=by
      refine hA.trans (mul_le_mul_of_nonneg_left ?_ hCA.le)
      have hNN:0≤l/t:=div_nonneg (Real.arccos_nonneg _) ht.le
      nlinarith [mul_nonneg (sq_nonneg t) hNN]
    have hK':K≤CK/t^(n+1):=by
      refine hCmp.2.1.trans ?_
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (edgeWeight_le_one n
        (div_nonneg (Real.arccos_nonneg _) ht.le)) (pow_nonneg ht.le _)) hCK.le |>.trans_eq (by ring)
    change K*A≤_
    calc
      _≤K*(CA*(((L+2)^2+1)*t^2)):=mul_le_mul_of_nonneg_left hA' hK
      _≤(CK/t^(n+1))*(CA*(((L+2)^2+1)*t^2)):=mul_le_mul_of_nonneg_right hK' (by positivity)
      _=_:=by ring
  · rw [if_neg hl]
    have hEdge:edgeWeight n (l/t)=0:=by
      rw [edgeWeight,max_eq_right (sub_nonpos.mpr ((one_le_div ht).mpr (le_of_not_gt hl))),
        Real.zero_rpow (show (n:ℝ)*(n+1)/4≠0 by positivity)]
    have hK0:K=0:=le_antisymm (by
      have h:=hCmp.2.1
      change K≤CK*(edgeWeight n (l/t)/t^(n+1)) at h
      rw [hEdge,zero_div,mul_zero] at h
      exact h) hK
    change K*A≤0
    rw [hK0,zero_mul]

end YauGap.Rotation
