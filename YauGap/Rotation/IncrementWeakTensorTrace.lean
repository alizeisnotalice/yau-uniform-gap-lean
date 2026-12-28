module
public import YauGap.Rotation.IncrementWeakTensorIntegrated
public import YauGap.Rotation.AngularScaleGeometryTraceReal

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Limit
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V

/-- The true local normal trace of a tensor is controlled by the dimension-only
localized physical covariant trace on its ambient columns. -/
theorem increment_tensor_normal_trace_scale (n:ℕ):
    ∃ C:ℝ,0<C ∧ ∀(M:Set (LocalAmbient n))(hM:Hypersurface M)(c:Round n→Bool)
      (hc:GlobalSides (wall M) c)(P:Set (LocalAmbient n)),MeasurableSet P→P⊆M→
      ∀ r κ : ℝ, 0 < r → r ≤ 1/8 → 0 ≤ κ →
      (∀q∈P,∀s,0<s→s≤6*r→surfaceMeasure M (ball q s)≤ENNReal.ofReal (κ*s^n))→
      ∀ H:LocalAmbient n→LocalAmbient n→L[ℝ]LocalAmbient n,
      ContDiff ℝ ∞ H→(∀q,‖q‖=1→∀u,⟪q,H q u⟫_ℝ=0)→
      (∫q in P,⟪outwardSphereNormal M c q,H q (outwardSphereNormal M c q)⟫_ℝ^2∂surfaceMeasure M)≤
        (C*κ/r)*incrementTensorH1Sq H:=by
  obtain ⟨C,hC,hTr⟩:=angularScale_trace_global_covariant_real n
  refine ⟨C,hC,?_⟩
  intro M hM c hc P hP hPM r κ hr hrSmall hκ hGrowth H hH hTan
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hPS:P⊆unitSphere n:=by
    intro q hq
    rw [unitSphere_eq_sphere]
    exact mem_sphere_zero_iff_norm.mpr (hM.2.2.1 q (hPM hq))
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let Vc(i:Fin (n+2)):LocalAmbient n→LocalAmbient n:=fun q=>H q (b i)
  let N(q:LocalAmbient n):ℝ:=⟪outwardSphereNormal M c q,H q (outwardSphereNormal M c q)⟫_ℝ
  have hN:=actual_normalTensor_test_memLp hM hc hH
  have hNi:IntegrableOn (fun q=>N q^2) P (surfaceMeasure M):=hN.integrable_sq.integrableOn
  have hVc(i:Fin (n+2)):ContDiff ℝ ∞ (Vc i):=hH.clm_apply contDiff_const
  have hUi(i:Fin (n+2)):IntegrableOn (fun q=>‖radialTangentField (Vc i) q‖^2) P (surfaceMeasure M):=
    angularScale_trace_value_integrable hP hPS (surfaceMeasure M) (hVc i)
  have hPae:∀ᵐ q∂(surfaceMeasure M).restrict P,q∈P:=ae_restrict_mem hP
  have h1:(∫q in P,N q^2∂surfaceMeasure M)≤∑i:Fin (n+2),∫q in P,‖radialTangentField (Vc i) q‖^2∂surfaceMeasure M:=by
    rw [←integral_finsetSum _ (fun i _=>hUi i)]
    apply integral_mono_ae hNi (integrable_finsetSum _ (fun i _=>hUi i))
    filter_upwards [hPae] with q hq
    have hq1:=hM.2.2.1 q (hPM hq)
    have hν:‖outwardSphereNormal M c q‖=1:=(outwardSphereNormal_spec hM hc (hPM hq)).1
    refine (show N q^2≤‖covariantCoordinates (H q)‖^2 by
      rw [←sq_abs];exact increment_normal_tensor_le_HS _ hν).trans ?_
    rw [increment_HS_eq_columns]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    rw [radialTangentField_eq _ hq1 (hTan q hq1 (b i))]
  refine h1.trans ?_
  unfold incrementTensorH1Sq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h:=hTr hP MeasurableSet.univ hPS (surfaceMeasure M) hr hrSmall hκ
    (fun _ _=>subset_univ _) hGrowth (hVc i)
  rw [setIntegral_univ,setIntegral_univ] at h
  have hJ(i:Fin (n+2)):=angularScale_trace_volume_integrable (hVc i)
  have hI:=hJ i
  have hR: C*κ*r≤C*κ/r:=by
    apply (le_div_iff₀ hr).mpr
    have hR1:r≤1:=by linarith
    nlinarith [mul_le_mul_of_nonneg_left (show r^2≤1 by nlinarith [mul_le_mul_of_nonneg_left hR1 hr.le])
      (show 0≤C*κ by positivity)]
  refine h.trans ?_
  calc
    _≤(C*κ/r)*(∫q,‖radialTangentField (Vc i) q‖^2∂sphereVolume n)+
      (C*κ/r)*(∫q,covariantEnergy (Vc i) q∂sphereVolume n):=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hR (integral_nonneg (fun q=>show 0≤covariantEnergy (Vc i) q from tensorNormSquared_nonneg _)))
    _=_:=by
      rw [←mul_add,←integral_add hI.1 hI.2]
      simp_rw [oneFormJetRep_norm_sq]
      rfl

end YauGap.Rotation
