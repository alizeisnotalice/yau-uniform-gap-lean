module
public import YauGap.Limit.ActualPoissonSmoothChargeUnconditional
public import YauGap.Rotation.ExponentialGreenDistributionUniqueness
public import YauGap.Rotation.ExponentialPoissonScalarGradient
public import YauGap.Frequency.PhysicalHodgeIntegral

@[expose] public noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation

namespace YauGap.Limit

variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}

def scalarLpMeasureIso {X:Type*}[MeasurableSpace X] {μ ν:Measure X}(h:μ=ν):
    Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 ν:=by
  subst ν
  exact LinearIsometryEquiv.refl ℝ _

theorem scalarLpMeasureIso_ae {X:Type*}[MeasurableSpace X] {μ ν:Measure X}(h:μ=ν)(u:Lp ℝ 2 μ):
    (scalarLpMeasureIso h u:X→ℝ)=ᵐ[ν] u:=by subst ν; rfl

def sphereScalarVolume (n:ℕ) : sphereMeanZeroSpace n →L[ℝ] Lp ℝ 2 (sphereVolume n) :=
  (scalarLpMeasureIso (sideMeasure_unitSphere n)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((sphereValueL2 n).comp (sphereMeanZeroSpace n).subtypeL)

theorem sphereScalarVolume_ae (p:sphereMeanZeroSpace n):
    (sphereScalarVolume n p : LocalAmbient n→ℝ)=ᵐ[sphereVolume n]
      sphereValueL2 n p.val:=scalarLpMeasureIso_ae _ _

theorem sphereCenteredJet_value_gradient_ae (r:CenteredSphereTests n) :
    ((sphereScalarVolume n (centeredSphereJetIn n r):LocalAmbient n→ℝ)=ᵐ[sphereVolume n]r.val.val) ∧
    ((sphereGradientVolume n (centeredSphereJetIn n r):LocalAmbient n→LocalAmbient n)=ᵐ[sphereVolume n]
      roundGradient r.val.val):=by
  have hVal:=sphereValueL2_smooth_ae r.val.val r.val.property
  have hGrad:=sideGradientL2_sideJetL2_ae (D:=unitSphere n) r.val.val r.val.property
  exact ⟨(sphereScalarVolume_ae _).trans (hVal.filter_mono (ae_mono (le_of_eq (sideMeasure_unitSphere n).symm))),
    (Frequency.frequency_sphereGradientVolume_ae _).trans (hGrad.filter_mono (ae_mono (le_of_eq (sideMeasure_unitSphere n).symm)))⟩

theorem actual_sphereJet_weak_first (q:sphereMeanZeroSpace n)
    {Y:LocalAmbient n→LocalAmbient n}(hY:ContDiff ℝ ∞ Y)
    (hYt:∀x,‖x‖=1→⟪x,Y x⟫_ℝ=0):
    (∫x,⟪sphereGradientVolume n q x,Y x⟫_ℝ∂sphereVolume n)+
      ∫x,sphereScalarVolume n q x*sphereDivergence (radialTangentField Y) x∂sphereVolume n=0:=by
  let D:=sphereDivergence (radialTangentField Y)
  have hD (x:LocalAmbient n)(hx:x∈sphere 0 1):ContinuousAt D x:=by
    have h0:x≠0:=by intro h; have h1:=mem_sphere_zero_iff_norm.mp hx; simp [h] at h1
    exact continuousAt_sphereDivergence_of_contDiffAt
      ((contDiffAt_radialTangentField h0 hY.contDiffAt).of_le (by simp))
  have hDm:MemLp D 2 (sphereVolume n):=by
    rw [sphereVolume_eq_hausdorff_restrict]
    have hd:ContinuousOn D (sphere 0 1):=fun x hx=>(hD x hx).continuousWithinAt
    apply (memLp_two_iff_integrable_sq_norm (hd.aestronglyMeasurable isClosed_sphere.measurableSet)).mpr
    exact (hd.norm.pow 2).integrableOn_of_subset_isCompact (isCompact_sphere _ _)
      isClosed_sphere.measurableSet Subset.rfl measure_unitSphere_ne_top
  have hYm:MemLp Y 2 (sphereVolume n):=by
    rw [sphereVolume_eq_hausdorff_restrict]
    apply (memLp_two_iff_integrable_sq_norm (hY.continuous.aestronglyMeasurable)).mpr
    exact (hY.continuous.norm.pow 2).continuousOn.integrableOn_of_subset_isCompact
      (isCompact_sphere _ _) isClosed_sphere.measurableSet Subset.rfl measure_unitSphere_ne_top
  let A:=hYm.toLp Y
  let B:=hDm.toLp D
  let P(q:sphereMeanZeroSpace n):ℝ:=⟪sphereGradientVolume n q,A⟫_ℝ+⟪sphereScalarVolume n q,B⟫_ℝ
  have hC:Continuous P:=((sphereGradientVolume n).continuous.inner continuous_const).add
    ((sphereScalarVolume n).continuous.inner continuous_const)
  have hEq(q:sphereMeanZeroSpace n):P q=
      (∫x,⟪sphereGradientVolume n q x,Y x⟫_ℝ∂sphereVolume n)+
      ∫x,sphereScalarVolume n q x*D x∂sphereVolume n:=by
    unfold P
    rw [L2.inner_def,L2.inner_def]
    congr 1
    · exact integral_congr_ae (hYm.coeFn_toLp.mono (fun x hx=>by dsimp [A]; rw [hx]))
    · exact integral_congr_ae (hDm.coeFn_toLp.mono (fun x hx=>by dsimp [B]; rw [hx]; simp [mul_comm]))
  have hTest(r:CenteredSphereTests n):P (centeredSphereJetIn n r)=0:=by
    rw [hEq]
    obtain ⟨hV,hG⟩:=sphereCenteredJet_value_gradient_ae r
    have he1 : (∫x,⟪sphereGradientVolume n (centeredSphereJetIn n r) x,Y x⟫_ℝ∂sphereVolume n)=∫x,⟪roundGradient r.val.val x,Y x⟫_ℝ∂sphereVolume n := integral_congr_ae (hG.mono fun x hx=>by dsimp only; rw [hx])
    have he2 : (∫x,sphereScalarVolume n (centeredSphereJetIn n r) x*D x∂sphereVolume n)=∫x,r.val.val x*D x∂sphereVolume n := integral_congr_ae (hV.mono fun x hx=>by dsimp only; rw [hx])
    rw [he1,he2]
    have hIB:=integrationByParts_roundField
      (W:=radialTangentField Y) (fun x hx=>contDiffAt_radialTangentField hx hY.contDiffAt)
      (fun _ _=>inner_radialTangentField_position _ _) r.val.property
    rw [←sphereVolume_eq_hausdorff_restrict] at hIB
    have hA:∀ᵐ x∂sphereVolume n,radialTangentField Y x=Y x:=by
      rw [sphereVolume_eq_hausdorff_restrict]
      filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with x hx
      have h1:=mem_sphere_zero_iff_norm.mp hx
      exact radialTangentField_of_tangent_on_sphere h1 (hYt x h1)
    have he3 : (∫x,⟪roundGradient r.val.val x,radialTangentField Y x⟫_ℝ∂sphereVolume n)=∫x,⟪roundGradient r.val.val x,Y x⟫_ℝ∂sphereVolume n:=integral_congr_ae (hA.mono fun x hx=>by dsimp only; rw [hx])
    rw [he3] at hIB
    linarith
  have hZero:IsClosed {q|P q=0}:=isClosed_eq hC continuous_const
  have hAll:(range (centeredSphereJetIn n))⊆{q|P q=0}:=by
    rintro _ ⟨r,rfl⟩; exact hTest r
  have hz:=hZero.closure_subset_iff.mpr hAll (denseRange_centeredSphereJetIn n q)
  change P q=0 at hz
  rw [hEq] at hz
  exact hz

/-- The projection of arbitrary smooth vector tests onto the sphere's tangent
space leaves pairing with the actual centered weak gradient unchanged. -/
theorem actual_sphereJet_tangent_test (p:sphereMeanZeroSpace n)
    {Y:LocalAmbient n→LocalAmbient n}(hY:ContDiff ℝ ∞ Y):
    ∫x,⟪sphereGradientVolume n p x,Y x⟫_ℝ∂sphereVolume n =
      ∫x,⟪sphereGradientVolume n p x,roundProjection x (Y x)⟫_ℝ∂sphereVolume n:=by
  let Z(x:LocalAmbient n):LocalAmbient n:=roundProjection x (Y x)
  have hZ:ContDiff ℝ ∞ Z:=hY.sub ((hY.inner ℝ contDiff_id).smul contDiff_id)
  have hMem {W:LocalAmbient n→LocalAmbient n}(hW:ContDiff ℝ ∞ W):
      MemLp W 2 (sphereVolume n):=by
    rw [sphereVolume_eq_hausdorff_restrict]
    apply (memLp_two_iff_integrable_sq_norm hW.continuous.aestronglyMeasurable).mpr
    exact (hW.continuous.norm.pow 2).continuousOn.integrableOn_of_subset_isCompact
      (isCompact_sphere _ _) isClosed_sphere.measurableSet Subset.rfl measure_unitSphere_ne_top
  let A:=(hMem hY).toLp Y
  let B:=(hMem hZ).toLp Z
  let P(q:sphereMeanZeroSpace n):ℝ:=⟪sphereGradientVolume n q,A⟫_ℝ
  let Q(q:sphereMeanZeroSpace n):ℝ:=⟪sphereGradientVolume n q,B⟫_ℝ
  have hEqA(q:sphereMeanZeroSpace n):P q=∫x,⟪sphereGradientVolume n q x,Y x⟫_ℝ∂sphereVolume n:=by
    unfold P
    rw [L2.inner_def]
    exact integral_congr_ae ((hMem hY).coeFn_toLp.mono (fun x hx=>by dsimp [A]; rw [hx]))
  have hEqB(q:sphereMeanZeroSpace n):Q q=∫x,⟪sphereGradientVolume n q x,Z x⟫_ℝ∂sphereVolume n:=by
    unfold Q
    rw [L2.inner_def]
    exact integral_congr_ae ((hMem hZ).coeFn_toLp.mono (fun x hx=>by dsimp [B]; rw [hx]))
  have hClosed:IsClosed {q|P q=Q q}:=isClosed_eq
    ((sphereGradientVolume n).continuous.inner continuous_const)
    ((sphereGradientVolume n).continuous.inner continuous_const)
  have hTest:(range (centeredSphereJetIn n))⊆{q|P q=Q q}:=by
    rintro _ ⟨r,rfl⟩
    change P _=Q _
    rw [hEqA,hEqB]
    apply integral_congr_ae
    have hS : ∀ᵐ x∂sphereVolume n,‖x‖=1:=by
      rw [sphereVolume_eq_hausdorff_restrict]
      exact (ae_restrict_mem isClosed_sphere.measurableSet).mono fun x hx=>mem_sphere_zero_iff_norm.mp hx
    filter_upwards [(sphereCenteredJet_value_gradient_ae r).2,hS] with x hx h1
    rw [hx]
    change ⟪roundGradient r.val.val x,Y x⟫_ℝ=⟪roundGradient r.val.val x,Z x⟫_ℝ
    unfold Z roundProjection
    have htan : ⟪roundGradient r.val.val x,x⟫_ℝ=0 := (real_inner_comm _ _).trans (inner_sphereProjectedGradient_position h1)
    rw [inner_sub_right,real_inner_smul_right,htan,mul_zero,sub_zero]
  have hz:=hClosed.closure_subset_iff.mpr hTest (denseRange_centeredSphereJetIn n p)
  change P p=Q p at hz
  rwa [hEqA,hEqB] at hz

end YauGap.Limit
