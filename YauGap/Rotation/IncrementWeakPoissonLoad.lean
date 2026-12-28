module
public import YauGap.Limit.ActualPoissonCanonicalTensorWeak
public import YauGap.Limit.Poisson

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Limit
namespace YauGap.Rotation
variable {n:ℕ}{M:Set (LocalAmbient n)}
local notation "V" => LocalAmbient n

theorem increment_integral_mul_Cauchy {Ω:Type*}[MeasurableSpace Ω]{μ:Measure Ω}
    {f g:Ω→ℝ}(hf:MemLp f 2 μ)(hg:MemLp g 2 μ):
    ‖∫q,f q*g q∂μ‖≤Real.sqrt (∫q,f q^2∂μ)*Real.sqrt (∫q,g q^2∂μ):=by
  have h₂:Real.HolderConjugate 2 2:=Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h:=integral_mul_norm_le_Lp_mul_Lq h₂
    (show MemLp f (ENNReal.ofReal 2) μ by simpa using hf)
    (show MemLp g (ENNReal.ofReal 2) μ by simpa using hg)
  calc
    _≤∫q,‖f q‖*‖g q‖∂μ:=by simpa only [norm_mul] using
      (norm_integral_le_integral_norm (f := fun q => f q*g q) (μ := μ))
    _≤_:=by simpa only [←Real.sqrt_eq_rpow,Real.rpow_two,Real.norm_eq_abs,sq_abs] using h

/-- True variational Poisson energy estimate from a localized smooth-test
load bound, extended to the actual centered H¹ completion. -/
theorem increment_poisson_gradient_of_load (hM:Hypersurface M)(G:Lp ℝ 2 (surfaceMeasure M))
    {C:ℝ}(hC:0≤C)
    (hLoad:∀ f:CenteredSphereTests n,
      |⟪G,centeredSurfaceRestriction hM f⟫_ℝ|≤C*‖sideGradientL2 (unitSphere n) (centeredSphereJetIn n f).val‖):
    ‖sphereGradientVolume n (spherePoissonJet hM G)‖≤C:=by
  let p:=spherePoissonJet hM G
  let A:=sideGradientL2 (unitSphere n)
  have hAll(q:sphereMeanZeroSpace n):|⟪G,sphereJetTrace hM q⟫_ℝ|≤C*‖A q.val‖:=by
    refine (denseRange_centeredSphereJetIn n).induction_on q ?_ ?_
    · apply isClosed_le
      · exact (continuous_const.inner (sphereJetTrace hM).continuous).abs
      · exact continuous_const.mul (A.continuous.comp continuous_subtype_val).norm
    · intro f
      rw [sphereJetTrace_centered hM (surfaceMass_le_sphereJet hM)]
      exact hLoad f
  have hPair:=spherePoissonJet_pairing hM G p
  have h:=hAll p
  rw [←hPair,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at h
  have hp:‖A p.val‖≤C:=by
    by_cases hz:‖A p.val‖=0
    · rwa [hz]
    · by_contra! hc
      have hp : 0<‖A p.val‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      nlinarith [mul_pos hp (sub_pos.mpr hc)]
  change ‖(vectorLpVolumeIso n) (A p.val)‖≤C
  simpa only [LinearIsometryEquiv.norm_map] using hp

end YauGap.Rotation
