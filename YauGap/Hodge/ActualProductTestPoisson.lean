module
public import YauGap.Hodge.ActualProductTestStrongData
public import YauGap.Limit.GluedGreenDistribution

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
  YauGap.Resolvent YauGap.Normal YauGap.Frequency YauGap.Normalization YauGap.Intrinsic
variable {n:ℕ} {M:Set (E (n+2))}
local notation "V" => LocalAmbient n

/-- Actual weak Poisson equation tested with the same compact scalar
product. No smoothness of the limiting test is imposed. -/
theorem actualProduct_poisson_weak (hM:Hypersurface M){c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {a b:V→ℝ}(ha:ContDiff ℝ ∞ a)(hb:ContDiff ℝ ∞ b)
    (A:ActualChamberExtension hM hc a ha)
    {κ σ:ℝ}(hκ:0≤κ)(hσ:0<σ)
    (hPair:IsNormalPair hM (surfaceL2 hM a ha.continuous)
      ((κ/σ)•surfaceL2 hM b hb.continuous))
    {f:V→ℝ}(P:ActualProductWeakCoefficientData M f):
    (∫x,⟪glueSphereRegions M c (roundGradient∘A.chambers) x,gradient (radialExtension f) x⟫_ℝ∂sphereVolume n)=
      σ⁻¹*(∫x,b x*f x∂(ENNReal.ofReal κ•surfaceMeasure M)):=by
  let μ:=surfaceMeasure M
  let ν:=sphereVolume n
  letI:IsFiniteMeasure μ:=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure ν:=finite_sphereVolume n
  let W:=glueSphereRegions M c (roundGradient∘A.chambers)
  have hAE:∀ᵐ x∂ν,‖x‖=1:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hOff:∀ᵐ x∂ν,x∈region M c false∪region M c true:=by
    rw[region_union]
    -- use the original chamber volume equality and actual support.
    change ∀ᵐ x∂sphereVolume n,x∈sphere (0:V) 1\M
    rw[sphereVolume_eq_chamberVolume hM]
    exact ae_restrict_mem (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
  have hWm:AEStronglyMeasurable W ν:=by
    have h:=actual_chamber_gradient_poisson_ae hM hc ha hb A hσ hPair
    exact (Lp.aestronglyMeasurable (sphereGradientVolume n (spherePoissonJet hM ((κ/σ)•surfaceL2 hM b hb.continuous)))).congr h
  have hCont(s:Bool):Continuous (roundGradient (A.chambers s)):=continuous_iff_continuousAt.mpr
    (fun _=>(contDiffAt_sphereProjectedGradient_of_contDiffAt (A.smooth s).contDiffAt).continuousAt)
  choose C hCb using fun s=>(isCompact_unitSphere n).exists_bound_of_continuousOn (hCont s).continuousOn
  let D:=max 0 (max (C false) (C true))
  have hD:0≤D:=le_max_left _ _
  have hWd:∀ᵐ x∂ν,‖W x‖≤D:=by
    filter_upwards[hAE,hOff] with x hx hs
    have hB(s:Bool)(hs:x∈region M c s):‖W x‖≤D:=by
      dsimp only[W]
      rw[eqOn_glueSphereRegions (roundGradient∘A.chambers) s hs]
      refine (hCb s x hx).trans ?_
      cases s
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    exact hs.elim (hB false) (hB true)
  have hVal:∀ᵐ x∂μ,x∈M:=ae_restrict_mem hM.1.measurableSet
  obtain ⟨E,hE⟩:=hM.1.exists_bound_of_continuousOn hb.continuous.continuousOn
  let K:=max E 0
  have hK:0≤K:=le_max_right _ _
  have hLl:Tendsto (fun j=>∫x,⟪W x,gradient (radialExtension (P.u j)) x⟫_ℝ∂ν) atTop
      (𝓝 (∫x,⟪W x,gradient (radialExtension f) x⟫_ℝ∂ν)):=by
    apply tendsto_integral_of_dominated_convergence (fun x=>D*‖P.G x‖)
    · intro j
      have hC:ContinuousOn (gradient (radialExtension (P.u j))) (unitSphere n):=by
        intro x hx
        have hx0:x≠0:=by intro hz;rw[hz] at hx;norm_num at hx
        apply ContinuousAt.continuousWithinAt
        unfold gradient
        exact (InnerProductSpace.toDual ℝ V).symm.continuous.continuousAt.comp
          ((contDiffAt_radialExtension hx0 (P.smooth j).contDiffAt).continuousAt_fderiv (by simp))
      have hG:AEStronglyMeasurable (gradient (radialExtension (P.u j))) ν:=by
        change AEStronglyMeasurable _ (sphereVolume n)
        rw[sphereVolume_eq_hausdorff_restrict n,←unitSphere_eq_sphere]
        exact hC.aestronglyMeasurable (isCompact_unitSphere n).measurableSet
      exact hWm.inner hG
    · exact (P.G_memLp.integrable (by norm_num)).norm.const_mul D
    · intro j
      filter_upwards[hWd,P.radial_bound j] with x hp hq
      exact (norm_inner_le_norm _ _).trans (mul_le_mul hp (hq.trans (le_abs_self _)) (norm_nonneg _) hD)
    · filter_upwards[P.radial_limit] with x hx
      exact tendsto_const_nhds.inner hx
  have hRl:Tendsto (fun j=>∫x,b x*P.u j x∂μ) atTop (𝓝 (∫x,b x*f x∂μ)):=by
    apply tendsto_integral_of_dominated_convergence (fun _=>K*P.B)
    · intro j;exact (hb.continuous.mul (P.smooth j).continuous).aestronglyMeasurable
    · exact integrable_const _
    · intro j;filter_upwards[hVal] with x hx
      rw[norm_mul]
      exact mul_le_mul ((hE x hx).trans (le_max_left _ _)) (P.value_bound j x (hM.2.2.1 x hx)) (norm_nonneg _) hK
    · filter_upwards[hVal] with x hx
      exact (P.value_limit x (hM.2.2.1 x hx)).const_mul _
  have hEq(j:ℕ):(∫x,⟪W x,gradient (radialExtension (P.u j)) x⟫_ℝ∂ν)=
      (κ/σ)*(∫x,b x*P.u j x∂μ):=by
    have hP:=actual_normalPair_distribution_centered hM hc ha hb A hκ hσ hPair (P.smooth j)
    unfold ActualChamberExtension.value at hP
    rw[glued_chambers_green hM hc A.chambers A.smooth A.same_trace (P.smooth j),
      integral_smul_measure,ENNReal.toReal_ofReal hκ,smul_eq_mul] at hP
    have hEqg:(∫x,⟪W x,gradient (radialExtension (P.u j)) x⟫_ℝ∂ν)=
        ∫x,⟪W x,roundGradient (P.u j) x⟫_ℝ∂ν:=by
      apply integral_congr_ae
      filter_upwards[hAE] with x hx
      rw[gradient_radialExtension_eq_sphereProjectedGradient hx ((P.smooth j).differentiable (by simp) _)]
      rfl
    rw[hEqg]
    linarith only[hP,show (κ/σ)*(∫x,b x*P.u j x∂μ)=σ⁻¹*(κ*(∫x,b x*P.u j x∂μ)) by ring]
  have hR:=hRl.const_mul (κ/σ)
  have hLa:=hLl.congr hEq
  have h:=tendsto_nhds_unique hLa hR
  rw[integral_smul_measure,ENNReal.toReal_ofReal hκ,smul_eq_mul]
  exact h.trans (by ring)

end YauGap.Hodge
