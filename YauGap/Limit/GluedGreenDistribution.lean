module

public import YauGap.Limit.PhysicalNormalData
public import YauGap.Hodge.Green
public import YauGap.Hodge.LaplaceRange

@[expose] public noncomputable section

open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace Classical
open Filter MeasureTheory Metric Set Function
namespace YauGap.Limit
open Harmonic Geometry Separation Hodge

variable {n:ℕ}{M:Set (E (n+2))}{c:Round n→Bool}

/-- Green integration by parts across the actual common trace: the
interface flux of the piecewise product field is exactly zero. -/
theorem glued_chambers_green (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (B:Bool→E (n+2)→ℝ)(hB:∀s,ContDiff ℝ ∞ (B s))(hTrace:EqOn (B false) (B true) M)
    {φ:E (n+2)→ℝ}(hφ:ContDiff ℝ ∞ φ):
    (∫ q,glueSphereRegions M c B q * roundLaplacian φ q ∂sphereVolume n)=
      -(∫ q,⟪glueSphereRegions M c (roundGradient∘B) q,roundGradient φ q⟫_ℝ∂sphereVolume n):=by
  let W:Bool→E (n+2)→E (n+2):=fun s q=>B s q • roundGradient φ q
  have hW (s:Bool)(q:E (n+2))(hq:q∈closure (region M c s)):ContDiffAt ℝ ∞ (W s) q:=
    ((hB s).contDiffAt).smul (contDiffAt_sphereProjectedGradient_of_contDiffAt hφ.contDiffAt)
  have hTan (s:Bool)(q:E (n+2))(hq:‖q‖=1):⟪q,W s q⟫_ℝ=0:=by
    have hT:⟪q,roundGradient φ q⟫_ℝ=0:=inner_sphereProjectedGradient_position hq
    simp only[W,real_inner_smul_right,hT,mul_zero]
  have hStokes:=integral_sphereRegions_stokes hM hc hW hTan (g:=fun _=>1) contDiff_const
  have hJump:∫ q in M,(1:ℝ)*sphereRegionJump M c W q∂μHE[n]=0:=by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro q hq
    unfold sphereRegionJump W
    rw[hTrace hq,sub_self]
    simp
  rw[hJump] at hStokes
  have hStokes':(∫ q,glueSphereRegions M c (sphereDivergence∘W) q ∂sphereVolume n)=0:=by
    rw[←sphereVolume_eq_twoSided hM]
    convert hStokes using 2
    simp[sphereDivergenceTest]
  let L (q:E (n+2)):=glueSphereRegions M c B q*roundLaplacian φ q
  let G (q:E (n+2)):=⟪glueSphereRegions M c (roundGradient∘B) q,roundGradient φ q⟫_ℝ
  have hL:Integrable L (sphereVolume n):=by
    rw[←sphereVolume_eq_twoSided hM]
    have hI:=integrableOn_glueSphereRegions (B:=fun s q=>B s q*roundLaplacian φ q)
      hM hc (fun s=>((hB s).continuous.mul
        (continuous_roundLaplacian hφ)).continuousOn)
    apply hI.congr_fun _ ((isClosed_sphere.measurableSet).diff hM.1.measurableSet)
    intro q hq
    unfold L glueSphereRegions
    by_cases h:q∈region M c false <;> simp[h]
  have hG:Integrable G (sphereVolume n):=by
    rw[←sphereVolume_eq_twoSided hM]
    have hI:=integrableOn_glueSphereRegions
      (B:=fun s q=>⟪roundGradient (B s) q,roundGradient φ q⟫_ℝ) hM hc
      (fun s q hq=>((contDiffAt_sphereProjectedGradient_of_contDiffAt (hB s).contDiffAt
        ).continuousAt.inner (contDiffAt_sphereProjectedGradient_of_contDiffAt hφ.contDiffAt
        ).continuousAt).continuousWithinAt)
    apply hI.congr_fun _ ((isClosed_sphere.measurableSet).diff hM.1.measurableSet)
    intro q hq
    unfold G glueSphereRegions
    by_cases h:q∈region M c false <;> simp[h]
  have hAE:∀ᵐ q∂sphereVolume n,q∈sphere (0:E (n+2)) 1\M:=by
    rw[←sphereVolume_eq_twoSided hM]
    exact ae_restrict_mem (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
  have hDiv:glueSphereRegions M c (sphereDivergence∘W)=ᵐ[sphereVolume n] (fun q=>L q+G q):=by
    filter_upwards[hAE] with q hq
    rw[←region_union M c] at hq
    have hSide (s:Bool)(hs:q∈region M c s):
        glueSphereRegions M c (sphereDivergence∘W) q=L q+G q:=by
      have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp (region_subset M c s hs).1
      have hT:⟪q,roundGradient φ q⟫_ℝ=0:=inner_sphereProjectedGradient_position hq1
      unfold L G
      rw[eqOn_glueSphereRegions (sphereDivergence∘W) s hs,eqOn_glueSphereRegions B s hs,
        eqOn_glueSphereRegions (roundGradient∘B) s hs]
      change sphereDivergence (fun y=>B s y • roundGradient φ y) q=
        B s q*roundLaplacian φ q+⟪roundGradient (B s) q,roundGradient φ q⟫_ℝ
      have hD:DifferentiableAt ℝ (roundGradient φ) q:=
        (contDiffAt_sphereProjectedGradient_of_contDiffAt hφ.contDiffAt).differentiableAt (by simp)
      rw[sphereDivergence_smul hD ((hB s).differentiable (by simp) q) ((real_inner_comm _ _).trans hT),
        ←inner_roundGradient_of_tangent _ hT]
      rfl
    exact hq.elim (hSide false) (hSide true)
  rw[integral_congr_ae hDiv,integral_add hL hG] at hStokes'
  change (∫ q,L q∂sphereVolume n)=-(∫ q,G q∂sphereVolume n)
  linarith

/-- Literal distribution of the actual common-trace chamber potential
of a smooth normal pair. The mean compensation is explicit, as is the
physical signed charge. -/
theorem actual_normalPair_distribution (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {a b:E (n+2)→ℝ}(ha:ContDiff ℝ ∞ a)(hb:ContDiff ℝ ∞ b)
    (A:ActualChamberExtension hM hc a ha)
    {κ σ:ℝ}(hκ:0≤κ)(hσ:0<σ)
    (hPair:Normal.IsNormalPair hM (surfaceL2 hM a ha.continuous)
      ((κ/σ) • surfaceL2 hM b hb.continuous))
    {φ:E (n+2)→ℝ}(hφ:ContDiff ℝ ∞ φ):
    (∫ q,A.value q*roundLaplacian φ q∂sphereVolume n)=
      -(σ⁻¹*(∫ q,b q*φ q∂(ENNReal.ofReal κ • surfaceMeasure M)))+
        (σ⁻¹*(∫ q,b q∂(ENNReal.ofReal κ • surfaceMeasure M))/(sphereVolume n).real univ)*
          (∫ q,φ q∂sphereVolume n):=by
  let g:E (n+2)→ℝ:=fun q=>(κ/σ)*b q
  have hg:ContDiff ℝ ∞ g:=contDiff_const.mul hb
  have hG:surfaceL2 hM g hg.continuous=(κ/σ) • surfaceL2 hM b hb.continuous:=
    surfaceL2_mul hM hb.continuous (κ/σ)
  have hPairG:Normal.IsNormalPair hM (surfaceL2 hM a ha.continuous) (surfaceL2 hM g hg.continuous):=
    hG.symm ▸ hPair
  have hCharge:=eqOn_sphereTraceCharge_of_normalPair hM hc ha hg A.smooth A.rep hPairG
  have hN:=normalPair_of_ae_valueSlot hM hc ha hg A.smooth A.rep hCharge
  have hGrad:glueSphereRegions M c (roundGradient∘A.chambers)=ᵐ[sphereVolume n]
      (sideGradientL2 (unitSphere n) (spherePoissonJet hM (surfaceL2 hM g hg.continuous)).val :
        E (n+2)→E (n+2)):=by
    refine EventuallyEq.trans ?_ hN.2.symm
    have hAE:∀ᵐ q∂sphereVolume n,‖q‖=1:=
      ae_restrict_mem (isCompact_unitSphere n).measurableSet
    filter_upwards[hAE] with q hq
    by_cases hs:q∈region M c false
    · simp only[glueSphereRegions,piecewise_eq_of_mem _ _ _ hs,Function.comp_apply]
      exact (gradient_radialExtension_eq_sphereProjectedGradient hq
        ((A.smooth false).differentiable (by simp) q)).symm
    · simp only[glueSphereRegions,piecewise_eq_of_notMem _ _ _ hs,Function.comp_apply]
      exact (gradient_radialExtension_eq_sphereProjectedGradient hq
        ((A.smooth true).differentiable (by simp) q)).symm
  have hWeak:=spherePoissonJet_weak_scaled hM (surfaceL2 hM b hb.continuous) (σ:=σ) hκ hφ
  dsimp only at hWeak
  have hWeak':(∫ q,⟪sideGradientL2 (unitSphere n)
    (spherePoissonJet hM (surfaceL2 hM g hg.continuous)).val q,roundGradient φ q⟫_ℝ∂sphereVolume n)=
      σ⁻¹*(∫ q,surfaceL2 hM b hb.continuous q*φ q ∂(ENNReal.ofReal κ • surfaceMeasure M))-
        (σ⁻¹*(∫ q,surfaceL2 hM b hb.continuous q∂(ENNReal.ofReal κ • surfaceMeasure M))/(sphereVolume n).real univ)*
          (∫ q,φ q∂sphereVolume n):=by
    rwa[hG]
  have hAEb:=surfaceL2_ae hM b hb.continuous
  have hAEb':∀ᵐ q∂(ENNReal.ofReal κ • surfaceMeasure M),surfaceL2 hM b hb.continuous q=b q:=
    Measure.ae_smul_measure hAEb _
  have hBφ := integral_congr_ae (hAEb'.mono (fun q hq=>congrArg (fun t=>t*φ q) hq))
  have hB0 := integral_congr_ae hAEb'
  rw[hBφ,hB0] at hWeak'
  unfold ActualChamberExtension.value
  rw[glued_chambers_green hM hc A.chambers A.smooth A.same_trace hφ]
  have hI:=integral_congr_ae (hGrad.mono (fun q hq=>congrArg (fun t=>⟪t,roundGradient φ q⟫_ℝ) hq))
  rw[hI,hWeak']
  ring


/-- There is no compensation for the actual normal-operator charge:
membership in its centered Hilbert subspace forces the total charge
to vanish, even if the area scaling coefficient is zero. -/
theorem actual_normalPair_scaled_charge_mean (hM:Hypersurface M)
    {a b:E (n+2)→ℝ}(ha:ContDiff ℝ ∞ a)(hb:ContDiff ℝ ∞ b)
    {κ σ:ℝ}(hκ:0≤κ)
    (hPair:Normal.IsNormalPair hM (surfaceL2 hM a ha.continuous)
      ((κ/σ) • surfaceL2 hM b hb.continuous)):
    σ⁻¹*(∫ q,b q∂(ENNReal.ofReal κ • surfaceMeasure M))=0:=by
  obtain ⟨q,hq,_⟩:=hPair
  have hMean:=Normal.centered_mean hM q
  rw[hq] at hMean
  have hAEb:=surfaceL2_ae hM b hb.continuous
  have hSmul:=Lp.coeFn_smul (κ/σ) (surfaceL2 hM b hb.continuous)
  have hI:(∫ x,((κ/σ) • surfaceL2 hM b hb.continuous) x∂surfaceMeasure M)=
      (κ/σ)*(∫ x,b x∂surfaceMeasure M):=by
    rw[←integral_const_mul]
    apply integral_congr_ae
    filter_upwards[hAEb,hSmul] with x hx hy
    rw[hy,Pi.smul_apply,smul_eq_mul,hx]
  rw[hI] at hMean
  rw[integral_smul_measure,ENNReal.toReal_ofReal hκ,smul_eq_mul]
  calc
    _=(κ/σ)*(∫ x,b x∂surfaceMeasure M):=by ring
    _=0:=hMean

theorem actual_normalPair_distribution_centered (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {a b:E (n+2)→ℝ}(ha:ContDiff ℝ ∞ a)(hb:ContDiff ℝ ∞ b)
    (A:ActualChamberExtension hM hc a ha)
    {κ σ:ℝ}(hκ:0≤κ)(hσ:0<σ)
    (hPair:Normal.IsNormalPair hM (surfaceL2 hM a ha.continuous)
      ((κ/σ) • surfaceL2 hM b hb.continuous))
    {φ:E (n+2)→ℝ}(hφ:ContDiff ℝ ∞ φ):
    (∫ q,A.value q*roundLaplacian φ q∂sphereVolume n)=
      -(σ⁻¹*(∫ q,b q*φ q∂(ENNReal.ofReal κ • surfaceMeasure M))):=by
  rw[actual_normalPair_distribution hM hc ha hb A hκ hσ hPair hφ,
    actual_normalPair_scaled_charge_mean hM ha hb hκ hPair,zero_div,zero_mul,add_zero]

/-- Local absorption when the true signed normal charge equals minus
alpha times the pointwise continuous potential on a patch of M.
The test is supported relatively to the sphere, not ambient space. -/
theorem actual_normalPair_local_absorption (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {a b:E (n+2)→ℝ}(ha:ContDiff ℝ ∞ a)(hb:ContDiff ℝ ∞ b)
    (A:ActualChamberExtension hM hc a ha)
    {κ σ α:ℝ}(hκ:0≤κ)(hσ:0<σ)
    (hPair:Normal.IsNormalPair hM (surfaceL2 hM a ha.continuous)
      ((κ/σ) • surfaceL2 hM b hb.continuous))
    (U:Set (E (n+2)))(hCharge:EqOn b (fun q=>-α*A.value q) (M∩U))
    {φ:E (n+2)→ℝ}(hφ:ContDiff ℝ ∞ φ)(hSupport:tsupport φ∩unitSphere n⊆U):
    (∫ q,A.value q*roundLaplacian φ q∂sphereVolume n)=
      (α/σ)*(∫ q,A.value q*φ q∂(ENNReal.ofReal κ • surfaceMeasure M)):=by
  rw[actual_normalPair_distribution_centered hM hc ha hb A hκ hσ hPair hφ]
  have hM_a:∀ᵐ q∂surfaceMeasure M,q∈M:=ae_restrict_mem hM.1.measurableSet
  have hI:(∫ q,b q*φ q∂(ENNReal.ofReal κ • surfaceMeasure M))=
      (-α)*(∫ q,A.value q*φ q∂(ENNReal.ofReal κ • surfaceMeasure M)):=by
    rw[←integral_const_mul]
    apply integral_congr_ae
    filter_upwards[Measure.ae_smul_measure hM_a (ENNReal.ofReal κ)] with q hq
    by_cases h:q∈tsupport φ
    · have hU:=hSupport ⟨h,hM.2.2.1 q hq⟩
      rw[hCharge ⟨hq,hU⟩]
      ring
    · have hz:φ q=0:=(notMem_tsupport_iff_eventuallyEq.mp h).self_of_nhds
      rw[hz,mul_zero,mul_zero,mul_zero]
  rw[hI]
  ring

end YauGap.Limit
