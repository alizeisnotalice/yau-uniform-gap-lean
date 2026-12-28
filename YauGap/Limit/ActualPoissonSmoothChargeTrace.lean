module

public import YauGap.Rotation.ExponentialPoissonSelfNormalized
public import YauGap.Hodge.TraceGradient

/-! # The true fixed-interface one-sided gradient trace bound

Use the smooth extension of the actual outward sphere normal in Stokes
on both chambers with opposite signs.  No extension of the *jumping*
gradient to a common H¹ field is assumed. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation

namespace YauGap.Limit

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n → Bool}

theorem actual_covariantCoords_controls_apply (n : ℕ) :
    ∃ K : ℝ, 0<K ∧ ∀ (A : LocalAmbient n →L[ℝ] LocalAmbient n) (v : LocalAmbient n),
      ‖A v‖ ≤ K * ‖covariantCoordinates A‖ * ‖v‖ := by
  let C := covariantCoordinatesCLM (n:=n)
  obtain ⟨K,hK,hA⟩ := C.toLinearMap.injective_iff_antilipschitz.mp
    (covariantCoordinates_injective (n:=n))
  refine ⟨K,by exact_mod_cast hK,fun A v=>?_⟩
  have hh := ZeroHomClass.bound_of_antilipschitz C.toLinearMap hA A
  exact (A.le_opNorm v).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

theorem actual_chamberGradient_contDiff
    {f:Bool→LocalAmbient n→ℝ}
    (hf:∀ s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q) :
    ∀ s q,q∈closure (region M c s)→
      ContDiffAt ℝ ∞ (radialTangentField (gradient (f s))) q := by
  intro s q hq
  have hSq:q∈sphere (0:LocalAmbient n) 1:=
    closure_minimal ((region_subset M c s).trans sdiff_subset) isClosed_sphere hq
  have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp hSq
  have hq0:q≠0:=by intro h; simp [h] at hq1
  apply contDiffAt_radialTangentField hq0
  rw [radialRetraction_eq_self_of_norm_eq_one hq1]
  exact contDiffAt_sphereGradient_of_contDiffAt (hf s q hq)

theorem actual_chamberGradient_sq_divergence_bound
    {u : LocalAmbient n → ℝ} {N : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hN:ContDiff ℝ ∞ N)
    (hU : ContDiffAt ℝ ∞ (radialTangentField (gradient u)) q)
    (hNt : ⟪q,N q⟫_ℝ=0)
    {K A : ℝ} (hK:0≤K) (hA:0≤A)
    (hCov:∀ (T:LocalAmbient n→L[ℝ]LocalAmbient n) v,
      ‖T v‖≤K*‖covariantCoordinates T‖*‖v‖)
    (hNb:‖N q‖≤A) (hDb:|sphereDivergence N q|≤A) :
    sphereDivergence (fun y => ‖radialTangentField (gradient u) y‖^2 • N y) q ≤
      (A+K*A)*(‖radialTangentField (gradient u) q‖^2+
        ‖covariantCoordinates (covariantDerivative (gradient u) q)‖^2) := by
  let W:=radialTangentField (gradient u)
  let T:=covariantDerivative (gradient u) q
  have hd := hU.differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (fun y => ⟪W y,W y⟫_ℝ) q := hd.inner ℝ hd
  have he : (fun y=>‖W y‖^2) = fun y=>⟪W y,W y⟫_ℝ := by
    funext y; exact (real_inner_self_eq_norm_sq _).symm
  change sphereDivergence (fun y=>‖W y‖^2 • N y) q ≤ _
  rw [show (fun y=>‖W y‖^2 • N y) = (fun y=>⟪W y,W y⟫_ℝ • N y) by funext y; rw [real_inner_self_eq_norm_sq],sphereDivergence_smul (hN.differentiable (by simp) q) hG
    ((real_inner_comm _ _).trans hNt),fderiv_inner_apply ℝ hd hd]
  have hI : ⟪W q,fderiv ℝ W q (N q)⟫_ℝ=⟪W q,T (N q)⟫_ℝ :=
    (covariantDerivative_tangent_component (gradient u) (inner_radialTangentField_position _ _) _).symm
  change ⟪W q,W q⟫_ℝ*sphereDivergence N q+(⟪W q,fderiv ℝ W q (N q)⟫_ℝ+⟪fderiv ℝ W q (N q),W q⟫_ℝ) ≤ _
  have hI' : ⟪fderiv ℝ W q (N q),W q⟫_ℝ = ⟪W q,T (N q)⟫_ℝ := (real_inner_comm _ _).trans hI
  rw [hI,hI',real_inner_self_eq_norm_sq]
  have hD : ‖W q‖^2 * sphereDivergence N q ≤ A*‖W q‖^2 := by
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hDb) (sq_nonneg _)
  have hT : ⟪W q,T (N q)⟫_ℝ ≤ ‖W q‖*(K*‖covariantCoordinates T‖*A) :=
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_left ((hCov T (N q)).trans
        (mul_le_mul_of_nonneg_left hNb (mul_nonneg hK (norm_nonneg _)))) (norm_nonneg _))
  have hY : 2*‖W q‖*‖covariantCoordinates T‖ ≤ ‖W q‖^2+‖covariantCoordinates T‖^2 := by
    nlinarith [sq_nonneg (‖W q‖-‖covariantCoordinates T‖)]
  have hYA := mul_le_mul_of_nonneg_left hY (mul_nonneg hK hA)
  change _ ≤ (A+K*A)*(‖W q‖^2+‖covariantCoordinates T‖^2)
  nlinarith [mul_nonneg hA (sq_nonneg ‖covariantCoordinates T‖)]

/-- A fixed-interface trace estimate for the actual *separate* regular
Hessians.  It is derived from the true outward flux, not from a global
Sobolev norm of a field with nonzero jump. -/
theorem actual_chamberGradient_trace_bound
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c) :
    ∃ C:ℝ,0<C ∧ ∀ (f:Bool→LocalAmbient n→ℝ) (a:LocalAmbient n→ℝ),
      (∀ s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q) →
      ContDiff ℝ ∞ a → (∀ s,EqOn (f s) a M) →
      dirichletEnergy M a ≤ C*
        ((∫q,‖glueSphereRegions M c (fun s=>radialTangentField (gradient (f s))) q‖^2 ∂sphereVolume n)+
        ∫q,‖glueSphereRegions M c (fun s q=>covariantCoordinates (covariantDerivative (gradient (f s)) q)) q‖^2 ∂sphereVolume n) := by
  classical
  obtain ⟨N,hN,hNt,hNM⟩:=exists_smooth_tangent_outwardSphereNormal hM hc
  obtain ⟨K,hK,hCov⟩:=actual_covariantCoords_controls_apply n
  obtain ⟨A,hA,hNB⟩:=continuous_sphere_bounded (hN.continuous.comp continuous_subtypeVal :
    Continuous (fun x:RoundSphere n=>N x))
  have hND : Continuous (sphereDivergence N) := continuous_iff_continuousAt.mpr
    (fun q=>continuousAt_sphereDivergence_of_contDiffAt (hN.contDiffAt.of_le (by simp)))
  obtain ⟨D,hD,hDB⟩:=continuous_sphere_bounded (hND.comp continuous_subtypeVal :
    Continuous (fun x:RoundSphere n=>sphereDivergence N x))
  let L:=A+D+1
  have hL : 0<L:=by dsimp [L]; positivity
  refine ⟨L+K*L,by positivity,fun f a hf ha hTrace=>?_⟩
  let W(s:Bool):LocalAmbient n→LocalAmbient n:=radialTangentField (gradient (f s))
  let T(s:Bool)(q:LocalAmbient n):CovariantTensor n:=
    covariantCoordinates (covariantDerivative (gradient (f s)) q)
  let Ns(s:Bool)(q:LocalAmbient n):LocalAmbient n:=if s then -N q else N q
  have hNs (s:Bool):ContDiff ℝ ∞ (Ns s):=by cases s <;> simp [Ns,hN,hN.neg]
  have hNST (s:Bool)(q:LocalAmbient n)(hq:‖q‖=1):⟪q,Ns s q⟫_ℝ=0:=by
    cases s <;> simp [Ns,hNt q hq]
  have hNW (s:Bool)(q:LocalAmbient n)(hq:‖q‖=1):‖Ns s q‖≤L:=by
    have h:=hNB ⟨q,mem_sphere_zero_iff_norm.mpr hq⟩
    cases s <;> simpa [Ns] using h.trans (show A≤L by dsimp [L]; linarith)
  have hNDiv (s:Bool)(q:LocalAmbient n)(hq:‖q‖=1):|sphereDivergence (Ns s) q|≤L:=by
    have h:=hDB ⟨q,mem_sphere_zero_iff_norm.mpr hq⟩
    have hh : |sphereDivergence N q|≤L:=h.trans (show D≤L by dsimp [L];linarith)
    cases s
    · exact hh
    · have he : Ns true = fun y=> -N y := rfl
      rw [he]
      have hNeg : sphereDivergence (fun y=> -N y) q = -sphereDivergence N q := by
        unfold sphereDivergence
        change LinearMap.trace ℝ (LocalAmbient n) (fderiv ℝ (-N) q).toLinearMap - ⟪fderiv ℝ (-N) q q,q⟫_ℝ = _
        rw [fderiv_neg,ContinuousLinearMap.toLinearMap_neg,map_neg,
          neg_apply,inner_neg_left]
        ring
      rw [hNeg,abs_neg]
      exact hh
  let F(s:Bool)(q:LocalAmbient n):LocalAmbient n:=‖W s q‖^2 • Ns s q
  have hW:=actual_chamberGradient_contDiff hf
  have hF (s q)(hq:q∈closure (region M c s)): ContDiffAt ℝ ∞ (F s) q:=by
    have h:=((hW s q hq).inner ℝ (hW s q hq)).smul (hNs s).contDiffAt
    change ContDiffAt ℝ ∞ ((fun y=>‖W s y‖^2) • Ns s) q
    simpa only [W,real_inner_self_eq_norm_sq] using h
  have hFT (s q)(hq:‖q‖=1):⟪q,F s q⟫_ℝ=0:=by
    simp [F,real_inner_smul_right,hNST s q hq]
  have hSt:=integral_sphereRegions_stokes hM hc hF hFT (g:=fun _=>1) contDiff_const
  have hConst : fderiv ℝ (fun _ : LocalAmbient n => (1:ℝ))=0 := by
    funext q
    exact (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) q).fderiv
  simp only [sphereDivergenceTest,hConst,Pi.zero_apply,zero_apply,add_zero,one_mul] at hSt
  let Ω:=sphere (0:LocalAmbient n) 1 \ M
  have hμ : (μHE[n+1] : Measure (LocalAmbient n)).restrict Ω=sphereVolume n:=
    (restrict_sphere_sdiff_hypersurface hM).trans (sphereVolume_eq_hausdorff_restrict n).symm
  have hAEm : ∀ᵐ q∂sphereVolume n,q∈region M c false ∪ region M c true:=by
    rw [←hμ,region_union]
    exact ae_restrict_mem (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
  have hJ : EqOn (sphereRegionJump M c F) (fun q=>‖W false q‖^2+‖W true q‖^2) M:=by
    intro q hq
    have hn:= (outwardSphereNormal_spec hM hc hq).1
    change ⟪F false q-F true q,outwardSphereNormal M c q⟫_ℝ = _
    rw [show F false q=‖W false q‖^2 • N q by rfl,show F true q=‖W true q‖^2 • (-N q) by rfl,
      hNM hq,inner_sub_left,real_inner_smul_left,real_inner_smul_left,inner_neg_left,real_inner_self_eq_norm_sq,hn]
    ring
  rw [setIntegral_congr_fun hM.1.measurableSet hJ] at hSt
  have hEq : ∀ q∈M, ‖surfaceGradient M a q‖^2 ≤ ‖W false q‖^2+‖W true q‖^2:=by
    intro q hq
    let x:RoundSphere n:=⟨q,mem_sphere_zero_iff_norm.mpr (hM.2.2.1 q hq)⟩
    have h:=true_chamber_surface_pair hM hc hf ha ha hTrace (x:=x) hq
    have hqN:q∉region M c false:=fun h=> (region_subset M c false h).2 hq
    have hxM : (x:LocalAmbient n)∈M:=hq
    have hxN : (x:LocalAmbient n)∉region M c false:=hqN
    rw [physicalSurfaceGradient,if_pos hxM,poissonVectorField,glueSphereRegions,
      piecewise_eq_of_notMem _ _ _ hxN,real_inner_self_eq_norm_sq] at h
    change ⟪surfaceGradient M a q,W true q⟫_ℝ = ‖surfaceGradient M a q‖^2 at h
    have hh:‖surfaceGradient M a q‖^2≤‖surfaceGradient M a q‖*‖W true q‖:=by
      rw [←h]
      exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    by_cases hz:‖surfaceGradient M a q‖=0
    · rw [hz,zero_pow (by decide : 2≠0)]
      positivity
    · have hc':‖surfaceGradient M a q‖≤‖W true q‖:=by
        by_contra! hh'
        have hpos : 0<‖surfaceGradient M a q‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
        have hContra:=mul_lt_mul_of_pos_left hh' hpos
        nlinarith [hContra]
      exact (pow_le_pow_left₀ (norm_nonneg _) hc' 2).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hCont (s:Bool):ContinuousOn (W s) (closure (region M c s)):=
    fun q hq=>(hW s q hq).continuousAt.continuousWithinAt
  have hWT (s:Bool):ContinuousOn (W s) M:= (hCont s).mono (by rw [hc.region_closure hM s]; exact subset_union_right)
  have hI₁:Integrable (fun q=>‖W false q‖^2+‖W true q‖^2) (surfaceMeasure M):=
    surface_integrable_of_continuousOn hM ((hWT false).norm.pow 2 |>.add ((hWT true).norm.pow 2))
  have hI₂:=integrable_surfaceGradient_sq hM (ha.of_le (by simp))
  have hLHS : dirichletEnergy M a ≤ ∫ q in M,‖W false q‖^2+‖W true q‖^2 ∂μHE[n]:=by
    apply integral_mono_ae hI₂ hI₁
    exact (ae_restrict_mem hM.1.measurableSet).mono hEq
  let p:=glueSphereRegions M c W
  let Q:=glueSphereRegions M c T
  let G:=glueSphereRegions M c (sphereDivergence ∘ F)
  have hGi:Integrable G (sphereVolume n):=by
    rw [←hμ]
    exact integrableOn_glueSphereRegions hM hc (fun s q hq=>
      (continuousAt_sphereDivergence_of_contDiffAt ((hF s q hq).of_le (by simp))).continuousWithinAt)
  have hPi:Integrable (fun q=>‖p q‖^2) (sphereVolume n):=by
    rw [←hμ]
    exact (memLp_two_iff_integrable_sq_norm (memLp_glueSphereRegions hM hc hCont).aestronglyMeasurable).mp
      (memLp_glueSphereRegions hM hc hCont)
  have hCT(s:Bool):ContinuousOn (T s) (closure (region M c s)):=
    fun q hq=>(continuousAt_covariantCoordinates_local (hW s q hq)).continuousWithinAt
  have hTi:Integrable (fun q=>‖Q q‖^2) (sphereVolume n):=by
    rw [←hμ]
    exact (memLp_two_iff_integrable_sq_norm (memLp_glueSphereRegions hM hc hCT).aestronglyMeasurable).mp
      (memLp_glueSphereRegions hM hc hCT)
  have hUpper : ∀ᵐ q∂sphereVolume n,G q≤(L+K*L)*(‖p q‖^2+‖Q q‖^2):=by
    filter_upwards [hAEm] with q hq
    have hOne(s:Bool)(hs:q∈region M c s):G q≤(L+K*L)*(‖p q‖^2+‖Q q‖^2):=by
      have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp (region_subset M c s hs).1
      change glueSphereRegions M c (sphereDivergence ∘ F) q≤
        (L+K*L)*(‖glueSphereRegions M c W q‖^2+‖glueSphereRegions M c T q‖^2)
      rw [eqOn_glueSphereRegions (sphereDivergence ∘ F) s hs,eqOn_glueSphereRegions W s hs,
        eqOn_glueSphereRegions T s hs]
      exact actual_chamberGradient_sq_divergence_bound (hNs s) (hW s q (subset_closure hs))
        (hNST s q hq1) hK.le hL.le hCov (hNW s q hq1) (hNDiv s q hq1)
    exact hq.elim (hOne false) (hOne true)
  have hInt:=integral_mono_ae hGi ((hPi.add hTi).const_mul (L+K*L)) hUpper
  have hSt' : (∫q,G q ∂sphereVolume n)= ∫q in M,‖W false q‖^2+‖W true q‖^2 ∂μHE[n]:=by
    rw [←hμ]; exact hSt
  rw [hSt',integral_const_mul] at hInt
  rw [show (fun q=>‖p q‖^2)+(fun q=>‖Q q‖^2) = fun q=>‖p q‖^2+‖Q q‖^2 by rfl,integral_add hPi hTi] at hInt
  exact hLHS.trans hInt

end YauGap.Limit
