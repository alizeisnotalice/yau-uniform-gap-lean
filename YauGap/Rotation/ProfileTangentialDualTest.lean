module
public import YauGap.Rotation.ProfileTangentialDualKernel
public import YauGap.Rotation.ProjectorVariableActualC1Jet

@[expose] public noncomputable section
set_option maxHeartbeats 300000
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling YauGap.Harmonic
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Actual ambient test produced by the truncated signed kernel applied to
the genuine surface L² test, restricted to the original output patch. -/
def profileFarDualTest (M P:Set V)(weight t δ:ℝ)(k:ℝ→ℝ)(Z:V→V)(y:V):V:=
  ∫ x,profileFarDualKernel weight t δ k x y (Z x)∂(surfaceMeasure M).restrict P

theorem profileFarDualTest_C1 {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)
    {weight t δ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hδ:0<δ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {Z:V→V}(hZ:ContDiff ℝ 1 Z):
    ContDiff ℝ 1 (profileFarDualTest M P weight t δ k Z):=by
  let F (y x:V):V:=profileFarDualKernel weight t δ k x y (Z x)
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hF:ContDiff ℝ 1 F.uncurry:=profileFarDualKernel_C1 hw ht htπ hδ hI hZ
  have hFin:(μHE[n]:Measure V) (P∩M)≠⊤:=by
    have hh:μHE[n] M≠⊤:=by simpa [surfaceMeasure] using measure_ne_top (surfaceMeasure M) univ
    exact (measure_mono inter_subset_right).trans_lt hh.lt_top |>.ne
  have hh:=hF.parametric_integral hM.1 (inter_subset_right : P∩M⊆M) hFin
  change ContDiff ℝ 1 (fun y=>∫ x,F y x∂(surfaceMeasure M).restrict P)
  rw [surfaceMeasure,Measure.restrict_restrict hP]
  exact hh

theorem profileFarDualTest_integral_deriv {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)
    {weight t δ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hδ:0<δ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {Z:V→V}(hZ:ContDiff ℝ 1 Z)(y w:V):
    Integrable (fun x=>fderiv ℝ (fun q=>profileFarDualKernel weight t δ k x q (Z x)) y w)
      ((surfaceMeasure M).restrict P) ∧
    fderiv ℝ (profileFarDualTest M P weight t δ k Z) y w=
      ∫ x,fderiv ℝ (fun q=>profileFarDualKernel weight t δ k x q (Z x)) y w∂(surfaceMeasure M).restrict P:=by
  let F (q x:V):V:=profileFarDualKernel weight t δ k x q (Z x)
  let μ:Measure V:=(surfaceMeasure M).restrict P
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hF:ContDiff ℝ 1 F.uncurry:=profileFarDualKernel_C1 hw ht htπ hδ hI hZ
  have hFin:(μHE[n]:Measure V) (P∩M)≠⊤:=by
    have hh:μHE[n] M≠⊤:=by simpa [surfaceMeasure] using measure_ne_top (surfaceMeasure M) univ
    exact (measure_mono inter_subset_right).trans_lt hh.lt_top |>.ne
  have hD:=hasFDerivAt_integral_of_contDiffOn (μ:=(μHE[n]:Measure V)) (f:=F) (x₀:=y)
    (ball_mem_nhds y zero_lt_one) hM.1 hFin (inter_subset_right : P∩M⊆M)
    (hF.contDiffOn : ContDiffOn ℝ 1 F.uncurry (ball y 1 ×ˢ M))
  have hD':HasFDerivAt (profileFarDualTest M P weight t δ k Z)
      (∫ x,fderiv ℝ (fun q=>F q x) y∂μ) y:=by
    change HasFDerivAt (fun q=>∫ x,F q x∂μ) _ y
    dsimp only [μ,surfaceMeasure]
    rw [Measure.restrict_restrict hP]
    exact hD
  let I := ContinuousLinearMap.inl ℝ V V
  have hCi:Continuous (fun x:V=>(fderiv ℝ F.uncurry (y,x)).comp I):=
    ((hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have hE(x:V):fderiv ℝ (fun q=>F q x) y=(fderiv ℝ F.uncurry (y,x)).comp I:=by
    have hP : HasFDerivAt (fun q:V=>(q,x)) I y:=by
      convert (hasFDerivAt_id y).prodMk (hasFDerivAt_const (𝕜:=ℝ) x y) using 1 <;> rfl
    exact ((hF.differentiable_one (y,x)).hasFDerivAt.comp y hP).fderiv
  have hC:ContinuousOn (fun x=>fderiv ℝ (fun q=>F q x) y) M:=by
    simp_rw [hE]
    exact hCi.continuousOn
  have hDI:Integrable (fun x=>fderiv ℝ (fun q=>F q x) y) μ:=by
    have hh:=hC.integrableOn_compact (μ:=surfaceMeasure M) hM.1
    have hh':Integrable (fun x=>fderiv ℝ (fun q=>F q x) y) (surfaceMeasure M):=by
      simpa only [IntegrableOn,surfaceMeasure,Measure.restrict_restrict hM.1.measurableSet,inter_self] using hh
    exact hh'.restrict
  let L:=(ContinuousLinearMap.apply ℝ V w : (V →L[ℝ] V) →L[ℝ] V)
  change Integrable (fun x=>L (fderiv ℝ (fun q=>F q x) y)) μ ∧
    L (fderiv ℝ (profileFarDualTest M P weight t δ k Z) y)=_
  refine ⟨L.integrable_comp hDI,?_⟩
  rw [hD'.fderiv]
  exact (L.integral_comp_comm hDI).symm

def profileFarLocalMass (M P:Set V)(t:ℝ)(Z:V→V)(y:V):ℝ:=
  ∫ x in ball y t,‖Z x‖∂(surfaceMeasure M).restrict P

theorem profileFarLocalMass_nonneg (M P:Set V)(t:ℝ)(Z:V→V)(y:V):
    0≤profileFarLocalMass M P t Z y:=integral_nonneg fun x=>norm_nonneg _

/-- Literal test size and tangential derivative bounds, with the actual
local surface L¹ mass of the arbitrary test as the right-hand side. -/
theorem profileFarDualTest_pointwise {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)
    {weight t δ D E B:ℝ}{k:ℝ→ℝ}(hn:2≤n)
    (hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hδ:0<δ)(hδ1:δ≤1)
    (hD:0≤D)(hE:0≤E)(hB:0≤B)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀ l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    (hDer:∀ s,|deriv Real.smoothTransition s|≤B)
    {Z:V→V}(hZ:ContDiff ℝ 1 Z){y:V}(hy:‖y‖=1)(w:V)(hwT:⟪y,w⟫_ℝ=0):
    ‖profileFarDualTest M P weight t δ k Z y‖≤(3*D/δ^(n-1))*profileFarLocalMass M P t Z y ∧
    ‖fderiv ℝ (profileFarDualTest M P weight t δ k Z) y w‖≤
      ((3*(2*B*D+E)+4*D)/δ^n)*‖w‖*profileFarLocalMass M P t Z y:=by
  let μ:Measure V:=(surfaceMeasure M).restrict P
  let m:=profileFarLocalMass M P t Z y
  let A:=3*D/δ^(n-1)
  let C:=(3*(2*B*D+E)+4*D)/δ^n
  have hZint:Integrable (fun x=>‖Z x‖) μ:=
    (surface_integrable_of_continuousOn hM hZ.continuous.norm.continuousOn).restrict
  have hKc:ContinuousOn (fun x=>profileFarDualKernel weight t δ k x y (Z x)) M:=
    ((profileFarDualKernel_C1 hw ht htπ hδ hI hZ).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hKI:Integrable (fun x=>profileFarDualKernel weight t δ k x y (Z x)) μ:=by
    letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
    have hh:=hKc.integrableOn_compact (μ:=surfaceMeasure M) hM.1
    have hh':Integrable (fun x=>profileFarDualKernel weight t δ k x y (Z x)) (surfaceMeasure M):=by
      simpa only [IntegrableOn,surfaceMeasure,Measure.restrict_restrict hM.1.measurableSet,inter_self] using hh
    exact hh'.restrict
  have hMems:∀ᵐ x∂μ,x∈M:=ae_restrict_of_ae (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)
  constructor
  · change ‖∫ x,profileFarDualKernel weight t δ k x y (Z x)∂μ‖≤A*m
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _≤∫ x,(ball y t).indicator (fun x=>A*‖Z x‖) x∂μ:=by
        apply integral_mono_ae hKI.norm ((hZint.const_mul A).indicator measurableSet_ball)
        filter_upwards [hMems] with x hx
        by_cases h:dist x y<t
        · have hIn:x∈ball y t:=mem_ball.mpr h
          rw [indicator_of_mem hIn]
          exact (profileFarDualKernel_size_deriv hn hw ht htπ hδ hδ1 hD hE hB hI hK hKd hDer
            (hM.2.2.1 x hx) hy (Z x) w hwT).1
        · have hOut:x∉ball y t:=fun hIn=>h (mem_ball.mp hIn)
          rw [indicator_of_notMem hOut,profileFarDualKernel_zero htπ
            ((le_of_not_gt h).trans (profileFar_chord_le_angle (hM.2.2.1 x hx) hy)),norm_zero]
      _=_:=by rw [integral_indicator measurableSet_ball,integral_const_mul];rfl
  · obtain ⟨hDI,hDerEq⟩:=profileFarDualTest_integral_deriv hM hP hw ht htπ hδ hI hZ y w
    rw [hDerEq]
    refine (norm_integral_le_integral_norm _).trans ?_
    change (∫ x,‖fderiv ℝ (fun q=>profileFarDualKernel weight t δ k x q (Z x)) y w‖∂μ)≤C*‖w‖*m
    calc
      _≤∫ x,(ball y t).indicator (fun x=>(C*‖w‖)*‖Z x‖) x∂μ:=by
        apply integral_mono_ae hDI.norm ((hZint.const_mul (C*‖w‖)).indicator measurableSet_ball)
        filter_upwards [hMems] with x hx
        by_cases h:dist x y<t
        · rw [indicator_of_mem (mem_ball.mpr h)]
          exact ((profileFarDualKernel_size_deriv hn hw ht htπ hδ hδ1 hD hE hB hI hK hKd hDer
            (hM.2.2.1 x hx) hy (Z x) w hwT).2).trans_eq (by ring)
        · rw [indicator_of_notMem (fun hIn=>h (mem_ball.mp hIn)),profileFarDualKernel_deriv_zero hw ht htπ hδ hI
            ((le_of_not_gt h).trans (profileFar_chord_le_angle (hM.2.2.1 x hx) hy)),norm_zero]
      _=_:=by rw [integral_indicator measurableSet_ball,integral_const_mul]; rfl

end YauGap.Rotation
