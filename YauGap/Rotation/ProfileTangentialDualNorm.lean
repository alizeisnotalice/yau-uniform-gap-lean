module
public import YauGap.Rotation.ProfileTangentialDualSchur

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling YauGap.Harmonic
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem profileFarLocalMass_real_schur {M P:Set V}(hM:Hypersurface M)
    {t κ C:ℝ}(ht:0<t)(hκ:0≤κ)(hC:0≤C)
    {Z:V→V}(hZ:ContDiff ℝ 1 Z)
    (hRow:∀ y,((surfaceMeasure M).restrict P) (ball y t)≤ENNReal.ofReal (κ*t^n))
    (hCol:∀ x,sphereVolume n (ball x t)≤ENNReal.ofReal (C*t^(n+1))):
    Integrable (fun y=>profileFarLocalMass M P t Z y^2) (sphereVolume n) ∧
    (∫ y,profileFarLocalMass M P t Z y^2∂sphereVolume n)≤
      κ*C*t^(2*n+1)*(∫ x,‖Z x‖^2∂(surfaceMeasure M).restrict P):=by
  let μ:Measure V:=(surfaceMeasure M).restrict P
  let ν:=sphereVolume n
  let m:=profileFarLocalMass M P t Z
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure ν:=finite_sphereVolume n
  have hZI:Integrable (fun x=>‖Z x‖^2) μ:=
    (surface_integrable_of_continuousOn hM (hZ.continuous.norm.pow 2).continuousOn).restrict
  have hL:=profileFarLocalMass_schur hM ht hκ hC hZ hRow hCol
  have hMe:Measurable (fun y=>∫⁻ x,profileBallKernel t y x*ENNReal.ofReal ‖Z x‖∂μ):=
    ((profileBallKernel_measurable t).mul (hZ.continuous.norm.measurable.ennreal_ofReal.comp measurable_snd)).lintegral_prod_right'
  have hm:Measurable m:=by
    have he:m=fun y=>(∫⁻ x,profileBallKernel t y x*ENNReal.ofReal ‖Z x‖∂μ).toReal:=by
      funext y
      rw [←profileFarLocalMass_lintegral hM hZ t y,ENNReal.toReal_ofReal (profileFarLocalMass_nonneg _ _ _ _ _)]
    rw [he];exact hMe.ennreal_toReal
  have hMI:Integrable (fun y=>m y^2) ν:=by
    refine ⟨(hm.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    change (∫⁻ y,ENNReal.ofReal ‖m y^2‖∂ν)<⊤
    have he(y:V):ENNReal.ofReal ‖m y^2‖=(ENNReal.ofReal (m y))^2:=by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),ENNReal.ofReal_pow (profileFarLocalMass_nonneg _ _ _ _ _)]
    simp_rw [he]
    have hZi:(∫⁻ x,ENNReal.ofReal ‖Z x‖^2∂μ)<⊤:=by
      simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)]
      rw [←ofReal_integral_eq_lintegral_ofReal hZI (ae_of_all _ fun _=>sq_nonneg _)]
      exact ENNReal.ofReal_lt_top
    exact hL.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZi)
  refine ⟨hMI,?_⟩
  have hmN:∀ y,0≤m y:=fun y=>profileFarLocalMass_nonneg _ _ _ _ _
  have hB:ENNReal.ofReal (∫ y,m y^2∂ν)≤
      ENNReal.ofReal (κ*C*t^(2*n+1)*(∫ x,‖Z x‖^2∂μ)):=by
    rw [ofReal_integral_eq_lintegral_ofReal hMI (ae_of_all _ fun _=>sq_nonneg _),
      ENNReal.ofReal_mul (by positivity)]
    simp_rw [ENNReal.ofReal_pow (hmN _)]
    have hZEq:=ofReal_integral_eq_lintegral_ofReal hZI (ae_of_all _ fun _=>sq_nonneg _)
    rw [hZEq]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _)]
    exact hL
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hB

/-- Exact physical volume L² and covariant gradient budgets for the
truncated dual, with the original surface L² norm on the right. -/
theorem profileFarDualTest_norm_budget {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)
    {weight t δ D E B κ Vc:ℝ}{k:ℝ→ℝ}(hn:2≤n)
    (hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hδ:0<δ)(hδ1:δ≤1)
    (hD:0≤D)(hE:0≤E)(hB:0≤B)(hκ:0≤κ)(hVc:0≤Vc)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀ l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    (hDer:∀ s,|deriv Real.smoothTransition s|≤B)
    {Z:V→V}(hZ:ContDiff ℝ 1 Z)
    (hRow:∀ y,((surfaceMeasure M).restrict P) (ball y t)≤ENNReal.ofReal (κ*t^n))
    (hCol:∀ x,sphereVolume n (ball x t)≤ENNReal.ofReal (Vc*t^(n+1))):
    let Y:=profileFarDualTest M P weight t δ k Z
    let A:=3*D/δ^(n-1)
    let C:=(3*(2*B*D+E)+4*D)/δ^n
    let R:=κ*Vc*t^(2*n+1)*(∫ x,‖Z x‖^2∂(surfaceMeasure M).restrict P)
    (∫ y,‖radialTangentField Y y‖^2∂sphereVolume n)≤4*A^2*R ∧
    (∫ y,covariantEnergy Y y∂sphereVolume n)≤(n+2:ℝ)^2*(4*C+2*A)^2*R:=by
  dsimp only
  let Y:=profileFarDualTest M P weight t δ k Z
  let ν:=sphereVolume n
  let m:=profileFarLocalMass M P t Z
  let A:=3*D/δ^(n-1)
  let C:=(3*(2*B*D+E)+4*D)/δ^n
  let S:ℝ:=4*A^2
  let T:ℝ:=(n+2:ℝ)^2*(4*C+2*A)^2
  let R:ℝ:=κ*Vc*t^(2*n+1)*(∫ x,‖Z x‖^2∂(surfaceMeasure M).restrict P)
  have hMI:=profileFarLocalMass_real_schur hM ht hκ hVc hZ hRow hCol
  have hMInt:Integrable (fun y=>m y^2) ν:=hMI.1
  have hMbound:(∫ y,m y^2∂ν)≤R:=hMI.2
  have hY:=profileFarDualTest_C1 hM hP hw ht htπ hδ hI hZ
  have hOn:∀ᵐ y∂ν,‖y‖=1:=by
    have hh:∀ᵐ y∂sphereVolume n,y∈unitSphere n:=by
      change ∀ᵐ y∂(μHE[n+1]:Measure V).restrict (unitSphere n),y∈unitSphere n
      exact ae_restrict_mem (isCompact_unitSphere n).measurableSet
    exact hh
  have hCj:=projectorVariable_C1_jet_continuous hY
  have hSphere:unitSphere n=sphere (0:V) 1:=by ext q; simp [unitSphere]
  have hCV:ContinuousOn (fun y=>‖radialTangentField Y y‖^2) (unitSphere n):=by
    have hc:=((WithLp.fstL 2 ℝ V (CovariantTensor n)).continuous.comp_continuousOn hCj).norm.pow 2
    rw [hSphere]
    apply hc.congr
    intro y hy
    rfl
  have hCT:ContinuousOn (covariantEnergy Y) (unitSphere n):=by
    have hc:=((WithLp.sndL 2 ℝ V (CovariantTensor n)).continuous.comp_continuousOn hCj).norm.pow 2
    rw [hSphere]
    apply hc.congr
    intro y hy
    exact (covariantCoordinates_norm_sq (covariantDerivative Y y)).symm
  have hVI:Integrable (fun y=>‖radialTangentField Y y‖^2) ν:=by
    rw [show ν=(μHE[n+1]:Measure V).restrict (unitSphere n) from (sphereVolume_eq_hausdorff_restrict n).trans (by rw [hSphere])]
    exact hCV.integrableOn_of_subset_isCompact (isCompact_unitSphere n) (isCompact_unitSphere n).measurableSet Subset.rfl (by rw [hSphere]; exact measure_unitSphere_ne_top)
  have hTI:Integrable (covariantEnergy Y) ν:=by
    rw [show ν=(μHE[n+1]:Measure V).restrict (unitSphere n) from (sphereVolume_eq_hausdorff_restrict n).trans (by rw [hSphere])]
    exact hCT.integrableOn_of_subset_isCompact (isCompact_unitSphere n) (isCompact_unitSphere n).measurableSet Subset.rfl (by rw [hSphere]; exact measure_unitSphere_ne_top)
  have hPt:∀ᵐ y∂ν,‖radialTangentField Y y‖^2≤S*m y^2∧covariantEnergy Y y≤T*m y^2:=by
    filter_upwards [hOn] with y hy
    exact profileFarDualTest_jet_pointwise hM hP hn hw ht htπ hδ hδ1 hD hE hB hI hK hKd hDer hZ hy
  constructor
  · calc
      _≤∫ y,S*m y^2∂ν:=integral_mono_ae hVI (hMInt.const_mul _) (hPt.mono fun _ h=>h.1)
      _≤S*R:=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left hMbound (by dsimp[S];positivity)
  · calc
      _≤∫ y,T*m y^2∂ν:=integral_mono_ae hTI (hMInt.const_mul _) (hPt.mono fun _ h=>h.2)
      _≤T*R:=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left hMbound (by dsimp[T];positivity)

end YauGap.Rotation
