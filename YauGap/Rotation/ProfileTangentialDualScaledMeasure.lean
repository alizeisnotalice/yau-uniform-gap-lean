module
public import YauGap.Rotation.ProfileTangentialDualScale
public import YauGap.Rotation.ProjectorVariableActualC1Finite

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling YauGap.Harmonic
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

def profileFarDualTestScaled (M P:Set V)(c weight t δ:ℝ)(k:ℝ→ℝ)(Z:V→V)(y:V):V:=
  ∫ x,profileFarDualKernel weight t δ k x y (Z x)∂(ENNReal.ofReal c•surfaceMeasure M).restrict P

theorem profileFarDualKernel_smul (weight t δ a:ℝ)(k:ℝ→ℝ)(x y v:V):
    profileFarDualKernel weight t δ k x y (a•v)=a•profileFarDualKernel weight t δ k x y v:=by
  unfold profileFarDualKernel profileTangentialAdjoint wedgeTransportCoeff
  simp only [real_inner_smul_left,←mul_add,mul_div_assoc,smul_sub,smul_smul]
  module

theorem profileFarDualTest_smul (M P:Set V)(weight t δ a:ℝ)(k:ℝ→ℝ)(Z:V→V):
    profileFarDualTest M P weight t δ k (fun x=>a•Z x)=fun y=>a•profileFarDualTest M P weight t δ k Z y:=by
  funext y
  unfold profileFarDualTest
  simp_rw [profileFarDualKernel_smul]
  exact integral_smul _ _

theorem profileFarDualTestScaled_eq (M P:Set V){c:ℝ}(hc:0≤c)(weight t δ:ℝ)(k:ℝ→ℝ)(Z:V→V):
    profileFarDualTestScaled M P c weight t δ k Z=fun y=>c•profileFarDualTest M P weight t δ k Z y:=by
  funext y
  unfold profileFarDualTestScaled profileFarDualTest
  rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal hc]

/-- Exact selected measure scaling; the normalization of the surface L²
test and the real physical area factor cancel in the Schur budget. -/
theorem profileFarDualTest_scaled_measure_budget {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)
    {c weight r ε b D E B σ Vc:ℝ}{k:ℝ→ℝ}(hn:2≤n)(hc:0<c)
    (hw:0<weight)(hr:0<r)(hr1:r≤1)(hε:0<ε)(hε1:ε≤1)(hb:0<b)(htπ:b*r≤π/2)
    (hD:0≤D)(hE:0≤E)(hB:0≤B)(hσ:0<σ)(hVc:0≤Vc)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 (b*r)))
    (hK:∀ l∈Ioo 0 (b*r),|radialCompactGreen n weight (b*r) k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀ l∈Ioo 0 (b*r),|deriv (radialCompactGreen n weight (b*r) k) l|≤E/l^n)
    (hDer:∀ s,|deriv Real.smoothTransition s|≤B)
    {Z:V→V}(hZ:ContDiff ℝ 1 Z)
    (hZunit:(∫ x,‖Z x‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict P)≤1)
    (hRow:∀ y,((ENNReal.ofReal c•surfaceMeasure M).restrict P) (ball y (b*r))≤ENNReal.ofReal ((σ/r)*(b*r)^n))
    (hCol:∀ x,sphereVolume n (ball x (b*r))≤ENNReal.ofReal (Vc*(b*r)^(n+1))):
    let Y:=profileFarDualTestScaled M P c weight (b*r) (ε*r) k Z
    let A₀:=3*D/ε^(n-1)
    let C₀:=(3*(2*B*D+E)+4*D)/ε^n
    let R₀:=Vc*b^(2*n+1)
    ContDiff ℝ 1 Y ∧
    (∫ y,‖radialTangentField Y y‖^2∂sphereVolume n)≤(4*A₀^2*R₀)*σ*r^2 ∧
    (∫ y,covariantEnergy Y y∂sphereVolume n)≤((n+2:ℝ)^2*(4*C₀+2*A₀)^2*R₀)*σ:=by
  dsimp only
  let Y:=profileFarDualTestScaled M P c weight (b*r) (ε*r) k Z
  let Z₀(x:V):V:=Real.sqrt c•Z x
  let Y₀:=profileFarDualTest M P weight (b*r) (ε*r) k Z₀
  let A₀:=3*D/ε^(n-1)
  let C₀:=(3*(2*B*D+E)+4*D)/ε^n
  let R₀:=Vc*b^(2*n+1)
  have hZ₀:ContDiff ℝ 1 Z₀:=by
    change ContDiff ℝ 1 (fun x=>Real.sqrt c•Z x)
    exact (contDiff_const (c:=Real.sqrt c)).smul hZ
  have hY₀:=profileFarDualTest_C1 hM hP hw (mul_pos hb hr) htπ (mul_pos hε hr) hI hZ₀
  have hY:Y=fun y=>Real.sqrt c•Y₀ y:=by
    unfold Y Y₀ Z₀
    rw [profileFarDualTestScaled_eq M P hc.le,profileFarDualTest_smul]
    funext y;rw [smul_smul,←pow_two,Real.sq_sqrt hc.le]
  have hZunit₀:(∫ x,‖Z₀ x‖^2∂(surfaceMeasure M).restrict P)≤1:=by
    rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul] at hZunit
    simp_rw [Z₀,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hc.le]
    rw [integral_const_mul]
    exact hZunit
  have hRow₀(y:V):((surfaceMeasure M).restrict P) (ball y (b*r))≤
      ENNReal.ofReal (((σ/c)/r)*(b*r)^n):=by
    have hh:=hRow y
    rw [Measure.restrict_smul,Measure.smul_apply] at hh
    have he:ENNReal.ofReal c*ENNReal.ofReal (((σ/c)/r)*(b*r)^n)=
        ENNReal.ofReal ((σ/r)*(b*r)^n):=by
      rw [←ENNReal.ofReal_mul hc.le];congr 1; field_simp [hc.ne',hr.ne'] <;> ring
    rw [←he] at hh
    exact (ENNReal.mul_le_mul_iff_right ((ENNReal.ofReal_pos.mpr hc).ne') ENNReal.ofReal_ne_top).mp hh
  have hB:=profileFarDualTest_scaled_budget hM hP hn hw hr hr1 hε hε1 hb htπ hD hE hB
    (div_pos hσ hc) hVc hI hK hKd hDer hZ₀ hZunit₀ hRow₀ hCol
  change (∫ y,‖radialTangentField Y₀ y‖^2∂sphereVolume n)≤(4*A₀^2*R₀)*(σ/c)*r^2 ∧
    (∫ y,covariantEnergy Y₀ y∂sphereVolume n)≤((n+2:ℝ)^2*(4*C₀+2*A₀)^2*R₀)*(σ/c) at hB
  have hYC:ContDiff ℝ 1 Y:=by rw [hY];exact (contDiff_const (c:=Real.sqrt c)).smul hY₀
  have hOn:∀ᵐ y∂sphereVolume n,‖y‖=1:=by
    change ∀ᵐ y∂(μHE[n+1]:Measure V).restrict (unitSphere n),y∈unitSphere n
    exact ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hVeq(y:V):‖radialTangentField Y y‖^2=c*‖radialTangentField Y₀ y‖^2:=by
    rw [hY,poissonTensor_radial_const_smul,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hc.le]
  have hCe:∀ᵐ y∂sphereVolume n,covariantEnergy Y y=c*covariantEnergy Y₀ y:=by
    filter_upwards [hOn] with y hy
    have he:oneFormJetRep Y y=Real.sqrt c•oneFormJetRep Y₀ y:=by
      rw [hY,projectorVariable_C1_jet_smul hY₀ _ hy]
    have h:=congrArg (fun z:OneFormJet n=>‖z‖^2) he
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hc.le,
      oneFormJetRep_norm_sq,oneFormJetRep_norm_sq,hVeq y] at h
    linarith
  refine ⟨hYC,?_⟩
  constructor
  · change (∫ y,‖radialTangentField Y y‖^2∂sphereVolume n)≤(4*A₀^2*R₀)*σ*r^2
    simp_rw [hVeq,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hB.1 hc.le).trans_eq (by field_simp [hc.ne'] <;> ring)
  · change (∫ y,covariantEnergy Y y∂sphereVolume n)≤((n+2:ℝ)^2*(4*C₀+2*A₀)^2*R₀)*σ
    rw [integral_congr_ae hCe,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hB.2 hc.le).trans_eq (by field_simp [hc.ne'] <;> ring)

end YauGap.Rotation
