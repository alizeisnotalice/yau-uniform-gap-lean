module
public import YauGap.Rotation.ProfileTangentialDualNear
public import YauGap.Rotation.ProfileTangentialDualScaledMeasure

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

def profileNearPrimalScaled (M P:Set V)(c weight t δ:ℝ)(k:ℝ→ℝ)(W:V→V)(x:V):V:=
  ∫ y,((1-profileFarCutoff δ ⟪x,y⟫_ℝ)*wedgeActualGreen weight t k x y)•
    profileTangentialTransport x y (W y)∂(ENNReal.ofReal c•surfaceMeasure M).restrict P

def profileFarPrimalScaled (M P:Set V)(c weight t δ:ℝ)(k:ℝ→ℝ)(W:V→V)(x:V):V:=
  ∫ y,profileFarAngle n weight t δ k ⟪x,y⟫_ℝ•
    profileTangentialTransport x y (W y)∂(ENNReal.ofReal c•surfaceMeasure M).restrict P

theorem profileNearPrimalScaled_eq (M P:Set V){c:ℝ}(hc:0≤c)(weight t δ:ℝ)(k:ℝ→ℝ)(W:V→V):
    profileNearPrimalScaled M P c weight t δ k W=fun x=>c•profileNearPrimal M P weight t δ k W x:=by
  funext x
  unfold profileNearPrimalScaled profileNearPrimal
  rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal hc]

theorem profileFarPrimalScaled_eq (M P:Set V){c:ℝ}(hc:0≤c)(weight t δ:ℝ)(k:ℝ→ℝ)(W:V→V):
    profileFarPrimalScaled M P c weight t δ k W=fun x=>c•profileFarPrimal M P weight t δ k W x:=by
  funext x
  unfold profileFarPrimalScaled profileFarPrimal
  rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal hc]

theorem profileFar_signed_adjoint_scaled {M P Q:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)(hQ:MeasurableSet Q)
    {c weight t δ:ℝ}{k:ℝ→ℝ}(hc:0≤c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hδ:0<δ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {W Z:V→V}(hW:ContinuousOn W M)(hZ:ContDiff ℝ 1 Z):
    (∫ x,⟪profileFarPrimalScaled M P c weight t δ k W x,Z x⟫_ℝ∂(ENNReal.ofReal c•surfaceMeasure M).restrict Q)=
      ∫ y,⟪W y,profileFarDualTestScaled M Q c weight t δ k Z y⟫_ℝ∂(ENNReal.ofReal c•surfaceMeasure M).restrict P:=by
  rw [profileFarPrimalScaled_eq M P hc,profileFarDualTestScaled_eq M Q hc]
  simp only [real_inner_smul_left,real_inner_smul_right,Measure.restrict_smul,integral_smul_measure,
    ENNReal.toReal_ofReal hc,smul_eq_mul,integral_const_mul]
  rw [profileFar_signed_adjoint hM hP hQ hw ht htπ hδ hI hW hZ]

/-- Positive physical area scaling cancels exactly in the near-diagonal
surface Schur squared norm inequality. -/
theorem profileNearPrimalScaled_schur {M P Q:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c weight t δ D κ C:ℝ}{k:ℝ→ℝ}(hc:0<c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hδ:0<δ)(hD:0≤D)(hκ:0≤κ)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {W:V→V}(hW:ContinuousOn W M)
    (hRow:∀ x s,0<s→s≤max t (2*δ)→((ENNReal.ofReal c•surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n))
    (hCol:∀ y s,0<s→s≤2*δ→((ENNReal.ofReal c•surfaceMeasure M).restrict Q) (ball y s)≤ENNReal.ofReal (C*s^n)):
    (∫⁻ x,ENNReal.ofReal ‖profileNearPrimalScaled M P c weight t δ k W x‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict Q)≤
      ENNReal.ofReal ((3*D)^2*(4*(2:ℝ)^(n-1)*δ)^2*κ*C)*
      (∫⁻ y,ENNReal.ofReal ‖W y‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict P):=by
  have hR₀(x:V)(s:ℝ)(hs:0<s)(hst:s≤max t (2*δ)):
      ((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal ((κ/c)*s^n):=by
    have hh:=hRow x s hs hst
    rw [Measure.restrict_smul,Measure.smul_apply] at hh
    have he:ENNReal.ofReal c*ENNReal.ofReal ((κ/c)*s^n)=ENNReal.ofReal (κ*s^n):=by
      rw [←ENNReal.ofReal_mul hc.le];congr 1;field_simp [hc.ne'] <;> ring
    rw [←he] at hh
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp hh
  have hC₀(y:V)(s:ℝ)(hs:0<s)(hst:s≤2*δ):
      ((surfaceMeasure M).restrict Q) (ball y s)≤ENNReal.ofReal ((C/c)*s^n):=by
    have hh:=hCol y s hs hst
    rw [Measure.restrict_smul,Measure.smul_apply] at hh
    have he:ENNReal.ofReal c*ENNReal.ofReal ((C/c)*s^n)=ENNReal.ofReal (C*s^n):=by
      rw [←ENNReal.ofReal_mul hc.le];congr 1;field_simp [hc.ne'] <;> ring
    rw [←he] at hh
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp hh
  have h:=profileNearPrimal_schur hM hn hw ht htπ hδ hD (div_nonneg hκ hc.le) (div_nonneg hC hc.le) hI hK hW hR₀ hC₀
  rw [profileNearPrimalScaled_eq M P hc.le]
  simp_rw [norm_smul,Real.norm_eq_abs c,abs_of_nonneg hc.le,ENNReal.ofReal_mul hc.le,mul_pow]
  rw [Measure.restrict_smul,Measure.restrict_smul,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_const_mul' _ _ (by simp),smul_eq_mul,smul_eq_mul,←mul_assoc]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [←mul_assoc,←mul_assoc,←ENNReal.ofReal_pow hc.le,←ENNReal.ofReal_mul hc.le,
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  congr 1;congr 1
  field_simp [hc.ne'] <;> ring

end YauGap.Rotation
