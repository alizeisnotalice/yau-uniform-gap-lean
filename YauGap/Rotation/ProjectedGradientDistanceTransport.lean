module

public import YauGap.Rotation.ProjectedGradientDistanceClip
public import YauGap.Rotation.ExponentialParallelFormula
public import YauGap.Rotation.ExponentialRotationEnergy

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric YauGap Geometry Sampling Hodge Harmonic NormedSpace
open scoped ContDiff Topology ENNReal NNReal InnerProductSpace
namespace YauGap.Rotation

variable {n:ℕ} {M:Set (E (n+2))}
local notation "V" => E (n+2)
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

theorem radialRetraction_lipschitzOn_half :
    LipschitzOnWith 4 (radialRetraction:V→V) {x | 1/2≤‖x‖} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  change (1/2:ℝ)≤‖x‖ at hx
  change (1/2:ℝ)≤‖y‖ at hy
  have hx₀:0<‖x‖:=(show (0:ℝ)<1/2 by norm_num).trans_le hx
  have hy₀:0<‖y‖:=(show (0:ℝ)<1/2 by norm_num).trans_le hy
  rw [dist_eq_norm,radialRetraction,radialRetraction,
    show ‖x‖⁻¹•x-‖y‖⁻¹•y=‖x‖⁻¹•(x-y)+(‖x‖⁻¹-‖y‖⁻¹)•y by module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hx₀.le)]
  have hh:|‖x‖⁻¹-‖y‖⁻¹| * ‖y‖=|‖y‖-‖x‖| / ‖x‖ := by
    rw [show ‖x‖⁻¹-‖y‖⁻¹=(‖y‖-‖x‖)/(‖x‖*‖y‖) by field_simp [hx₀.ne',hy₀.ne'] <;> ring,
      abs_div,abs_of_nonneg (mul_nonneg hx₀.le hy₀.le)]
    field_simp [hx₀.ne',hy₀.ne']
  rw [hh,inv_mul_eq_div]
  have h1 : ‖x-y‖/‖x‖≤2*‖x-y‖ := by
    apply (div_le_iff₀ hx₀).mpr
    nlinarith [mul_nonneg (norm_nonneg (x-y)) (show 0≤‖x‖-1/2 by linarith [hx])]
  have h2 : |‖y‖-‖x‖| / ‖x‖≤2*‖x-y‖ := by
    rw [abs_sub_comm]
    exact (div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) hx₀.le).trans h1
  change _≤(4:ℝ)*dist x y
  rw [dist_eq_norm]
  linarith

theorem radialGradient_norm_le_of_lipschitz {ψ:V→ℝ} {K:ℝ≥0}
    (hψ:LipschitzWith K ψ) {x:V} (hx:‖x‖=1) :
    ‖gradient (radialExtension ψ) x‖≤4*(K:ℝ) := by
  have hLip := hψ.comp_lipschitzOnWith (radialRetraction_lipschitzOn_half (n:=n))
  have hs:{x:V | 1/2≤‖x‖}∈𝓝 x := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (show (1/2:ℝ)<‖x‖ by rw [hx];norm_num))] with y hy
    exact hy.le
  have h := norm_fderiv_le_of_lipschitzOn ℝ hs hLip
  unfold gradient
  rw [LinearIsometryEquiv.norm_map]
  simpa only [radialExtension,NNReal.coe_mul,NNReal.coe_ofNat,mul_comm] using h

theorem rotated_surfaceTangent (e:V≃ₗᵢ[ℝ]V) (hM:Hypersurface M) {y:V} (hy:y∈M) (z:V) :
    surfaceTangent (e '' M) (e y) (e z)=e (surfaceTangent M y z) := by
  obtain ⟨O,X,hX,u,hu,rfl⟩:=hM.2.2.2.1 y hy
  change surfaceTangent (Set.image e M) ((e∘X) u) (e z)=_
  rw [surfaceTangent_eq_chart (rotated_patch e hX) hu,surfaceTangent_eq_chart hX hu]
  exact rotated_tangent e hX hu z

theorem shortRotation_displacement {t:ℝ} {U:G} (hU:U∈shortRotationBall V t) (z:V) :
    ‖Unitary.linearIsometryEquiv U.1 z-z‖≤t*‖z‖ := by
  have hnorm:‖stabilizerValue 0 U-1‖≤t:=
    (norm_sub_one_le_rotationOperatorDistance hU.1).trans hU.2
  change ‖(stabilizerValue 0 U-1) z‖≤_
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

theorem shortRotation_inverse_displacement {t:ℝ} {U:G} (hU:U∈shortRotationBall V t) (z:V) :
    ‖(Unitary.linearIsometryEquiv U.1).symm z-z‖≤t*‖z‖ := by
  let e:=Unitary.linearIsometryEquiv U.1
  rw [←e.norm_map (e.symm z-z),map_sub,e.apply_symm_apply,norm_sub_rev]
  exact shortRotation_displacement hU z

/-- Movement by the short Haar rotation and true rational parallel
transport differ by O(t) on every actual vector tangent at the rotated
point. The bound uses the operator distance of the very same rotation. -/
theorem shortRotation_parallel_error {t:ℝ} (ht:0≤t) (ht₁:t≤1) {U:G}
    (hU:U∈shortRotationBall V t) (y:S)
    {z:V} (hz:⟪(rotationEvaluation y U:V),z⟫_ℝ=0) :
    ‖directSphereTransport (rotationEvaluation y U:V) (y:V) z-
      (Unitary.linearIsometryEquiv U.1).symm z‖≤3*t*‖z‖ := by
  let x:=rotationEvaluation y U
  have hy:‖(y:V)‖=1:=mem_sphere_zero_iff_norm.mp y.property
  have hx:‖(x:V)‖=1:=mem_sphere_zero_iff_norm.mp x.property
  have hxy:‖(x:V)-(y:V)‖≤t:=by
    have h:=shortRotation_displacement hU (y:V)
    rw [hy,mul_one] at h
    exact h
  have hInner:1≤1+⟪(y:V),(x:V)⟫_ℝ:=by
    have hs:=pow_le_pow_left₀ (norm_nonneg _) (hxy.trans ht₁) 2
    rw [norm_sub_sq_real,hx,hy] at hs
    rw [real_inner_comm]
    linarith
  have hz':|⟪(y:V),z⟫_ℝ|≤t*‖z‖:=by
    rw [←show ⟪(y:V)-(x:V),z⟫_ℝ=⟪(y:V),z⟫_ℝ by rw [inner_sub_left,hz,sub_zero]]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (by rwa [norm_sub_rev]) (norm_nonneg _))
  have hPT:‖directSphereTransport (x:V) (y:V) z-z‖≤2*t*‖z‖:=by
    unfold directSphereTransport
    rw [sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_div,
      abs_of_nonneg (by linarith : 0≤1+⟪(y:V),(x:V)⟫_ℝ)]
    have hco:|⟪(y:V),z⟫_ℝ|/(1+⟪(y:V),(x:V)⟫_ℝ)≤t*‖z‖:=by
      exact (div_le_self (abs_nonneg _) hInner).trans hz'
    have hsum:‖(y:V)+(x:V)‖≤2:=(norm_add_le _ _).trans_eq (by rw [hy,hx];norm_num)
    exact (mul_le_mul hco hsum (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))).trans_eq (by ring)
  have hI:=shortRotation_inverse_displacement hU z
  calc
    _=‖(directSphereTransport (x:V) (y:V) z-z)+(z-(Unitary.linearIsometryEquiv U.1).symm z)‖:=by congr 1;abel
    _≤_ := (norm_add_le _ _).trans (by rw [norm_sub_rev z]; linarith)

end YauGap.Rotation
