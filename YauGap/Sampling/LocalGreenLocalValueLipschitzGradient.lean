module

public import YauGap.Sampling.LocalGreenLocalValueInner
public import YauGap.Geometry.ReillyRadialNormalization

/-! # Derivative bound from the true local spherical Lipschitz difference -/

@[expose] public noncomputable section
open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic
variable {n : ℕ}

theorem localChord_radialRetraction_bound {x y:E (n+2)} (hx:‖x‖=1) (hy:y≠0) :
    ‖radialRetraction y-x‖≤2*‖y-x‖ := by
  have hNorm : 0<‖y‖:=norm_pos_iff.mpr hy
  have h : ‖radialRetraction y-y‖=|1-‖y‖| := by
    rw [show radialRetraction y-y=(‖y‖⁻¹-1)•y by rw [sub_smul,one_smul];rfl, norm_smul,Real.norm_eq_abs]
    calc
      _=|‖y‖⁻¹-1| * |‖y‖|:=by rw [abs_of_pos hNorm]
      _=|1-‖y‖|:=by rw [←abs_mul,sub_mul,inv_mul_cancel₀ hNorm.ne',one_mul]
  calc
    _≤‖radialRetraction y-y‖+‖y-x‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
    _≤_:=by rw [h,←hx,abs_sub_comm];linarith [abs_norm_sub_norm_le y x]

theorem localChord_radialRetraction_norm {y:E (n+2)} (hy:y≠0) :
    ‖radialRetraction y‖=1 := by
  rw [radialRetraction,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

/-- No derivative of the bounded remainder is needed. If the
difference of two differentiable ambient functions is locally
Lipschitz on the sphere, its true projected gradient is bounded. -/
theorem localChord_projectedGradient_of_local_sphere_lip {x:E (n+2)} (hx:‖x‖=1)
    (f:E (n+2)→ℝ) (hf:DifferentiableAt ℝ f x)
    {L ρ:ℝ} (hL:0≤L) (hρ:0<ρ)
    (hLip:∀ y∈ball x ρ,‖y‖=1→|f y-f x|≤L*dist y x) :
    ‖sphereProjectedGradient f x‖≤2*L := by
  have hx0:x≠0:=by intro h; simp [h] at hx
  have hNear : ∀ᶠ y in 𝓝 x,y∈ball x (min (ρ/2) (1/2)):=ball_mem_nhds _ (lt_min (half_pos hρ) (by norm_num))
  have hLip' : ∀ᶠ y in 𝓝 x,‖radialExtension f y-radialExtension f x‖≤(2*L)*‖y-x‖ := by
    filter_upwards [hNear] with y hy
    have hD := mem_ball.mp hy
    have hy0 : y≠0:=by
      intro he
      rw [he,dist_zero_left,hx] at hD
      linarith [min_le_right (ρ/2) (1/2:ℝ)]
    have hr := localChord_radialRetraction_bound hx hy0
    have hNorm := localChord_radialRetraction_norm hy0
    have hR : radialRetraction y∈ball x ρ:=by
      rw [mem_ball,dist_eq_norm]
      rw [dist_eq_norm] at hD
      linarith [lt_of_lt_of_le hD (min_le_left (ρ/2) (1/2:ℝ))]
    rw [radialExtension_eq_on_unit f hx,radialExtension,Function.comp_apply,Real.norm_eq_abs]
    exact (hLip _ hR hNorm).trans (by rw [dist_eq_norm]; nlinarith [mul_le_mul_of_nonneg_left hr hL])
  have h := norm_fderiv_le_of_lip' ℝ (by positivity : 0≤2*L) hLip'
  rw [←gradient_radialExtension_eq_sphereProjectedGradient hx hf,gradient,
    LinearIsometryEquiv.norm_map]
  exact h

theorem localChord_projectedGradient_sub_const_mul (a:ℝ) {x:E (n+2)}
    (f g:E (n+2)→ℝ) (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) :
    sphereProjectedGradient (fun y=>a*f y-g y) x =
      a • sphereProjectedGradient f x-sphereProjectedGradient g x := by
  have he : fderiv ℝ (fun y=>a*f y-g y) x = a • fderiv ℝ f x-fderiv ℝ g x := by
    exact ((hf.hasFDerivAt.const_mul a).sub hg.hasFDerivAt).fderiv
  unfold sphereProjectedGradient gradient roundProjection
  rw [he,map_sub,map_smul]
  simp only [inner_sub_left,real_inner_smul_left,smul_sub,sub_smul,mul_smul]
  abel

end YauGap.Sampling
