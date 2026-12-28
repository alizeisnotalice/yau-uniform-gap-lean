module
public import YauGap.Rotation.ProjectedGradientRegularScalarJump
public import YauGap.Spectral.UnmaskedMajorant
public import YauGap.Normal.Monotone
public import YauGap.Sampling.LocalConformalGluedCutoff
public import YauGap.Sampling.LocalKernelYoung

@[expose] public noncomputable section
open scoped ENNReal Topology ContDiff InnerProductSpace Classical
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation
open Geometry Harmonic Hodge Separation Sampling Spectral Limit Poincare

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n→Bool}

theorem projectedRegular_abs_deriv_bound {ε : ℝ} (hε : 0<ε) (t : ℝ) :
    |deriv (unmaskedPositiveScalar ε) t|≤1 := by
  rw [(unmaskedPositiveScalar_deriv hε t).deriv,abs_div,abs_of_pos (unmaskedPositiveScalar_bounds hε t).1]
  exact (div_le_one₀ (unmaskedPositiveScalar_bounds hε t).1).2 (unmaskedPositiveScalar_bounds hε t).2.1

theorem projectedRegular_abs_lipschitz {ε : ℝ} (hε : 0<ε) (t s : ℝ) :
    |unmaskedPositiveScalar ε t-unmaskedPositiveScalar ε s|≤|t-s| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s:=univ)
    (fun x _=>(unmaskedPositiveScalar_smooth hε).differentiable (by simp) x)
    (fun x _=>by rw [Real.norm_eq_abs];exact projectedRegular_abs_deriv_bound hε x)
    convex_univ (mem_univ s) (mem_univ t)
  simpa only [Real.norm_eq_abs,one_mul] using h

theorem projectedRegular_abs_gradient_le (F : E (n+2)→ℝ) (hF : ContDiff ℝ ∞ F)
    (u : ℝ) {ε : ℝ} (hε : 0<ε) (y : E (n+2)) :
    ‖roundGradient (fun y=>unmaskedPositiveScalar ε (F y-u)) y‖≤‖roundGradient F y‖ := by
  let Z:=fun y=>F y-u
  have hZ : ContDiff ℝ ∞ Z:=hF.sub contDiff_const
  change ‖roundGradient (unmaskedPositiveScalar ε ∘ Z) y‖≤_
  rw [YauGap.Normal.roundGradient_comp ((unmaskedPositiveScalar_smooth hε).differentiable (by simp))
    (hZ.differentiable (by simp)),norm_smul,Real.norm_eq_abs]
  have hEq : roundGradient Z y=roundGradient F y := by
    have hd := ((hF.differentiable (by simp) y).hasFDerivAt.sub_const u).fderiv
    unfold roundGradient gradient
    rw [hd]
  rw [hEq]
  exact mul_le_of_le_one_left (norm_nonneg _) (projectedRegular_abs_deriv_bound hε _)

/-- The scalar absolute deviation uses the true piecewise Green/Stokes
identity, retaining the jump. Its fixed smooth approximation has
gradient and jump bounded by the original ones. -/
theorem projectedRegular_abs_green_bound (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    (F : Bool→E (n+2)→ℝ) (hF : ∀s,ContDiff ℝ ∞ (F s))
    (u : ℝ) {ε : ℝ} (hε : 0<ε) (p : E (n+2)) (hp : ‖p‖=1)
    {a b c₀ d : ℝ} (ha : 0<a) (hab : a<b) (hbc : b≤c₀) (hcd : c₀<d) (hd : d≤1) :
    let G:=glueSphereRegions M c F
    let A:=fun y=>unmaskedPositiveScalar ε (G y-u)
    let K:=localInversePower (X:=E (n+2)) (n:ℝ) (Real.sqrt d/2)
    ENNReal.ofReal |(∫ y,A y*localSphereAnnulusTest n p c₀ d y ∂sphereVolume n)-(∫ y,A y*localSphereAnnulusTest n p a b y ∂sphereVolume n)|≤
      4*localKernelAction (sphereVolume n) K
        (fun y=>ENNReal.ofReal ‖glueSphereRegions M c (roundGradient∘F) y‖) p+
      4*localKernelAction (surfaceMeasure M) K
        (fun y=>ENNReal.ofReal |F false y-F true y|) p := by
  dsimp only
  let G:=glueSphereRegions M c F
  let A:=fun y=>unmaskedPositiveScalar ε (G y-u)
  let B:=fun s y=>unmaskedPositiveScalar ε (F s y-u)
  let φ:=localSphereGreenTest n p a b c₀ d
  let K:=localInversePower (X:=E (n+2)) (n:ℝ) (Real.sqrt d/2)
  let ν:=sphereVolume n
  let μ:=surfaceMeasure M
  let : IsFiniteMeasure ν:=finite_sphereVolume n
  let : IsFiniteMeasure μ:=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hφ:=localSphereGreenTest_contDiff p ha hab hbc hcd (by linarith : d<4)
  have hB (s:Bool) : ContDiff ℝ ∞ (B s):=
    (unmaskedPositiveScalar_smooth hε).comp ((hF s).sub contDiff_const)
  have hA : glueSphereRegions M c B=A := by
    funext y
    by_cases hy:y∈region M c false <;> simp [A,G,B,glueSphereRegions,hy]
  have hVolOn : ∀ᵐ y ∂ν,y∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hAreaOn : ∀ᵐ y ∂μ,y∈M:=ae_restrict_mem hM.1.measurableSet
  have hGradCont : Continuous (roundGradient φ):=continuous_iff_continuousAt.mpr
    (fun y=>(contDiffAt_sphereProjectedGradient_of_contDiffAt hφ.contDiffAt).continuousAt)
  let O:=localSphereAnnulusTest n p c₀ d
  let I:=localSphereAnnulusTest n p a b
  have hO : Continuous O:=((contDiff_localRadialAnnulusDensity n (ha.trans (hab.trans_le hbc)) hcd (by linarith : d<4)).comp
      (contDiff_localChordCoordinate p)).continuous
  have hI : Continuous I:=((contDiff_localRadialAnnulusDensity n ha hab (by linarith : b<4)).comp
      (contDiff_localChordCoordinate p)).continuous
  have hAI : Integrable (fun y=>A y*I y) ν := by
    rw [←hA]
    have he : (fun y=>glueSphereRegions M c B y*I y)=glueSphereRegions M c (fun s y=>B s y*I y) := by
      funext y
      by_cases hh:y∈region M c false <;> simp [glueSphereRegions,hh]
    rw [he]
    exact local_glued_sphere_integrable hM hc _ (fun s=>(hB s).continuous.mul hI)
  have hAO : Integrable (fun y=>A y*O y) ν := by
    rw [←hA]
    have he : (fun y=>glueSphereRegions M c B y*O y)=glueSphereRegions M c (fun s y=>B s y*O y) := by
      funext y
      by_cases hh:y∈region M c false <;> simp [glueSphereRegions,hh]
    rw [he]
    exact local_glued_sphere_integrable hM hc _ (fun s=>(hB s).continuous.mul hO)
  let H:=fun y=>⟪glueSphereRegions M c (roundGradient∘B) y,roundGradient φ y⟫_ℝ
  let J:=fun y=>(B false y-B true y)*⟪roundGradient φ y,outwardSphereNormal M c y⟫_ℝ
  have hH : Integrable H ν := by
    have he : H=glueSphereRegions M c (fun s y=>⟪roundGradient (B s) y,roundGradient φ y⟫_ℝ) := by
      funext y;by_cases hh:y∈region M c false <;> simp [H,glueSphereRegions,hh]
    rw [he]
    exact local_glued_sphere_integrable hM hc _ (fun s=>
      (continuous_iff_continuousAt.mpr fun y=>(contDiffAt_sphereProjectedGradient_of_contDiffAt (hB s).contDiffAt).continuousAt).inner hGradCont)
  have hJ : Integrable J μ := by
    exact surface_integrable_of_continuousOn hM
      (((hB false).continuous.sub (hB true).continuous).continuousOn.mul
        (hGradCont.continuousOn.inner (continuousOn_outwardSphereNormal hM hc)))
  have hEq:=projectedRegular_scalar_jump_green hM hc B hB hφ
  rw [hA] at hEq
  have he : (∫ y,A y*roundLaplacian φ y ∂ν)=(∫ y,A y*O y ∂ν)-(∫ y,A y*I y ∂ν) := by
    rw [←integral_sub hAO hAI]
    apply integral_congr_ae
    filter_upwards [hVolOn] with y hy
    rw [localSphereGreenTest_roundLaplacian p y hp hy ha hab hbc hcd (by linarith : d<4)]
    change A y*(O y-I y)=_
    ring
  rw [he] at hEq
  change (∫ y,A y*O y ∂ν)-(∫ y,A y*I y ∂ν)=(∫ y,J y ∂μ)-(∫ y,H y ∂ν) at hEq
  have hHabs : |∫ y,H y ∂ν|≤∫ y,|H y| ∂ν := by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=ν) H)
  have hJabs : |∫ y,J y ∂μ|≤∫ y,|J y| ∂μ := by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=μ) J)
  have hReal : |(∫ y,A y*O y ∂ν)-(∫ y,A y*I y ∂ν)|≤(∫ y,|H y| ∂ν)+(∫ y,|J y| ∂μ) := by
    rw [hEq]
    exact (abs_sub _ _).trans (by linarith)
  have hH0 : 0≤∫ y,|H y| ∂ν:=integral_nonneg (fun _=>abs_nonneg _)
  have hJ0 : 0≤∫ y,|J y| ∂μ:=integral_nonneg (fun _=>abs_nonneg _)
  have hE := ENNReal.ofReal_le_ofReal hReal
  rw [ENNReal.ofReal_add hH0 hJ0,
    ofReal_integral_eq_lintegral_ofReal hH.abs (ae_of_all _ fun _=>abs_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hJ.abs (ae_of_all _ fun _=>abs_nonneg _)] at hE
  refine hE.trans (add_le_add ?_ ?_)
  · have hProj : ∀ y,‖glueSphereRegions M c (roundGradient∘B) y‖≤
        ‖glueSphereRegions M c (roundGradient∘F) y‖ := by
      intro y
      by_cases hh:y∈region M c false
      · simpa [B,glueSphereRegions,hh] using projectedRegular_abs_gradient_le (F false) (hF false) u hε y
      · simpa [B,glueSphereRegions,hh] using projectedRegular_abs_gradient_le (F true) (hF true) u hε y
    unfold localKernelAction
    have hm : Measurable (fun y=>K p y*ENNReal.ofReal ‖glueSphereRegions M c (roundGradient∘F) y‖):=by
      have hK:Measurable (K p):=(measurable_localInversePower _ _).comp (measurable_const.prodMk measurable_id)
      have hGF : Measurable (glueSphereRegions M c (roundGradient∘F)) := by
        classical
        exact (continuous_iff_continuousAt.mpr (fun y=>(contDiffAt_sphereProjectedGradient_of_contDiffAt (hF false).contDiffAt).continuousAt)).measurable.piecewise
          (hc.region_measurable hM false)
          (continuous_iff_continuousAt.mpr (fun y=>(contDiffAt_sphereProjectedGradient_of_contDiffAt (hF true).contDiffAt).continuousAt)).measurable
      exact hK.mul hGF.norm.ennreal_ofReal
    rw [←lintegral_const_mul _ hm]
    apply lintegral_mono_ae
    filter_upwards [hVolOn] with y hy
    refine (ENNReal.ofReal_le_ofReal ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hProj y) (norm_nonneg _)))).trans ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _)]
    exact (mul_le_mul_right (projectedRegular_green_gradient_bound p y hp hy ha hab hbc hcd hd) _).trans_eq (by dsimp [K]; ac_rfl)
  · unfold localKernelAction
    have hm : Measurable (fun y=>K p y*ENNReal.ofReal |F false y-F true y|):=
      ((measurable_localInversePower _ _).comp (measurable_const.prodMk measurable_id)).mul
        (by simpa only [Real.norm_eq_abs,Pi.sub_apply] using ((hF false).continuous.measurable.sub (hF true).continuous.measurable).norm.ennreal_ofReal)
    rw [←lintegral_const_mul _ hm]
    apply lintegral_mono_ae
    filter_upwards [hAreaOn] with y hy
    have hj:=projectedRegular_abs_lipschitz hε (F false y-u) (F true y-u)
    rw [show F false y-u-(F true y-u)=F false y-F true y by ring] at hj
    have hν:‖outwardSphereNormal M c y‖=1:=(outwardSphereNormal_spec hM hc hy).1
    have hJpt : |J y|≤|F false y-F true y| *‖roundGradient φ y‖ := by
      unfold J
      rw [abs_mul]
      exact mul_le_mul hj (by simpa only [hν,mul_one] using abs_real_inner_le_norm (roundGradient φ y) (outwardSphereNormal M c y))
        (abs_nonneg _) (abs_nonneg _)
    refine (ENNReal.ofReal_le_ofReal hJpt).trans ?_
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
    exact (mul_le_mul_right (projectedRegular_green_gradient_bound p y hp (hM.2.2.1 y hy) ha hab hbc hcd hd) _).trans_eq (by dsimp [K]; ac_rfl)

end YauGap.Rotation
