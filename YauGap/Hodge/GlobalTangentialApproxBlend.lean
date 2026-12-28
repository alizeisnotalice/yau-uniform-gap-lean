module

public import YauGap.Hodge.GlobalTangentialApproxWedge
public import YauGap.Hodge.GradientEnergy

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter Function Metric Set Topology
open YauGap.Geometry YauGap.Limit YauGap.Separation YauGap.Harmonic

namespace YauGap.Hodge

variable {n : ℕ}

theorem radialTangentField_add (V W : LocalAmbient n→LocalAmbient n) :
    radialTangentField (fun q=>V q+W q)=fun q=>radialTangentField V q+radialTangentField W q := by
  funext q
  let r := radialRetraction q
  have he (v : LocalAmbient n) : roundProjection r v=sphereTangentProjection r v := by
    rw [roundProjection,sphereTangentProjection_apply,real_inner_comm r v]
  change roundProjection r (V r+W r)=roundProjection r (V r)+roundProjection r (W r)
  simp only [he,map_add]

theorem covariantDerivative_add_smooth {V W : LocalAmbient n→LocalAmbient n}
    {q : LocalAmbient n} (hq : q≠0) (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    covariantDerivative (fun y=>V y+W y) q=covariantDerivative V q+covariantDerivative W q := by
  have hv := (contDiffAt_radialTangentField hq hV.contDiffAt).differentiableAt (by simp)
  have hw := (contDiffAt_radialTangentField hq hW.contDiffAt).differentiableAt (by simp)
  have h := (hv.hasFDerivAt.add hw.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>radialTangentField V y+radialTangentField W y) q=_ at h
  rw [covariantDerivative,radialTangentField_add,h]
  apply ContinuousLinearMap.ext
  intro z
  let P := sphereTangentProjection q
  change P (fderiv ℝ (radialTangentField V) q z+fderiv ℝ (radialTangentField W) q z)=
    P (fderiv ℝ (radialTangentField V) q z)+P (fderiv ℝ (radialTangentField W) q z)
  exact map_add P _ _

theorem exteriorComponent_add_smooth {V W : LocalAmbient n→LocalAmbient n}
    {q : LocalAmbient n} (hq : q≠0) (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (u v : LocalAmbient n) :
    exteriorComponent (fun p=>V p+W p) u v q=exteriorComponent V u v q+exteriorComponent W u v q := by
  unfold exteriorComponent
  rw [covariantDerivative_add_smooth hq hV hW]
  change ⟪u,covariantDerivative V q v+covariantDerivative W q v⟫_ℝ-
    ⟪v,covariantDerivative V q u+covariantDerivative W q u⟫_ℝ=_
  simp only [inner_add_right]
  ring

theorem contDiffAt_exteriorComponent_one {V : LocalAmbient n→LocalAmbient n}
    {q : LocalAmbient n} (hq : q≠0) (hV : ContDiff ℝ ∞ V) (u v : LocalAmbient n) :
    ContinuousAt (exteriorComponent V u v) q := by
  have hR := (contDiffAt_radialTangentField hq hV.contDiffAt).continuousAt_fderiv (by simp)
  have hD (w : LocalAmbient n) : ContinuousAt (fun y=>fderiv ℝ (radialTangentField V) y w) q :=
    (ContinuousLinearMap.apply ℝ (LocalAmbient n) w).continuous.continuousAt.comp hR
  have hP (w : LocalAmbient n) : ContinuousAt (fun y=>sphereTangentProjection y
      (fderiv ℝ (radialTangentField V) y w)) q := by
    simp_rw [sphereTangentProjection_apply]
    have hp : ContinuousAt (fun y : LocalAmbient n=>y) q := continuousAt_id
    have hI : ContinuousAt (fun y:LocalAmbient n=>⟪y,fderiv ℝ (radialTangentField V) y w⟫_ℝ) q := hp.inner (hD w)
    have hS : ContinuousAt (fun y:LocalAmbient n=>⟪y,fderiv ℝ (radialTangentField V) y w⟫_ℝ • y) q := hI.smul hp
    exact (hD w).sub hS
  unfold exteriorComponent covariantDerivative
  exact (continuousAt_const.inner (hP v)).sub (continuousAt_const.inner (hP u))

/-- Globally smooth cutoff-supported coefficient for a local collar blend. -/
def collarScalarCoefficient (ψ τ : LocalAmbient n→ℝ) (ε : ℝ) (q : LocalAmbient n) : ℝ :=
  ψ q*collarStep (τ q/ε)

theorem contDiff_collarScalarCoefficient {ψ τ : LocalAmbient n→ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {O : Set (LocalAmbient n)} (hO : IsOpen O)
    (hτ : ContDiffOn ℝ ∞ τ O) (hsupp : tsupport ψ⊆O) (ε : ℝ) :
    ContDiff ℝ ∞ (collarScalarCoefficient ψ τ ε) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q∈tsupport ψ
  · exact hψ.contDiffAt.mul (contDiff_collarStep.contDiffAt.comp q
      ((hτ.contDiffAt (hO.mem_nhds (hsupp hq))).div_const ε))
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hq] with y hy
    have hzero : ψ y=0 := notMem_support.mp (fun h=>hy (subset_closure h))
    simp [collarScalarCoefficient,hzero]

theorem roundGradient_collarCoefficient {ψ τ : LocalAmbient n→ℝ}
    {q : LocalAmbient n} (hψ : DifferentiableAt ℝ ψ q) (hτ : DifferentiableAt ℝ τ q)
    (ε : ℝ) :
    roundGradient (collarScalarCoefficient ψ τ ε) q=
      collarStep (τ q/ε) • roundGradient ψ q+
      (ψ q*(deriv collarStep (τ q/ε)/ε)) • roundGradient τ q := by
  have hτE : HasFDerivAt (fun y=>τ y/ε) (ε⁻¹ • fderiv ℝ τ q) q := by
    convert hτ.hasFDerivAt.const_mul ε⁻¹ using 1
    funext y
    simp [div_eq_inv_mul]
  have hC := (contDiff_collarStep.differentiable (by simp) (τ q/ε)).hasDerivAt.comp_hasFDerivAt q hτE
  have hD := (hψ.hasFDerivAt.mul hC).fderiv
  change fderiv ℝ (collarScalarCoefficient ψ τ ε) q=_ at hD
  have he : fderiv ℝ (collarScalarCoefficient ψ τ ε) q=
      collarStep (τ q/ε) • fderiv ℝ ψ q+
      (ψ q*(deriv collarStep (τ q/ε)/ε)) • fderiv ℝ τ q := by
    rw [hD]
    ext z
    simp [smul_eq_mul,div_eq_inv_mul]
    ring
  unfold roundGradient gradient
  rw [he,map_add,map_smulₛₗ,map_smulₛₗ]
  simp only [starRingEnd_apply,star_trivial]
  unfold roundProjection
  simp only [inner_add_left,real_inner_smul_left,smul_smul,add_smul,smul_sub]
  abel

theorem tangentialJumpWedge_collarCoefficient {ψ τ : LocalAmbient n→ℝ}
    {q : LocalAmbient n} (hψ : DifferentiableAt ℝ ψ q) (hτ : DifferentiableAt ℝ τ q)
    (ε : ℝ) (W : LocalAmbient n→LocalAmbient n) (u v : LocalAmbient n) :
    tangentialJumpWedge (collarScalarCoefficient ψ τ ε) W u v q=
      collarStep (τ q/ε)*tangentialJumpWedge ψ W u v q+
      (ψ q*(deriv collarStep (τ q/ε)/ε))*tangentialJumpWedge τ W u v q := by
  unfold tangentialJumpWedge
  rw [roundGradient_collarCoefficient hψ hτ ε]
  simp only [inner_add_left,real_inner_smul_left]
  ring

/-- The singular derivative of the collar transition times the actual
normal jump wedge is uniformly bounded. -/
theorem collar_wedge_derivative_bound {ε t w C D : ℝ} (hε : 0<ε)
    (hC : 0≤C) (hD : 0≤D) (hw : |w|≤C*|t|)
    (hderiv : ∀ x,|deriv collarStep x|≤D) :
    |(deriv collarStep (t/ε)/ε)*w|≤D*C := by
  by_cases ht : 1 < |t/ε|
  · rw [deriv_collarStep_eq_zero_of_outside ht,zero_div,zero_mul,abs_zero]
    exact mul_nonneg hD hC
  have ht' : |t|≤ε := by
    have h := le_of_not_gt ht
    rw [abs_div,abs_of_pos hε,div_le_iff₀ hε,one_mul] at h
    exact h
  rw [abs_mul,abs_div,abs_of_pos hε]
  calc
    _≤(D/ε)*(C*|t|) := mul_le_mul (div_le_div_of_nonneg_right (hderiv _) hε.le) hw
      (abs_nonneg _) (div_nonneg hD hε.le)
    _≤(D/ε)*(C*ε) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht' hC) (div_nonneg hD hε.le)
    _=D*C := by field_simp

end YauGap.Hodge
