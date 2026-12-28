module

public import YauGap.Rotation.WedgeTangentialReceiver

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real Function
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

def wedgeActualGreen (weight t:ℝ) (k:ℝ→ℝ) (x y:V):ℝ:=
  radialCompactGreen n weight t k (Real.arccos ⟪x,y⟫_ℝ)

def wedgeActualTangential (M:Set V) (weight t:ℝ) (k:ℝ→ℝ) (G:V→ℝ) (x:V):V:=
  ∫ y,G y • directSphereTransport y x (surfaceGradient M (wedgeActualGreen weight t k x) y) ∂surfaceMeasure M

def wedgeOrderOneKernel (n:ℕ) (t:ℝ) (l:ℝ):ℝ≥0∞ :=
  if 0<l ∧ l<t then ENNReal.ofReal (l^(1-(n:ℝ))) else 0

/-- Actual compact Green derivative, integrated tangentially on M, bounded
by its undifferentiated kernel. The off-interface point assumption suffices
for every source; the interface is sphere-volume null. -/
theorem wedge_actual_tangential_bound {M:Set V} (hM:Hypersurface M)
    {weight t:ℝ} {k:ℝ→ℝ} (hweight:0<weight) (ht:0<t) (htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ} (hG:ContDiff ℝ 1 G) {x:V} (hx:‖x‖=1) (hxM:x∉M) :
    ‖wedgeActualTangential M weight t k G x‖≤
      (3*(n:ℝ)+7)*∫ y,|wedgeActualGreen weight t k x y| *
        (|G y|+‖surfaceGradient M G y‖) ∂surfaceMeasure M := by
  obtain ⟨J,hJ,hJc,hEq⟩:=wedge_kernel_extension hM hweight ht htπ hI x hx hxM
  have hSupp : ∀ y∈M,⟪x,y⟫_ℝ<0→J y=0 ∧ fderiv ℝ J y=0 := by
    intro y hy hs
    have hN : ∀ᶠ z in 𝓝 y,⟪x,z⟫_ℝ<0:=
      (innerSL ℝ x).continuous.continuousAt.tendsto (Iio_mem_nhds hs)
    have he : wedgeActualGreen weight t k x=ᶠ[𝓝 y] fun _=>0:=by
      filter_upwards [hN] with z hz
      have hA:π/2≤Real.arccos ⟪x,z⟫_ℝ:=by rw [←arccos_zero];exact arccos_le_arccos hz.le
      exact radialCompactGreen_outer n weight t k (htπ.trans hA)
    have hJ' := (hEq y hy).trans he
    exact ⟨hJ'.self_of_nhds,hJ'.fderiv_eq.trans ((hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) y).fderiv)⟩
  have hGd:=wedge_tangential_integral_bound hM x hx hJ hJc hG hSupp
  have hGrad (y:V) (hy:y∈M) : surfaceGradient M J y=
      surfaceGradient M (wedgeActualGreen weight t k x) y := by
    unfold surfaceGradient gradient
    rw [(hEq y hy).fderiv_eq]
    rfl
  have hL:(∫ y,G y • directSphereTransport y x (surfaceGradient M J y) ∂surfaceMeasure M)=
      wedgeActualTangential M weight t k G x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    rw [hGrad y hy]
  have hR:(∫ y,|J y| * (|G y|+‖surfaceGradient M G y‖) ∂surfaceMeasure M)=
      ∫ y,|wedgeActualGreen weight t k x y| *
        (|G y|+‖surfaceGradient M G y‖) ∂surfaceMeasure M:=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    rw [(hEq y hy).self_of_nhds]
    rfl
  rwa [hL,hR] at hGd

/-- The literal order 1−n nonnegative integral majorant, ready for
the two-measure Schur and dyadic shell summation. -/
theorem wedge_actual_tangential_order_bound {M:Set V} (hM:Hypersurface M)
    {weight t D:ℝ} {k:ℝ→ℝ} (hweight:0<weight) (ht:0<t) (htπ:t≤π/2) (hD:0≤D)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t, |radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {G:V→ℝ} (hG:ContDiff ℝ 1 G) {x:V} (hx:‖x‖=1) (hxM:x∉M) :
    ENNReal.ofReal ‖wedgeActualTangential M weight t k G x‖≤
      ENNReal.ofReal ((3*(n:ℝ)+7)*D)*(∫⁻ y,wedgeOrderOneKernel n t (Real.arccos ⟪x,y⟫_ℝ)*
        ENNReal.ofReal (|G y|+‖surfaceGradient M G y‖) ∂surfaceMeasure M) := by
  obtain ⟨J,hJ,hJc,hEq⟩:=wedge_kernel_extension hM hweight ht htπ hI x hx hxM
  have hIC : Integrable (fun y=>|J y| *(|G y|+‖surfaceGradient M G y‖)) (surfaceMeasure M) :=
    surface_integrable_of_continuousOn hM (hJ.continuous.abs.continuousOn.mul
      (hG.continuous.abs.continuousOn.add (continuousOn_surfaceGradient hM.2.2.2.1 hG).norm))
  have hEq' : (fun y=>|J y| *(|G y|+‖surfaceGradient M G y‖))=ᵐ[surfaceMeasure M]
      (fun y=>|wedgeActualGreen weight t k x y| *(|G y|+‖surfaceGradient M G y‖)) := by
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    exact congrArg (fun z=>|z| *(|G y|+‖surfaceGradient M G y‖)) (hEq y hy).self_of_nhds
  have hh:=wedge_actual_tangential_bound hM hweight ht htπ hI hG hx hxM
  refine (ENNReal.ofReal_le_ofReal hh).trans ?_
  rw [ENNReal.ofReal_mul (by positivity),ofReal_integral_eq_lintegral_ofReal (hIC.congr hEq')
    (ae_of_all _ fun y=>by positivity),ENNReal.ofReal_mul (by positivity : 0≤3*(n:ℝ)+7),mul_assoc]
  apply mul_le_mul_right
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    let l:=Real.arccos ⟪x,y⟫_ℝ
    have hl:0≤l:=Real.arccos_nonneg _
    by_cases hs:0<l ∧ l<t
    · rw [wedgeOrderOneKernel,if_pos hs,←mul_assoc,←ENNReal.ofReal_mul hD,
        ←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (hK l hs) (by positivity)
    · have hz : radialCompactGreen n weight t k l=0:=by simp [radialCompactGreen,hs]
      simp [wedgeOrderOneKernel,hs,wedgeActualGreen,l,hz]

end YauGap.Rotation
