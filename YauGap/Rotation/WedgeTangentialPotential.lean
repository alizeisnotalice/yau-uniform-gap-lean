module

public import YauGap.Rotation.WedgeTangentialActual
public import YauGap.Rotation.WedgeTangentialDerivative
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real Function
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

def wedgeAngleScalar (n:ℕ) (weight t:ℝ) (k:ℝ→ℝ) (s:ℝ):ℝ :=
  radialCompactGreen n weight t k (Real.arccos s)

theorem wedgeAngleScalar_C1 {weight t:ℝ} {k:ℝ→ℝ} (hw:0<weight) (ht:0<t) (htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t)) :
    ContDiffOn ℝ 1 (wedgeAngleScalar n weight t k) (Iio 1) := by
  have hK:=wedge_radialGreen_C1 n hw ht htπ hI
  intro s hs
  have hlt:s<1:=hs
  by_cases hh:-1<s
  · exact ((hK.contDiffAt (Ioi_mem_nhds (Real.arccos_pos.mpr hlt))).comp s
      (Real.contDiffAt_arccos (ne_of_gt hh) (ne_of_lt hlt))).contDiffWithinAt
  · have hN:∀ᶠ z in 𝓝 s,z∈Iio 0:=Iio_mem_nhds (by linarith [le_of_not_gt hh])
    have he:wedgeAngleScalar n weight t k=ᶠ[𝓝 s] fun _=>0:=by
      filter_upwards [hN] with z hz
      have hz':z<0:=hz
      have hl:π/2≤Real.arccos z:=by rw [←arccos_zero];exact arccos_le_arccos hz'.le
      exact radialCompactGreen_outer n weight t k (htπ.trans hl)
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

theorem wedge_inner_lt_one_of_off {x y:V} (hx:‖x‖=1) (hy:‖y‖=1) (hne:x≠y) :
    ⟪x,y⟫_ℝ<1 := by
  have hpos : 0<‖x-y‖^2:=sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_real,hx,hy] at hpos
  norm_num at hpos
  linarith

/-- There is a single ambient neighborhood of the fixed off-interface pole
on which all source angles avoid the diagonal. -/
theorem wedge_source_angle_neighborhood {M:Set V} (hM:Hypersurface M) {x:V}
    (hx:‖x‖=1) (hxM:x∉M) :
    ∃ ε>0,∀ z∈ball x ε,∀ y∈M,⟪y,z⟫_ℝ<1 := by
  obtain ⟨p,hp,hmax⟩:=hM.1.exists_isMaxOn hM.2.1.nonempty
    (innerSL ℝ x).continuous.continuousOn
  have hp1:=wedge_inner_lt_one_of_off hx (hM.2.2.1 p hp) (fun h=>hxM (h ▸ hp))
  let ε:ℝ:=(1-⟪x,p⟫_ℝ)/2
  have hε:0<ε:=by dsimp [ε];linarith
  refine ⟨ε,hε,?_⟩
  intro z hz y hy
  have hM' : ⟪x,y⟫_ℝ≤⟪x,p⟫_ℝ:=hmax hy
  have hz' : ‖z-x‖<ε:=by rwa [mem_ball,dist_eq_norm] at hz
  have hI:=real_inner_le_norm y (z-x)
  rw [hM.2.2.1 y hy,one_mul,inner_sub_right] at hI
  have he:⟪y,x⟫_ℝ=⟪x,y⟫_ℝ:=real_inner_comm _ _
  rw [he] at hI
  dsimp [ε] at hz'
  linarith

def wedgeActualPotential (M:Set V) (weight t:ℝ) (k:ℝ→ℝ) (G:V→ℝ) (z:V):ℝ :=
  ∫ y,G y*wedgeActualGreen weight t k y z∂surfaceMeasure M

/-- Actual differentiation under the finite surface integral at every
off-interface output point, with compactness giving a uniform separation
from the diagonal. -/
theorem wedgeActualPotential_gradient {M:Set V} (hM:Hypersurface M)
    {weight t:ℝ} {k:ℝ→ℝ} (hw:0<weight) (ht:0<t) (htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ} (hG:ContDiff ℝ 1 G) {x:V} (hx:‖x‖=1) (hxM:x∉M) :
    Integrable (fun y=>G y • roundGradient (wedgeActualGreen weight t k y) x) (surfaceMeasure M) ∧
    roundGradient (wedgeActualPotential M weight t k G) x=
      ∫ y,G y • roundGradient (wedgeActualGreen weight t k y) x ∂surfaceMeasure M := by
  obtain ⟨ε,hε,hSep⟩:=wedge_source_angle_neighborhood hM hx hxM
  let F (z y:V):ℝ:=G y*wedgeActualGreen weight t k y z
  let μ:=surfaceMeasure M
  letI : IsFiniteMeasure μ := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hF : ContDiffOn ℝ 1 F.uncurry (ball x ε ×ˢ M) := by
    have hφ:=wedgeAngleScalar_C1 (n:=n) hw ht htπ hI
    exact (hG.comp contDiff_snd).contDiffOn.mul
      (hφ.comp (contDiff_snd.inner ℝ contDiff_fst).contDiffOn (fun p hp=>hSep p.1 hp.1 p.2 hp.2))
  have hFin : (μHE[n]:Measure V) M≠⊤ := by
    have hh:=measure_ne_top μ univ
    simpa [μ,surfaceMeasure] using hh
  have hD:=hasFDerivAt_integral_of_contDiffOn (μ:=(μHE[n]:Measure V)) (f:=F) (x₀:=x)
    (ball_mem_nhds x hε) hM.1 hFin (Subset.rfl : M⊆M) hF
  have hD' : HasFDerivAt (wedgeActualPotential M weight t k G)
      (∫ y,fderiv ℝ (fun z=>F z y) x∂μ) x := hD
  have hC0 := (hF.fderiv_left (n:=0) isOpen_ball).continuousOn
  have hC : ContinuousOn (fun y=>fderiv ℝ (fun z=>F z y) x) M :=
    hC0.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy=>⟨mem_ball_self hε,hy⟩)
  have hDI : Integrable (fun y=>fderiv ℝ (fun z=>F z y) x) μ := by
    have h := hC.integrableOn_compact (μ:=μ) hM.1
    simpa only [μ,IntegrableOn,surfaceMeasure,Measure.restrict_restrict hM.1.measurableSet,inter_self] using h
  let L := (sphereTangentProjection x).comp
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL (g:V→ℝ) : roundGradient g x=L (fderiv ℝ g x) := by
    change roundProjection x (gradient g x)=sphereTangentProjection x (gradient g x)
    rw [sphereTangentProjection_apply,roundProjection,real_inner_comm x _]
  have hPoint : (fun y=>L (fderiv ℝ (fun z=>F z y) x))=ᵐ[μ]
      (fun y=>G y • roundGradient (wedgeActualGreen weight t k y) x) := by
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    have hOpen : IsOpen {z:V|⟪y,z⟫_ℝ<1} := isOpen_lt (innerSL ℝ y).continuous continuous_const
    have hSite : x∈{z:V|⟪y,z⟫_ℝ<1}:=hSep x (mem_ball_self hε) y hy
    have hC' : ContDiffAt ℝ 1 (wedgeActualGreen weight t k y) x :=
      (wedge_angularGreen_C1 hw ht htπ hI y).contDiffAt (hOpen.mem_nhds hSite)
    have hK:=hC'.differentiableAt_one
    change L (fderiv ℝ (fun z=>G y*wedgeActualGreen weight t k y z) x)=_
    rw [(hK.hasFDerivAt.const_mul (G y)).fderiv,map_smul,hL]
  refine ⟨(L.integrable_comp hDI).congr hPoint,?_⟩
  rw [hL,hD'.fderiv,←L.integral_comp_comm hDI]
  exact integral_congr_ae hPoint

end YauGap.Rotation
