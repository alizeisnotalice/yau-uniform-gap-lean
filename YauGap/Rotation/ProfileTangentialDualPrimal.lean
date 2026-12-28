module
public import YauGap.Rotation.ProfileTangentialDualSequence
public import YauGap.Green.Ambient

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling YauGap.Normalization
open scoped Topology ContDiff InnerProductSpace ENNReal Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem profileSurfaceGradient_smooth_extension {M:Set V}(hM:Hypersurface M)
    {f:V→ℝ}(hf:ContDiff ℝ ∞ f):
    ∃ F:V→V,ContDiff ℝ ∞ F ∧ EqOn F (surfaceGradient M f) M:=by
  choose a ha he using fun i:Fin (n+2)=>YauGap.Green.exists_extension hM
    (YauGap.Green.smoothAlong_gradient_component M hf (coordinateVector i))
  let F (x:V):V:=∑i:Fin (n+2),a i x•coordinateVector i
  refine ⟨F,ContDiff.sum (fun i _=>(ha i).smul contDiff_const),?_⟩
  intro x hx
  dsimp[F]
  simp_rw [he _ hx]
  exact (EuclideanSpace.basisFun (Fin (n+2)) ℝ).sum_repr' _

theorem profileFarPrimalScaled_C1 {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)
    {c weight t δ:ℝ}{k:ℝ→ℝ}(hc:0≤c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hδ:0<δ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {W:V→V}(hW:ContDiff ℝ 1 W):
    ContDiff ℝ 1 (profileFarPrimalScaled M P c weight t δ k W):=by
  rw [profileFarPrimalScaled_eq M P hc]
  change ContDiff ℝ 1 ((fun _ : V=>c) • profileFarPrimal M P weight t δ k W)
  apply (contDiff_const (c:=c)).smul
  let F(x y:V):V:=profileFarAngle n weight t δ k ⟪x,y⟫_ℝ•profileTangentialTransport x y (W y)
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hφ:=profileFarAngle_C1 (n:=n) hw ht htπ hδ hI
  have hD:=wedgeTransportDenom_smooth.of_le (by simp : (1:ℕ∞ω)≤(∞:ℕ∞ω))
  have hs:ContDiff ℝ 1 (fun p:V×V=>⟪p.1,p.2⟫_ℝ):=contDiff_fst.inner ℝ contDiff_snd
  have hA:ContDiff ℝ 1 (fun p:V×V=>⟪p.1,W p.2⟫_ℝ/wedgeTransportDenom ⟪p.1,p.2⟫_ℝ):=
    (contDiff_fst.inner ℝ (hW.comp contDiff_snd)).div (hD.comp hs) (fun _=>(wedgeTransportDenom_pos _).ne')
  have hF:ContDiff ℝ 1 F.uncurry:=(hφ.comp hs).smul
    ((hW.comp contDiff_snd).sub (hA.smul (contDiff_fst.add contDiff_snd)))
  have hFin:(μHE[n]:Measure V) (P∩M)≠⊤:=by
    have hh:μHE[n] M≠⊤:=by simpa [surfaceMeasure] using measure_ne_top (surfaceMeasure M) univ
    exact (measure_mono inter_subset_right).trans_lt hh.lt_top |>.ne
  have hh:=hF.parametric_integral hM.1 (inter_subset_right : P∩M⊆M) hFin
  change ContDiff ℝ 1 (fun x=>∫ y,F x y∂(surfaceMeasure M).restrict P)
  rw [surfaceMeasure,Measure.restrict_restrict hP]
  exact hh

theorem profileFarPrimalScaled_congr {M P:Set V}(hM:Hypersurface M)
    {c weight t δ:ℝ}{k:ℝ→ℝ}{W W':V→V}(he:EqOn W W' M):
    profileFarPrimalScaled M P c weight t δ k W=profileFarPrimalScaled M P c weight t δ k W':=by
  funext x
  unfold profileFarPrimalScaled
  apply integral_congr_ae
  have hMe:∀ᵐ y∂(ENNReal.ofReal c•surfaceMeasure M).restrict P,y∈M:=
    ae_restrict_of_ae (Measure.ae_smul_measure
      (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) _)
  filter_upwards [hMe] with y hy
  rw [he hy]

/-- The literal primal operator of the intrinsic weighted gradient is C¹
as an ambient function: finite smooth chart-compatible extension is used
only to differentiate under the original physical integral. -/
theorem profileFarPrimalScaled_intrinsic_C1 {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)
    {c weight t δ:ℝ}{k:ℝ→ℝ}(hc:0≤c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hδ:0<δ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {f a:V→ℝ}(hf:ContDiff ℝ ∞ f)(ha:ContDiff ℝ ∞ a):
    ContDiff ℝ 1 (profileFarPrimalScaled M P c weight t δ k (fun y=>a y•surfaceGradient M f y)):=by
  obtain ⟨F,hF,he⟩:=profileSurfaceGradient_smooth_extension hM hf
  have he':EqOn (fun y=>a y•surfaceGradient M f y) (fun y=>a y•F y) M:=
    fun y hy=>congrArg (a y•·) (he hy).symm
  rw [profileFarPrimalScaled_congr hM he']
  exact profileFarPrimalScaled_C1 hM hP hc hw ht htπ hδ hI
    ((ha.smul hF).of_le (by simp))

theorem profilePrimal_unit_test {M O:Set V}(hM:Hypersurface M)
    {c:ℝ}{F:V→V}(hc:0≤c)(hF:ContDiff ℝ 1 F):
    ∃ Z:V→V,ContDiff ℝ 1 Z ∧
      (∫ x,‖Z x‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict O)≤1 ∧
      (∫ x,⟪F x,Z x⟫_ℝ∂(ENNReal.ofReal c•surfaceMeasure M).restrict O)^2=
      ∫ x,‖F x‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict O:=by
  let μ:Measure V:=(ENNReal.ofReal c•surfaceMeasure M).restrict O
  let A:ℝ:=∫ x,‖F x‖^2∂μ
  have hA:0≤A:=integral_nonneg (fun x=>sq_nonneg _)
  by_cases hZ:A=0
  · refine ⟨fun _=>0,contDiff_const,?_,?_⟩
    · simp
    · change (∫ x,⟪F x,(0:V)⟫_ℝ∂μ)^2=A
      simp [hZ]
  · have hpos:0<A:=lt_of_le_of_ne hA (Ne.symm hZ)
    let a:ℝ:=(Real.sqrt A)⁻¹
    have ha:0≤a:=by dsimp[a];positivity
    have hsq:a^2=1/A:=by dsimp[a];rw [inv_pow,Real.sq_sqrt hA,one_div]
    refine ⟨fun x=>a•F x,(contDiff_const (c:=a)).smul hF,?_,?_⟩
    · simp_rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,mul_pow,integral_const_mul]
      change a^2*A≤1
      rw [hsq]
      field_simp
      exact le_rfl
    · simp_rw [real_inner_smul_right,real_inner_self_eq_norm_sq,integral_const_mul]
      change (a*A)^2=A
      rw [mul_pow,hsq]
      field_simp
end YauGap.Rotation
