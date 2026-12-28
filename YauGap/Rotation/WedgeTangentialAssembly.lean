module

public import YauGap.Rotation.WedgeTangentialSplit

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem wedgeActualTangential_integrable {M:Set V} (hM:Hypersurface M)
    {weight t:ℝ} {k:ℝ→ℝ} (hw:0<weight) (ht:0<t) (htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ} (hG:ContDiff ℝ 1 G) {x:V} (hx:‖x‖=1) (hxM:x∉M) :
    Integrable (fun y=>G y • directSphereTransport y x
      (surfaceGradient M (wedgeActualGreen weight t k x) y)) (surfaceMeasure M) := by
  obtain ⟨J,hJ,hJc,hEq⟩:=wedge_kernel_extension hM hw ht htπ hI x hx hxM
  let P := surfaceGradient M (wedgeActualGreen weight t k x)
  have hGrad (y:V) (hy:y∈M) : surfaceGradient M J y=P y := by
    unfold P surfaceGradient gradient
    rw [(hEq y hy).fderiv_eq]
    rfl
  have hP : ContinuousOn P M := (continuousOn_surfaceGradient hM.2.2.2.1 hJ).congr (fun y hy=>(hGrad y hy).symm)
  have hZero (y:V) (hy:y∈M) (hs:⟪x,y⟫_ℝ<0) : P y=0 := by
    have h : fderiv ℝ (wedgeActualGreen weight t k x) y=0 :=
      (wedgeActualGreen_zero_germ (n:=n) (weight:=weight) (k:=k) htπ hs).fderiv_eq.trans
        (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) y).fderiv
    simp [P,surfaceGradient,gradient,h]
  let E (y:V):V:=G y • (P y-(⟪x,P y⟫_ℝ/wedgeTransportDenom ⟪x,y⟫_ℝ) • (x+y))
  have hE : ContinuousOn E M := hG.continuous.continuousOn.smul
    (hP.sub (((continuousOn_const.inner hP).div
      (wedgeTransportDenom_smooth.continuous.comp (innerSL ℝ x).continuous).continuousOn
        (fun y _=>(wedgeTransportDenom_pos _).ne')).smul (continuousOn_const.add continuousOn_id)))
  have he : ContinuousOn (fun y=>G y • directSphereTransport y x (P y)) M := by
    apply hE.congr
    intro y hy
    by_cases hpos:0≤⟪x,y⟫_ℝ
    · have hle:=real_inner_le_norm x y
      rw [hx,hM.2.2.1 y hy,one_mul] at hle
      have hB:⟪x,y⟫_ℝ∈closedBall (1/2:ℝ) (3/4:ℝ):=by
        rw [mem_closedBall,Real.dist_eq,abs_le]
        exact ⟨by linarith,by linarith⟩
      simp [E,directSphereTransport,wedgeTransportDenom,wedgeTransportBump.one_of_mem_closedBall hB]
    · simp [E,directSphereTransport,hZero y hy (lt_of_not_ge hpos)]
  letI : IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have h:=he.integrableOn_compact (μ:=surfaceMeasure M) hM.1
  simpa only [IntegrableOn,surfaceMeasure,Measure.restrict_restrict hM.1.measurableSet,inter_self] using h

def wedgeActualNormal (M:Set V) (c:Round n→Bool) (weight t:ℝ) (k:ℝ→ℝ)
    (G:V→ℝ) (x:V):V :=
  ∫ y,(G y*wedgeNormalCoefficient weight t k x y (outwardSphereNormal M c y)) •
    directSphereTransport y x (outwardSphereNormal M c y) ∂surfaceMeasure M

/-- True derivative of the compact single-layer potential at every point
off the embedded interface, with separate Bochner integrability of both
the tangential and the normal part. -/
theorem wedge_actual_potential_split {M:Set V} (hM:Hypersurface M) {c:Round n→Bool}
    (hc:GlobalSides (wall M) c)
    {weight t:ℝ} {k:ℝ→ℝ} (hw:0<weight) (ht:0<t) (htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ} (hG:ContDiff ℝ 1 G) {x:V} (hx:‖x‖=1) (hxM:x∉M) :
    Integrable (fun y=>(G y*wedgeNormalCoefficient weight t k x y (outwardSphereNormal M c y)) •
      directSphereTransport y x (outwardSphereNormal M c y)) (surfaceMeasure M) ∧
    roundGradient (wedgeActualPotential M weight t k G) x=
      -wedgeActualTangential M weight t k G x+wedgeActualNormal M c weight t k G x := by
  let A (y:V):V:=G y • directSphereTransport y x (surfaceGradient M (wedgeActualGreen weight t k x) y)
  let B (y:V):V:=(G y*wedgeNormalCoefficient weight t k x y (outwardSphereNormal M c y)) •
    directSphereTransport y x (outwardSphereNormal M c y)
  let C (y:V):V:=G y • roundGradient (wedgeActualGreen weight t k y) x
  let μ:=surfaceMeasure M
  have hA:Integrable A μ:=wedgeActualTangential_integrable hM hw ht htπ hI hG hx hxM
  have hC:=wedgeActualPotential_gradient hM hw ht htπ hI hG hx hxM
  have he:C=ᵐ[μ] fun y=>-A y+B y := by
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    unfold C A B
    rw [wedge_actual_gradient_split hM hc hw ht htπ hI hx hxM hy,smul_add,smul_neg,smul_smul]
  have he' : (fun y=>C y+A y)=ᵐ[μ] B := by
    filter_upwards [he] with y hy
    rw [hy]
    abel
  have hB:Integrable B μ:=(hC.1.add hA).congr he'
  refine ⟨hB,?_⟩
  rw [hC.2]
  change (∫ y,C y∂μ)=-(∫ y,A y∂μ)+(∫ y,B y∂μ)
  rw [integral_congr_ae he]
  calc
    _=(∫ y,(-A) y∂μ)+(∫ y,B y∂μ):=integral_add hA.neg hB
    _=_:=by simp_rw [Pi.neg_apply,integral_neg]

/-- Actual specialization of the preceding tangential bound to the genuine
short Haar radial kernel, including the exact uniform dimensional constant. -/
theorem wedge_actual_tangential_shortHaar (hn:2≤n) :
    ∃ δ C:ℝ,0<δ ∧ 0<C ∧
      ∀ (b:OrthonormalBasis (Fin (n+2)) ℝ V) {p w:V},‖p‖=1→‖w‖=1→⟪p,w⟫_ℝ=0→
      ∀ {μ:Measure (orthogonalStabilizer (0:V))} [IsHaarMeasure μ] [IsProbabilityMeasure μ]
        {ν:Measure (orthogonalStabilizer p)} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
        {weight t:ℝ},0<weight→0<t→t<δ→MeasurableSet (shortRotationBall V t)→
      ∀ {M:Set V},Hypersurface M→∀ {G:V→ℝ},ContDiff ℝ 1 G→
        ∀ {x:V},‖x‖=1→x∉M→
        ENNReal.ofReal ‖wedgeActualTangential M weight t (shortHaarKernel μ ν w t) G x‖≤
          ENNReal.ofReal C*(∫⁻ y,wedgeOrderOneKernel n t (Real.arccos ⟪x,y⟫_ℝ)*
            ENNReal.ofReal (|G y|+‖surfaceGradient M G y‖) ∂surfaceMeasure M) := by
  obtain ⟨δ,C,hδ,hC,hK⟩:=radialCompactGreen_shortHaarKernel_bounds n hn
  have hN : 0<(n:ℝ)-1:=sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  refine ⟨min δ (π/2),(3*(n:ℝ)+7)*(C/((n:ℝ)-1)),lt_min hδ pi_div_two_pos,by positivity,?_⟩
  intro b p w hp hw hpw μ _ _ ν _ _ weight t hweight ht htd hB M hM G hG x hx hxM
  have htπ:t≤π/2:=htd.le.trans (min_le_right _ _)
  have hK':=hK b hp hw hpw (μ:=μ) (ν:=ν) hweight ht
    (htd.trans_le (min_le_left _ _)) hB
  have hI:=integrableOn_shortHaarKernel_radialElement (v:=w) μ ν hweight.le htπ hB n
  exact wedge_actual_tangential_order_bound hM hweight ht htπ (by positivity) hI
    (fun l hl=>by rw [abs_of_nonneg (hK'.1 l hl).1];exact (hK'.1 l hl).2.1) hG hx hxM

end YauGap.Rotation
