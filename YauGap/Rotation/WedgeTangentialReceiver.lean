module

public import YauGap.Rotation.WedgeTangentialIBP

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real Function
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

private theorem wedge_abs_sub_le (a b:ℝ) : |a-b|≤|a|+|b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

/-- Pointwise bound for the integrated source expression; no curvature norm. -/
theorem wedge_tangential_remainder_bound {M:Set V} (hM:Hypersurface M)
    {x y:V} (hx:‖x‖=1) (hy:y∈M) (v:V)
    (hs:⟪x,y⟫_ℝ∈Icc 0 1) {G:V→ℝ} (hG:ContDiff ℝ 1 G) :
    let a:=wedgeTransportCoeff x v
    |(n:ℝ)*G y*⟪v,y⟫_ℝ-⟪surfaceGradient M G y,v⟫_ℝ-
      ((n:ℝ)*(G y*a y)*⟪x,y⟫_ℝ-
       ⟪surfaceGradient M (fun z=>G z*a z) y,x⟫_ℝ)|≤
      (3*(n:ℝ)+7)*‖v‖*(|G y|+‖surfaceGradient M G y‖) := by
  let a:=wedgeTransportCoeff x v
  have ha:=wedgeTransportCoeff_smooth x v
  have hy1:=hM.2.2.1 y hy
  have hcoeff: |a y|≤2*‖v‖ := (wedgeTransportCoeff_bounds hx hy1 v 0 hs).1
  have hda: |⟪surfaceGradient M a y,x⟫_ℝ|≤4*‖v‖ := by
    rw [wedge_surfaceGradient_pair hM hy]
    have hh := mul_le_mul_of_nonneg_left (wedge_surfaceTangent_norm_le hM hy x)
      (show 0≤4*‖v‖ by positivity)
    rw [hx,mul_one] at hh
    exact ((wedgeTransportCoeff_bounds hx hy1 v (surfaceTangent M y x) hs).2).trans hh
  have h1:|⟪v,y⟫_ℝ|≤‖v‖:=by simpa [hy1] using abs_real_inner_le_norm v y
  have h2:|⟪x,y⟫_ℝ|≤1:=by simpa [hx,hy1] using abs_real_inner_le_norm x y
  have h3:|⟪surfaceGradient M G y,v⟫_ℝ|≤‖surfaceGradient M G y‖*‖v‖:=abs_real_inner_le_norm _ _
  have h4:|⟪surfaceGradient M G y,x⟫_ℝ|≤‖surfaceGradient M G y‖:=by
    simpa [hx] using abs_real_inner_le_norm (surfaceGradient M G y) x
  dsimp only
  change |(n:ℝ)*G y*⟪v,y⟫_ℝ-⟪surfaceGradient M G y,v⟫_ℝ-
      ((n:ℝ)*(G y*a y)*⟪x,y⟫_ℝ-⟪surfaceGradient M (fun z=>G z*a z) y,x⟫_ℝ)|≤_
  rw [local_surfaceGradient_product M _ _ y (hG.differentiable (by simp) y)
    (ha.differentiable (by simp) y),inner_add_left,real_inner_smul_left,real_inner_smul_left]
  calc
    _≤|(n:ℝ)*G y*⟪v,y⟫_ℝ-⟪surfaceGradient M G y,v⟫_ℝ|+
      |(n:ℝ)*(G y*a y)*⟪x,y⟫_ℝ-
        (G y*⟪surfaceGradient M a y,x⟫_ℝ+a y*⟪surfaceGradient M G y,x⟫_ℝ)| :=
      wedge_abs_sub_le _ _
    _≤(|(n:ℝ)*G y*⟪v,y⟫_ℝ|+|⟪surfaceGradient M G y,v⟫_ℝ|)+
      (|(n:ℝ)*(G y*a y)*⟪x,y⟫_ℝ|+
        (|G y*⟪surfaceGradient M a y,x⟫_ℝ|+|a y*⟪surfaceGradient M G y,x⟫_ℝ|)) :=
      add_le_add (wedge_abs_sub_le _ _) ((wedge_abs_sub_le _ _).trans
        (add_le_add_right (abs_add_le _ _) _))
    _≤((n:ℝ)* |G y| *‖v‖+‖surfaceGradient M G y‖*‖v‖)+
      ((n:ℝ)*(|G y| *(2*‖v‖))*1+(|G y| *(4*‖v‖)+(2*‖v‖)*‖surfaceGradient M G y‖)) := by
      simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ))]
      gcongr
    _≤_ := by
      have hn : 0≤(n:ℝ):=by positivity
      have hv : 0≤‖v‖:=norm_nonneg _
      nlinarith only [mul_nonneg hv (abs_nonneg (G y)),
        mul_nonneg hv (norm_nonneg (surfaceGradient M G y)),
        mul_nonneg hn (mul_nonneg hv (norm_nonneg (surfaceGradient M G y)))]

/-- On a fixed output point outside the interface, use the globally C¹
representative of the actual Green kernel. Source support excludes the
antipodal half, so the transport is smooth on its effective support. -/
theorem wedge_tangential_integral_bound {M:Set V} (hM:Hypersurface M)
    (x:V) (hx:‖x‖=1) {J G:V→ℝ} (hJ:ContDiff ℝ 1 J) (hJc:HasCompactSupport J)
    (hG:ContDiff ℝ 1 G)
    (hSupp:∀ y∈M,⟪x,y⟫_ℝ<0→J y=0 ∧ fderiv ℝ J y=0) :
    ‖∫ y,G y • directSphereTransport y x (surfaceGradient M J y) ∂surfaceMeasure M‖≤
      (3*(n:ℝ)+7)*∫ y,|J y| *(|G y|+‖surfaceGradient M G y‖) ∂surfaceMeasure M := by
  let μ:=surfaceMeasure M
  let D (y:V):V:=G y • directSphereTransport y x (surfaceGradient M J y)
  let Q (y:V):ℝ:=|J y| *(|G y|+‖surfaceGradient M G y‖)
  have hC {g:V→ℝ} (hg:ContDiff ℝ 1 g) := continuousOn_surfaceGradient hM.2.2.2.1 hg
  have hI (w f:V→ℝ) (hw:ContDiff ℝ 1 w) (hf:ContDiff ℝ 1 f) (b:V) :
      Integrable (fun y=>w y*⟪surfaceGradient M f y,b⟫_ℝ) μ :=
    surface_integrable_of_continuousOn hM (hw.continuous.continuousOn.mul ((hC hf).inner continuousOn_const))
  have hIQ : Integrable Q μ := surface_integrable_of_continuousOn hM
    (hJ.continuous.abs.continuousOn.mul (hG.continuous.abs.continuousOn.add (hC hG).norm))
  have hQ : 0≤∫ y,Q y∂μ:=integral_nonneg fun y=>by dsimp [Q]; positivity
  have hSC (y:V) (hy:y∈M) : ⟪x,y⟫_ℝ≤1 := by
    have h:=real_inner_le_norm x y
    rwa [hx,hM.2.2.1 y hy,one_mul] at h
  have hDJ (y:V) (hy:y∈M) (hy':⟪x,y⟫_ℝ<0) : surfaceGradient M J y=0 := by
    simp [surfaceGradient,gradient,(hSupp y hy hy').2]
  have hD : Integrable D μ := by
    have hDcont : ContinuousOn D M := by
      let E (y:V):V:=G y • (surfaceGradient M J y-
        (⟪x,surfaceGradient M J y⟫_ℝ/wedgeTransportDenom ⟪x,y⟫_ℝ) • (x+y))
      have hE : ContinuousOn E M := by
        have hA:=hC hJ
        have hB:ContinuousOn (fun y=>⟪x,surfaceGradient M J y⟫_ℝ/wedgeTransportDenom ⟪x,y⟫_ℝ) M :=
          (continuousOn_const.inner hA).div
            (wedgeTransportDenom_smooth.continuous.comp (innerSL ℝ x).continuous).continuousOn
            (fun y _=>(wedgeTransportDenom_pos _).ne')
        exact hG.continuous.continuousOn.smul
          (hA.sub (hB.smul (continuousOn_const.add continuousOn_id)))
      apply hE.congr
      intro y hy
      by_cases hpos:0≤⟪x,y⟫_ℝ
      · have hS:⟪x,y⟫_ℝ∈Icc 0 1:=⟨hpos,hSC y hy⟩
        have hB:⟪x,y⟫_ℝ∈closedBall (1/2:ℝ) (3/4:ℝ):=by
          rw [mem_closedBall,Real.dist_eq,abs_le]
          exact ⟨by linarith [hS.1],by linarith [hS.2]⟩
        simp [D,E,directSphereTransport,wedgeTransportDenom,
          wedgeTransportBump.one_of_mem_closedBall hB]
      · simp [D,E,directSphereTransport,hDJ y hy (lt_of_not_ge hpos)]
    letI : IsFiniteMeasure μ:=surfaceMeasure_finite hM.1 hM.2.2.2.1
    have h := hDcont.integrableOn_compact (μ:=μ) hM.1
    simpa only [μ,IntegrableOn,surfaceMeasure,Measure.restrict_restrict hM.1.measurableSet,inter_self] using h
  have hBound (v:V) :
      |⟪∫ y,D y ∂μ,v⟫_ℝ|≤(3*(n:ℝ)+7)*‖v‖*(∫ y,Q y ∂μ) := by
    let a:=wedgeTransportCoeff x v
    let B (y:V):ℝ:=(n:ℝ)*G y*⟪v,y⟫_ℝ-⟪surfaceGradient M G y,v⟫_ℝ
    let C (y:V):ℝ:=(n:ℝ)*(G y*a y)*⟪x,y⟫_ℝ-
      ⟪surfaceGradient M (fun z=>G z*a z) y,x⟫_ℝ
    have ha : ContDiff ℝ 1 a := (wedgeTransportCoeff_smooth x v).of_le (by simp)
    have hGa : ContDiff ℝ 1 (fun z=>G z*a z) := hG.mul ha
    have hBC : Integrable (fun y=>J y*B y) μ ∧ Integrable (fun y=>J y*C y) μ := by
      constructor
      · exact surface_integrable_of_continuousOn hM (hJ.continuous.continuousOn.mul
          (((continuous_const.mul hG.continuous).mul (innerSL ℝ v).continuous).continuousOn.sub
            ((hC hG).inner continuousOn_const)))
      · exact surface_integrable_of_continuousOn hM (hJ.continuous.continuousOn.mul
          (((continuous_const.mul hGa.continuous).mul (innerSL ℝ x).continuous).continuousOn.sub
            ((hC hGa).inner continuousOn_const)))
    have hE : (∫ y,⟪D y,v⟫_ℝ ∂μ)=
        (∫ y,G y*⟪surfaceGradient M J y,v⟫_ℝ ∂μ)-
          (∫ y,(G y*a y)*⟪surfaceGradient M J y,x⟫_ℝ ∂μ) := by
      rw [←integral_sub (hI G J hG hJ v) (hI _ J hGa hJ x)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
      by_cases hpos:0≤⟪x,y⟫_ℝ
      · unfold D
        rw [real_inner_smul_left,wedge_transport_pair_algebra v ⟨hpos,hSC y hy⟩]
        dsimp [a]
        ring
      · simp [D,directSphereTransport,hDJ y hy (lt_of_not_ge hpos)]
    have hForm : ⟪∫ y,D y ∂μ,v⟫_ℝ=∫ y,J y*(B y-C y) ∂μ:=by
      have he : ⟪∫ y,D y ∂μ,v⟫_ℝ=∫ y,⟪D y,v⟫_ℝ ∂μ := calc
        _=⟪v,∫ y,D y ∂μ⟫_ℝ:=real_inner_comm _ _
        _=∫ y,⟪v,D y⟫_ℝ ∂μ:=(integral_inner hD v).symm
        _=_:=integral_congr_ae (ae_of_all _ fun y=>real_inner_comm _ _)
      rw [he,hE,wedge_green_weighted_linear hM v hJ hJc hG,
        wedge_green_weighted_linear hM x hJ hJc hGa]
      change (∫ y,J y*B y∂μ)-(∫ y,J y*C y∂μ)=_
      rw [←integral_sub hBC.1 hBC.2]
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by ring
    rw [hForm]
    refine abs_integral_le_integral_abs.trans ?_
    have hI' : Integrable (fun y=>|J y*(B y-C y)|) μ := by
      have he : (fun y=>J y*(B y-C y))=(fun y=>J y*B y-J y*C y):=by funext y; ring
      simp_rw [mul_sub]
      exact (hBC.1.sub hBC.2).abs
    rw [←integral_const_mul]
    apply integral_mono_ae hI' (hIQ.const_mul _)
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    by_cases hs:0≤⟪x,y⟫_ℝ
    · rw [abs_mul]
      have he:=wedge_tangential_remainder_bound hM hx hy v ⟨hs,hSC y hy⟩ hG
      change |B y-C y|≤_ at he
      calc
        _≤|J y| *((3*(n:ℝ)+7)*‖v‖*(|G y|+‖surfaceGradient M G y‖)) :=
          mul_le_mul_of_nonneg_left he (abs_nonneg _)
        _=_:=by dsimp [Q]; ring
    · simp [Q,(hSupp y hy (lt_of_not_ge hs)).1]
  let I:=∫ y,D y∂μ
  change ‖I‖≤_
  have hb:=hBound I
  change |⟪I,I⟫_ℝ|≤_ at hb
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at hb
  by_cases hI0:I=0
  · rw [hI0,norm_zero]
    exact mul_nonneg (by positivity) hQ
  · have hp:0<‖I‖:=norm_pos_iff.mpr hI0
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hb]

end YauGap.Rotation
