module

public import YauGap.Rotation.WedgeTangentialGreen
public import YauGap.Rotation.ExponentialRadialProfile
public import YauGap.Rotation.RootWedgeTransport
public import YauGap.Sampling.VolumeCollarExtensions

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real Function
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem wedge_radialGreen_derivative_outer (n:ℕ) {weight t:ℝ} {k:ℝ→ℝ}
    (hweight:0<weight) (ht:0<t) (htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {l:ℝ} (hl:t≤l) : deriv (radialCompactGreen n weight t k) l=0 := by
  rcases hl.eq_or_lt with rfl|h
  · exact (radialCompactGreen_hasDerivAt_outerEdge n hweight ht htπ hI).deriv
  · have he : radialCompactGreen n weight t k=ᶠ[𝓝 l] fun _=>0 :=
      (show ∀ᶠ a in 𝓝 l, a ∈ Ioi t from Ioi_mem_nhds h).mono fun a ha=>radialCompactGreen_outer n weight t k ha.le
    rw [he.deriv_eq,deriv_const]

theorem wedge_radialGreen_C1 (n:ℕ) {weight t:ℝ} {k:ℝ→ℝ} (hweight:0<weight) (ht:0<t) (htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t)) :
    ContDiffOn ℝ 1 (radialCompactGreen n weight t k) (Ioi 0) := by
  let K:=radialCompactGreen n weight t k
  let Q := (Iic t).piecewise (radialRotationFlux n weight t k) (fun _=>0)
  have hqt : radialRotationFlux n weight t k t=0:=by simp [radialRotationFlux,radialRotationTail]
  have hTail : ContinuousOn (radialRotationTail n weight t k) (Icc 0 t) := by
    have hI' : IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (uIcc 0 t) := by rwa [uIcc_of_le ht.le]
    unfold radialRotationTail
    rw [←uIcc_of_le ht.le]
    exact intervalIntegral.continuousOn_primitive_interval_left hI'
  have hFlux : ContinuousOn (radialRotationFlux n weight t k) (Ioc 0 t) := by
    refine (hTail.mono Ioc_subset_Icc_self).div
      (continuous_const.mul (Real.continuous_sin.pow _)).continuousOn (fun a ha=>?_ )
    exact (mul_pos hweight (pow_pos (Real.sin_pos_of_pos_of_lt_pi ha.1
      (ha.2.trans_lt (htπ.trans_lt (by linarith [pi_pos])))) _)).ne'
  have hQ : ContinuousOn Q (Ioi 0) := by
    apply ContinuousOn.piecewise
    · intro a ha
      have he:a=t:=mem_singleton_iff.mp (frontier_Iic_subset t ha.2)
      simp [he,hqt]
    · rw [isClosed_Iic.closure_eq]
      exact hFlux.mono (fun a ha=>⟨ha.1,ha.2⟩)
    · exact continuousOn_const
  have hD : DifferentiableOn ℝ K (Ioi 0) := by
    intro l hl
    rcases lt_trichotomy l t with h|rfl|h
    · exact (radialCompactGreen_hasDerivAt n hweight htπ hl h hI).differentiableAt.differentiableWithinAt
    · exact (radialCompactGreen_hasDerivAt_outerEdge n hweight ht htπ hI).differentiableAt.differentiableWithinAt
    · have he : K=ᶠ[𝓝 l] fun _=>0 :=
        (show ∀ᶠ a in 𝓝 l, a ∈ Ioi t from Ioi_mem_nhds h).mono fun a ha=>radialCompactGreen_outer n weight t k ha.le
      exact (differentiableAt_const (c:=(0:ℝ))).congr_of_eventuallyEq he |>.differentiableWithinAt
  have he : EqOn (deriv K) (fun l=>-Q l) (Ioi 0) := by
    intro l hl
    by_cases hh:l<t
    · rw [(radialCompactGreen_hasDerivAt n hweight htπ hl hh hI).deriv]
      simp [Q,hh.le]
    · have hle:=le_of_not_gt hh
      rw [wedge_radialGreen_derivative_outer n hweight ht htπ hI hle]
      rcases hle.eq_or_lt with rfl|h
      · simp [Q,hqt]
      · simp [Q,not_le.mpr h]
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n:=0) isOpen_Ioi).mpr
  exact ⟨hD,by simp,(contDiffOn_zero.mpr hQ.neg).congr he⟩

/-- Actual angular kernel on the ambient hyperplane chart, C¹ away from the
diagonal. Its apparent antipodal singularity lies in an open zero region. -/
theorem wedge_angularGreen_C1 {weight t:ℝ} {k:ℝ→ℝ} (hweight:0<weight) (ht:0<t) (htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t)) (x:V) :
    ContDiffOn ℝ 1 (fun y:V=>radialCompactGreen n weight t k (Real.arccos ⟪x,y⟫_ℝ))
      {y|⟪x,y⟫_ℝ<1} := by
  let K:=radialCompactGreen n weight t k
  have hK:=wedge_radialGreen_C1 n hweight ht htπ hI
  intro y hy
  change ⟪x,y⟫_ℝ<1 at hy
  by_cases hnear:(-1:ℝ)<⟪x,y⟫_ℝ
  · have hp:0<Real.arccos ⟪x,y⟫_ℝ:=Real.arccos_pos.mpr hy
    have hA:=Real.contDiffAt_arccos (n:=1) (ne_of_gt hnear) (ne_of_lt hy)
    exact ((hK.contDiffAt (Ioi_mem_nhds hp)).comp y
      (hA.comp y (innerSL ℝ x).contDiff.contDiffAt)).contDiffWithinAt
  · have hle:⟪x,y⟫_ℝ≤ -1:=le_of_not_gt hnear
    have hN : ∀ᶠ z in 𝓝 y, ⟪x,z⟫_ℝ<0:=
      (innerSL ℝ x).continuous.continuousAt.tendsto (Iio_mem_nhds (show (innerSL ℝ x) y<0 by change ⟪x,y⟫_ℝ<0; linarith))
    have he : (fun z:V=>K (Real.arccos ⟪x,z⟫_ℝ))=ᶠ[𝓝 y] fun _=>0 := by
      filter_upwards [hN] with z hz
      have hl:π/2≤Real.arccos ⟪x,z⟫_ℝ:=by
        rw [←Real.arccos_zero]
        exact Real.arccos_le_arccos hz.le
      exact radialCompactGreen_outer n weight t k (htπ.trans hl)
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

/-- The compact hypersurface does not meet the diagonal of an off-interface
output pole. Thus the true singular Green kernel admits a compactly
supported C¹ extension agreeing in a neighborhood of every source point. -/
theorem wedge_kernel_extension {M:Set V} (hM:Hypersurface M) {weight t:ℝ} {k:ℝ→ℝ}
    (hweight:0<weight) (ht:0<t) (htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (x:V) (hx:‖x‖=1) (hxM:x∉M) :
    ∃ J:V→ℝ, ContDiff ℝ 1 J ∧ HasCompactSupport J ∧
      ∀ y∈M,J=ᶠ[𝓝 y] fun z=>radialCompactGreen n weight t k (Real.arccos ⟪x,z⟫_ℝ) := by
  let U : Set V := {y|⟪x,y⟫_ℝ<1}∩ball 0 2
  have hU : IsOpen U := (isOpen_lt (innerSL ℝ x).continuous continuous_const).inter isOpen_ball
  have hMU : M⊆U := by
    intro y hy
    have hy1:=hM.2.2.1 y hy
    have hneq : y≠x := fun h=>hxM (h ▸ hy)
    have hpos : 0<‖x-y‖^2:=sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hneq.symm))
    rw [norm_sub_sq_real,hx,hy1] at hpos
    norm_num at hpos
    refine ⟨by change ⟪x,y⟫_ℝ<1; linarith,?_⟩
    simp [mem_ball,dist_zero_right,hy1]
  obtain ⟨O,hO,hMO,hOU⟩:=normal_exists_closure_subset hM.1.isClosed hU hMU
  obtain ⟨P,hP,hMP,hPO⟩:=normal_exists_closure_subset hM.1.isClosed hO hMO
  obtain ⟨χ,hχ,_,hSupp,hOne⟩:=exists_contDiff_support_eq_eq_one_iff (n:=(⊤:ℕ∞)) hO
    isClosed_closure (hPO.trans (Subset.refl O))
  let K (y:V):ℝ:=radialCompactGreen n weight t k (Real.arccos ⟪x,y⟫_ℝ)
  let J (y:V):ℝ:=χ y*K y
  have hχs : tsupport χ⊆U := by
    change closure (support χ)⊆U
    rw [hSupp]
    exact hOU
  have hK : ContDiffOn ℝ 1 K U := (wedge_angularGreen_C1 hweight ht htπ hI x).mono inter_subset_left
  have hJ : ContDiff ℝ 1 J := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy:y∈tsupport χ
    · exact (hχ.contDiffAt.of_le (by simp)).mul (hK.contDiffAt (hU.mem_nhds (hχs hy)))
    · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
      have hzero:χ z=0:=notMem_support.mp (fun h=>hz (subset_closure h))
      simp [J,hzero]
  have hχc : HasCompactSupport χ := by
    apply (isCompact_closedBall (0:V) 2).of_isClosed_subset (isClosed_tsupport χ)
    exact hχs.trans (inter_subset_right.trans ball_subset_closedBall)
  refine ⟨J,hJ,hχc.mul_right,?_⟩
  intro y hy
  filter_upwards [hP.mem_nhds (hMP hy)] with z hz
  change χ z*K z=K z
  rw [(hOne z).1 (subset_closure hz),one_mul]

end YauGap.Rotation
