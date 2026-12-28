module

public import YauGap.Sampling.VolumeCollarEnergy
public import YauGap.Sampling.VolumeSphereSmooth

@[expose] public section

namespace YauGap.Sampling

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The cutoff-weighted local piecewise expression in ambient
coordinates. -/
noncomputable def volumeCollarPatch (ψ : F → ℝ) (Y : F → E × ℝ) (a b : E × ℝ → ℝ) (x : F) : ℝ :=
  ψ x * volumePiecewiseTrace a b (Y x)

/-- The cutoff-weighted smooth local replacement. -/
noncomputable def volumeCollarPatchApprox (ψ : F → ℝ) (Y : F → E × ℝ)
    (a b : E × ℝ → ℝ) (ε : ℝ) (x : F) : ℝ :=
  ψ x * volumeCollarApprox a b ε (Y x)

/-- The chart inverse need only be smooth on a neighborhood of the
cutoff support. -/
theorem contDiff_volumeCollarPatchApprox (ψ : F → ℝ) (Y : F → E × ℝ)
    (a b : E × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {O : Set F} (hO : IsOpen O) (hY : ContDiffOn ℝ ∞ Y O) (h_support : tsupport ψ ⊆ O)
    {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (volumeCollarPatchApprox ψ Y a b ε) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport ψ
  · exact hψ.contDiffAt.mul ((contDiff_volumeCollarApprox a b ha hb hε).contDiffAt.comp x
      (hY.contDiffAt (hO.mem_nhds (h_support hx))))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
    have hz : ψ y = 0 := notMem_support.1 (fun hy' => hy (subset_closure hy'))
    simp [volumeCollarPatchApprox, hz]

/-- The cutoff-weighted expression is unchanged on the interface and
at points where the cutoff vanishes. -/
theorem volumeCollarPatchApprox_eq_of_transverse_zero (ψ : F → ℝ) (Y : F → E × ℝ)
    (a b : E × ℝ → ℝ) (ε : ℝ) (x : F) (h_zero : ψ x = 0 ∨ (Y x).2 = 0) :
    volumeCollarPatchApprox ψ Y a b ε x = volumeCollarPatch ψ Y a b x := by
  rcases h_zero with hψ | hY
  · simp [volumeCollarPatchApprox, volumeCollarPatch, hψ]
  · have h_coord : Y x = ((Y x).1, 0) := Prod.ext rfl hY
    rw [volumeCollarPatchApprox, volumeCollarPatch, h_coord, volumeCollarApprox_at_trace]
    simp [volumePiecewiseTrace]

/-- Off the interface, the cutoff-weighted replacement eventually
agrees with the original in a full ambient neighborhood. -/
theorem volumeCollarPatchApprox_eventuallyEq (ψ : F → ℝ) (Y : F → E × ℝ)
    (a b : E × ℝ → ℝ) {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) (hε_lim : Tendsto ε atTop (𝓝 0))
    (x : F) (h_cont : x ∈ tsupport ψ → ContinuousAt Y x)
    (h_away : x ∉ tsupport ψ ∨ (Y x).2 ≠ 0) :
    ∀ᶠ j in atTop, volumeCollarPatchApprox ψ Y a b (ε j) =ᶠ[𝓝 x] volumeCollarPatch ψ Y a b := by
  by_cases hx : x ∈ tsupport ψ
  · have htx := h_away.resolve_left (not_not_intro hx)
    have h_pos : 0 < |(Y x).2| / 2 := by positivity [abs_pos.2 htx]
    have h_lim : ∀ᶠ j in atTop, ε j < |(Y x).2| / 2 := hε_lim (gt_mem_nhds h_pos)
    filter_upwards [h_lim] with j hj
    have hc : ContinuousAt (fun y => |(Y y).2|) x := continuous_abs.continuousAt.comp (h_cont hx).snd
    have h_x : 2 * ε j < |(Y x).2| := by linarith
    have hy : ∀ᶠ y in 𝓝 x, 2 * ε j < |(Y y).2| := hc (lt_mem_nhds h_x)
    filter_upwards [hy] with y hy'
    rw [volumeCollarPatchApprox, volumeCollarPatch, volumeCollarApprox_eq_outside a b (hε j) (Y y) hy'.le]
  · apply Eventually.of_forall
    intro j
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
    exact volumeCollarPatchApprox_eq_of_transverse_zero ψ Y a b (ε j) y
      (Or.inl (notMem_support.1 (fun hy' => hy (subset_closure hy'))))

/-- A bounded pair of ported traces remains bounded after the collar
interpolation because the two scalar weights are nonnegative and sum to one. -/
theorem abs_volumeCollarApprox_le (a b : E × ℝ → ℝ) (ε : ℝ) (p : E × ℝ) {L : ℝ}
    (h₀ : |a (p.1, 0)| ≤ L) (ha : |a p| ≤ L) (hb : |b p| ≤ L) :
    |volumeCollarApprox a b ε p| ≤ L := by
  let w := volumeCollarBump (p.2 / ε)
  have hw₀ : 0 ≤ w := volumeCollarBump.nonneg
  have hw₁ : 0 ≤ 1 - w := sub_nonneg.2 volumeCollarBump.le_one
  have h_piece : |volumePiecewiseTrace a b p| ≤ L := by
    unfold volumePiecewiseTrace
    split <;> assumption
  calc
    _ ≤ w * |a (p.1, 0)| + (1 - w) * |volumePiecewiseTrace a b p| := by
      change |w * a (p.1, 0) + (1 - w) * volumePiecewiseTrace a b p| ≤ _
      simpa only [abs_mul, abs_of_nonneg hw₀, abs_of_nonneg hw₁] using
        abs_add_le (w * a (p.1, 0)) ((1 - w) * volumePiecewiseTrace a b p)
    _ ≤ w * L + (1 - w) * L := add_le_add (mul_le_mul_of_nonneg_left h₀ hw₀)
      (mul_le_mul_of_nonneg_left h_piece hw₁)
    _ = _ := by ring

/-- The ambient derivative of the chart-cutoff replacement is uniformly
bounded through the collar. The constants record the cutoff, inverse
chart, local values and the common-trace slope estimates. -/
theorem norm_fderiv_volumeCollarPatchApprox_le
    (ψ : F → ℝ) (Y : F → E × ℝ) (a b : E × ℝ → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {O : Set F} (hO : IsOpen O) (hY : ContDiffOn ℝ ∞ Y O) (h_support : tsupport ψ ⊆ O)
    {ε L M Kψ Kd KY Kz : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (h_Kψ : 0 ≤ Kψ) (h_Kd : 0 ≤ Kd) (h_KY : 0 ≤ KY) (h_Kz : 0 ≤ Kz)
    (x : F)
    (h_data : x ∈ tsupport ψ → |ψ x| ≤ Kψ ∧ ‖fderiv ℝ ψ x‖ ≤ Kd ∧ ‖fderiv ℝ Y x‖ ≤ KY ∧
      |a ((Y x).1, 0)| ≤ Kz ∧ |a (Y x)| ≤ Kz ∧ |b (Y x)| ≤ Kz ∧
      ‖fderiv ℝ (fun p : E × ℝ => a (p.1, 0)) (Y x)‖ ≤ L ∧
      ‖fderiv ℝ a (Y x)‖ ≤ L ∧ ‖fderiv ℝ b (Y x)‖ ≤ L ∧
      |a (Y x) - a ((Y x).1, 0)| ≤ L * |(Y x).2| ∧
      |b (Y x) - a ((Y x).1, 0)| ≤ L * |(Y x).2|)
    (h_bump : ∀ t ∈ Icc (-2 : ℝ) 2, ‖fderiv ℝ volumeCollarBump t‖ ≤ M) :
    ‖fderiv ℝ (volumeCollarPatchApprox ψ Y a b ε) x‖ ≤
      Kψ * ((3 * L + 2 * L * M) * KY) + Kz * Kd := by
  by_cases hx : x ∈ tsupport ψ
  · obtain ⟨h_ψval, h_ψd, h_Yd, h_aval₀, h_aval, h_bval, h_trace, h_a, h_b, h_adiff, h_bdiff⟩ := h_data hx
    let U := volumeCollarApprox a b ε
    have h_U := contDiff_volumeCollarApprox a b ha hb hε
    have h_val : |U (Y x)| ≤ Kz := abs_volumeCollarApprox_le a b ε (Y x) h_aval₀ h_aval h_bval
    have h_deriv : ‖fderiv ℝ U (Y x)‖ ≤ 3 * L + 2 * L * M :=
      norm_fderiv_volumeCollarApprox_le a b ha hb hε hL hM (Y x) h_trace h_a h_b h_adiff h_bdiff h_bump
    have h_Y := (hY.contDiffAt (hO.mem_nhds (h_support hx))).differentiableAt (by simp)
    have h_comp := ((h_U.differentiable (by simp) (Y x)).hasFDerivAt.comp x h_Y.hasFDerivAt)
    have h_product := ((hψ.differentiable (by simp) x).hasFDerivAt.mul h_comp)
    change ‖fderiv ℝ (ψ * (U ∘ Y)) x‖ ≤ _
    rw [h_product.fderiv]
    calc
      _ ≤ ‖ψ x • (fderiv ℝ U (Y x)).comp (fderiv ℝ Y x)‖ + ‖U (Y x) • fderiv ℝ ψ x‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add
          (mul_le_mul h_ψval ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul h_deriv h_Yd (norm_nonneg _) (by positivity))) (norm_nonneg _) h_Kψ)
          (mul_le_mul h_val h_ψd (norm_nonneg _) h_Kz)
  · have h_eq : volumeCollarPatchApprox ψ Y a b ε =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
      have hz : ψ y = 0 := notMem_support.1 (fun hy' => hy (subset_closure hy'))
      simp [volumeCollarPatchApprox, hz]
    rw [h_eq.fderiv_eq, fderiv_const_apply, norm_zero]
    positivity

end YauGap.Sampling
