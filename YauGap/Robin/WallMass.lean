module

public import YauGap.Regularity.Identify
public import YauGap.Regularity.PullbackLimit

/-! # The wall mass form in flat coordinates -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set
open scoped InnerProductSpace ContDiff Topology

namespace YauGap.Robin

open Regularity

variable {n : ℕ} {M : Set (E (n+2))} {U D : Set (E n)} {Y : E n → E (n+2)}
    {f g : E n → ℝ}

abbrev ValueSpace (D : Set (E n)) := Lp ℝ 2 (jetMeasure D)

theorem positive_jacobian (hY : Patch M U Y) (hd : IsCompact D) (hD : D ⊆ U) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ D, d ≤ Area.jacobian Y x := by
  have hr := Area.regular_of_patch hY
  by_cases h : D.Nonempty
  · obtain ⟨z,hz,hm⟩ := hd.exists_isMinOn h ((Area.continuousOn_jacobian hr).mono hD)
    exact ⟨_, Area.jacobian_pos hr (hD hz), fun _ hx => hm hx⟩
  · exact ⟨1,one_pos,fun x hx => (h ⟨x,hx⟩).elim⟩

variable [CompactSpace D]

def valL2 (D : Set (E n)) [CompactSpace D] (f : E n → ℝ) : ValueSpace D :=
  jetValueL2 D (jetL2 D f)

theorem valL2_ae (hf : ∀ x ∈ D, ContDiffAt ℝ ∞ f x) :
    ∀ᵐ x : D ∂jetMeasure D, valL2 D f x = f x := by
  filter_upwards [jetValueL2_ae (jetL2 D f), jetL2_ae hf] with x h hx
  exact h.trans (congrArg valueSlot hx)

theorem valL2_sub (hf : ∀ x ∈ D, ContDiffAt ℝ ∞ f x)
    (hg : ∀ x ∈ D, ContDiffAt ℝ ∞ g x) :
    valL2 D (fun x => f x - g x) = valL2 D f - valL2 D g := by
  unfold valL2
  rw [jetL2_sub hf hg, map_sub]

theorem valL2_norm_sq (hf : ∀ x ∈ D, ContDiffAt ℝ ∞ f x) :
    ‖valL2 D f‖ ^ 2 = ∫ x in D, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_jetMeasure D]
  apply integral_congr_ae
  filter_upwards [valL2_ae hf] with x hx
  rw [hx, Real.inner_apply, sq]

def wallMass (D : Set (E n)) [CompactSpace D] (Y : E n → E (n+2)) :
    Bilin (ValueSpace D) :=
  integratedForm (jetMeasure D) (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
    (restrictC D (Area.jacobian Y))

theorem wallMass_valL2 (hY : Patch M U Y) (hD : D ⊆ U)
    (hf : ∀ x ∈ D, ContDiffAt ℝ ∞ f x) (hg : ∀ x ∈ D, ContDiffAt ℝ ∞ g x) :
    wallMass D Y (valL2 D f) (valL2 D g) =
      ∫ x in D, Area.jacobian Y x * (f x * g x) := by
  have hb := (Area.continuousOn_jacobian (Area.regular_of_patch hY)).mono hD
  rw [wallMass, integratedForm_apply, ← integral_jetMeasure D]
  apply integral_congr_ae
  filter_upwards [valL2_ae hf, valL2_ae hg] with x hx hy
  rw [hx, hy, restrictC, ContinuousMap.mkD_apply_of_continuousOn hb,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, mul_assoc]

theorem wallMass_lower (hY : Patch M U Y) (hD : D ⊆ U)
    {d : ℝ} (hd : ∀ x ∈ D, d ≤ Area.jacobian Y x)
    (hf : ∀ x ∈ D, ContDiffAt ℝ ∞ f x) :
    d * ‖valL2 D f‖ ^ 2 ≤ wallMass D Y (valL2 D f) (valL2 D f) := by
  have hK : IsCompact D := isCompact_iff_compactSpace.mpr inferInstance
  have hfc : ContinuousOn (fun x => f x ^ 2) D := fun x hx =>
    ((hf x hx).continuousAt.pow 2).continuousWithinAt
  have hJ := (Area.continuousOn_jacobian (Area.regular_of_patch hY)).mono hD
  rw [wallMass_valL2 hY hD hf hf, valL2_norm_sq hf, ← integral_const_mul]
  simp only [← sq]
  exact setIntegral_mono_on ((continuousOn_const.mul hfc).integrableOn_compact hK)
    ((hJ.mul hfc).integrableOn_compact hK) hK.measurableSet
    (fun x hx => mul_le_mul_of_nonneg_right (hd x hx) (sq_nonneg _))

theorem wallMass_chart (hY : Patch M U Y) (hD : D ⊆ U)
    {a b : E (n+2) → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    wallMass D Y (valL2 D (a ∘ Y)) (valL2 D (b ∘ Y)) =
      ∫ x in Y '' D, a x * b x ∂surfaceMeasure M := by
  have hK : IsCompact D := isCompact_iff_compactSpace.mpr inferInstance
  rw [wallMass_valL2 hY hD (smooth_comp_chart hY hD ha) (smooth_comp_chart hY hD hb),
    Area.integral_surface_chart (f := fun y => a y * b y) hY hK.measurableSet hD
      (ha.continuous.mul hb.continuous).aestronglyMeasurable]
  rfl

theorem wall_pullback_bound (hM : Hypersurface M) (hY : Patch M U Y) (hD : D ⊆ U)
    {d : ℝ} (hd : ∀ x ∈ D, d ≤ Area.jacobian Y x)
    {a : E (n+2) → ℝ} (ha : ContDiff ℝ ∞ a) :
    d * ‖valL2 D (a ∘ Y)‖ ^ 2 ≤ surfaceMass M a := by
  apply (wallMass_lower hY hD hd (smooth_comp_chart hY hD ha)).trans
  rw [wallMass_chart hY hD ha ha, surfaceMass]
  simp only [← sq]
  exact setIntegral_le_integral (integrable_surface_of_continuous hM (f := fun x => a x ^ 2) (ha.continuous.pow 2))
    (Eventually.of_forall (fun _ => sq_nonneg _))

end YauGap.Robin
