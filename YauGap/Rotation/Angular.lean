module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Metric Set
open scoped InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The component of a vector perpendicular to a unit normal. -/
def perpComponent (u z : F) : F := z - ⟪z, u⟫_ℝ • u

theorem norm_perpComponent_sq {u : F} (hu : ‖u‖ = 1) (z : F) :
    ‖perpComponent u z‖ ^ 2 = ‖z‖ ^ 2 - ⟪z, u⟫_ℝ ^ 2 := by
  rw [perpComponent, norm_sub_sq_real, real_inner_smul_right, norm_smul, hu, mul_one,
    Real.norm_eq_abs, sq_abs]
  ring

theorem angular_sq_eq {u z : F} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) :
    ‖perpComponent u z‖ ^ 2 = 1 - ⟪u, z⟫_ℝ ^ 2 := by
  rw [norm_perpComponent_sq hu, hz, one_pow, real_inner_comm u z]

theorem norm_perpComponent_le {u : F} (hu : ‖u‖ = 1) (z : F) :
    ‖perpComponent u z‖ ≤ ‖z‖ := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  rw [norm_perpComponent_sq hu]
  linarith [sq_nonneg ⟪z, u⟫_ℝ]

/-- The infinitesimal rotation in the plane of orthonormal vectors `z,v`. -/
def planarGenerator (z v : F) : F →L[ℝ] F :=
  (innerSL ℝ z).smulRight v - (innerSL ℝ v).smulRight z

@[simp]
theorem planarGenerator_apply (z v w : F) :
    planarGenerator z v w = ⟪z, w⟫_ℝ • v - ⟪v, w⟫_ℝ • z := rfl

theorem planarGenerator_skew (z v w₁ w₂ : F) :
    ⟪planarGenerator z v w₁, w₂⟫_ℝ = -⟪w₁, planarGenerator z v w₂⟫_ℝ := by
  simp only [planarGenerator_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm w₁ v, real_inner_comm w₁ z]
  ring

theorem planarGenerator_fixes (z v y : F) (hz : ⟪z, y⟫_ℝ = 0) (hv : ⟪v, y⟫_ℝ = 0) :
    planarGenerator z v y = 0 := by simp [hz, hv]

theorem planarGenerator_moves_normal {z v : F} (hz : ‖z‖ = 1) (hvz : ⟪v, z⟫_ℝ = 0) :
    planarGenerator z v z = v := by
  simp [hz, hvz]

/-- A direction perpendicular to the test normal is unchanged by the test projection. -/
theorem perpComponent_planarGenerator {u z v : F} (hz : ‖z‖ = 1)
    (hvz : ⟪v, z⟫_ℝ = 0) (hvu : ⟪v, u⟫_ℝ = 0) :
    perpComponent u (planarGenerator z v z) = v := by
  rw [planarGenerator_moves_normal hz hvz]
  simp [perpComponent, hvu]

/-- A unit planar generator has exactly the trace normalization of the group metric. -/
theorem planarGenerator_trace_normalization [FiniteDimensional ℝ F] {z v : F}
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hvz : ⟪v, z⟫_ℝ = 0) :
    let A := (planarGenerator z v).toLinearMap;
    -(LinearMap.trace ℝ F (A * A)) / 2 = 1 := by
  let A := (planarGenerator z v).toLinearMap
  have hzv : ⟪z, v⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hA : A * A = -((innerSL ℝ z).toLinearMap.smulRight z) -
      (innerSL ℝ v).toLinearMap.smulRight v := by
    ext w
    change planarGenerator z v (planarGenerator z v w) = _
    simp [inner_sub_right, real_inner_smul_right, hzv, hvz, hz, hv, neg_smul]
    abel
  change -(LinearMap.trace ℝ F (A * A)) / 2 = 1
  rw [hA, map_sub, map_neg, LinearMap.trace_smulRight, LinearMap.trace_smulRight]
  norm_num [hz, hv]

/-- In sphere dimension at least three, a stabilizer direction can move one normal by a
unit vector perpendicular to the other normal. -/
theorem exists_stabilizer_generator [FiniteDimensional ℝ F]
    (hF : 3 < Module.finrank ℝ F) {y z u : F} (hz : ‖z‖ = 1) (hyz : ⟪z, y⟫_ℝ = 0) :
    ∃ A : F →L[ℝ] F, A y = 0 ∧
      (∀ w₁ w₂, ⟪A w₁, w₂⟫_ℝ = -⟪w₁, A w₂⟫_ℝ) ∧
      -(LinearMap.trace ℝ F (A.toLinearMap * A.toLinearMap)) / 2 = 1 ∧
      ‖perpComponent u (A z)‖ = 1 := by
  classical
  let s : Finset F := {y, z, u}
  let P := Submodule.span ℝ (s : Set F)
  have hcard : s.card ≤ 3 := by
    have h₁ := Finset.card_insert_le y ({z, u} : Finset F)
    have h₂ := Finset.card_insert_le z ({u} : Finset F)
    simp only [Finset.card_singleton] at h₂
    change s.card ≤ ({z, u} : Finset F).card + 1 at h₁
    omega
  have hP : Module.finrank ℝ P ≤ 3 :=
    (finrank_span_finset_le_card s).trans hcard
  have hdim := P.finrank_add_finrank_orthogonal
  have hPbot : Pᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨w, hw, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPbot
  let v := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)]
  have hvP : v ∈ Pᗮ := Pᗮ.smul_mem _ hw
  have hvinner {a : F} (ha : a ∈ s) : ⟪v, a⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span ha) hvP
  have hvy : ⟪v, y⟫_ℝ = 0 := hvinner (by simp [s])
  have hvz : ⟪v, z⟫_ℝ = 0 := hvinner (by simp [s])
  have hvu : ⟪v, u⟫_ℝ = 0 := hvinner (by simp [s])
  refine ⟨planarGenerator z v, planarGenerator_fixes _ _ _ hyz hvy,
    planarGenerator_skew _ _, planarGenerator_trace_normalization hz hv hvz, ?_⟩
  rw [perpComponent_planarGenerator hz hvz hvu, hv]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Reflection cancels the cross term between a constant and an odd linear increment. -/
theorem integral_affine_norm_sq (u : F) (L : E →L[ℝ] F) (r : ℝ) :
    (∫ x in closedBall (0 : E) r, ‖u + L x‖ ^ 2) =
      ‖u‖ ^ 2 * (volume (closedBall (0 : E) r)).toReal +
        ∫ x in closedBall (0 : E) r, ‖L x‖ ^ 2 := by
  let ball : Set E := closedBall 0 r
  let k (x : E) : ℝ := 2 * ⟪u, L x⟫_ℝ
  have hpres := (Measure.measurePreserving_neg (volume : Measure E)).setIntegral_preimage_emb
    (MeasurableEquiv.neg E).measurableEmbedding k ball
  have hpre : (fun x : E ↦ -x) ⁻¹' ball = ball := by
    ext x
    simp only [mem_preimage, ball, mem_closedBall, dist_zero_right, norm_neg]
  change (∫ x in (fun x : E ↦ -x) ⁻¹' ball, k (-x)) = ∫ x in ball, k x at hpres
  rw [hpre] at hpres
  have hneg : (fun x ↦ k (-x)) = fun x ↦ -k x := by
    funext x
    simp only [k, map_neg, inner_neg_right, mul_neg]
  simp only [hneg, integral_neg] at hpres
  have hk : (∫ x in ball, k x) = 0 := by linarith
  have hi : IntegrableOn k ball :=
    ((continuous_const : Continuous fun _ : E ↦ (2 : ℝ)).mul
      (continuous_const.inner L.continuous)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have h₁ : IntegrableOn (fun _ : E ↦ ‖u‖ ^ 2) ball :=
    integrableOn_const (isCompact_closedBall _ _).measure_ne_top
  have h₂ : IntegrableOn (fun x ↦ ‖L x‖ ^ 2) ball :=
    (L.continuous.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  calc
    _ = ∫ x in ball, ((fun _ : E ↦ ‖u‖ ^ 2) + k) x + ‖L x‖ ^ 2 := by
      simp only [norm_add_sq_real, Pi.add_apply, k, ball]
    _ = (∫ x in ball, ‖u‖ ^ 2 + k x) + ∫ x in ball, ‖L x‖ ^ 2 :=
      integral_add (h₁.add hi) h₂
    _ = _ := by
      rw [integral_add h₁ hi, hk, add_zero, setIntegral_const, smul_eq_mul, measureReal_def,
        mul_comm (volume ball).toReal]


/-- A ball away from the origin provides a quantitative lower bound for the linear term. -/
theorem integral_linear_norm_sq_lower [Nontrivial E] (L : E →L[ℝ] F)
    (hL : ‖L‖ ≤ 1) {v : E} (hv : ‖v‖ = 1) (hLv : ‖L v‖ = 1) {r : ℝ}
    (hr : 0 ≤ r) :
    (r ^ 2 / 4) * (volume (closedBall ((3 * r / 4) • v) (r / 4))).toReal ≤
      ∫ x in closedBall (0 : E) r, ‖L x‖ ^ 2 := by
  let z : E := (3 * r / 4) • v
  have hnr : 0 ≤ 3 * r / 4 := by positivity
  have hz : ‖z‖ = 3 * r / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnr, hv, mul_one]
  have hLz : ‖L z‖ = 3 * r / 4 := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnr, hLv, mul_one]
  have hsub : closedBall z (r / 4) ⊆ closedBall (0 : E) r := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_closedBall, dist_zero_right]
    have h := norm_add_le (x - z) z
    rw [sub_add_cancel, hz] at h
    linarith
  have hnorm : ∀ x ∈ closedBall z (r / 4), r / 2 ≤ ‖L x‖ := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    have h : ‖L (x - z)‖ ≤ r / 4 :=
      (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans hx)
    have h' := norm_sub_le (L x) (L (x - z))
    rw [map_sub, sub_sub_cancel, hLz] at h'
    rw [map_sub] at h
    linarith
  calc
    _ = ∫ _ in closedBall z (r / 4), r ^ 2 / 4 := by
      simp only [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm, z]
    _ ≤ ∫ x in closedBall z (r / 4), ‖L x‖ ^ 2 := by
      refine setIntegral_mono_on (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
        ((L.continuous.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
        measurableSet_closedBall ?_
      intro x hx
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ r / 2) (hnorm x hx) 2
      nlinarith
    _ ≤ ∫ x in closedBall (0 : E) r, ‖L x‖ ^ 2 :=
      setIntegral_mono_set
        ((L.continuous.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall hsub)

/-- The Euclidean volume fraction of the ball of one-quarter the radius. -/
theorem quarter_closedBall_volume [Nontrivial E] (z : E) {r : ℝ} (hr : 0 ≤ r) :
    (volume (closedBall z (r / 4))).toReal =
      (1 / 4 : ℝ) ^ Module.finrank ℝ E * (volume (closedBall (0 : E) r)).toReal := by
  simp only [InnerProductSpace.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (div_nonneg hr (by norm_num : (0 : ℝ) ≤ 4)), ENNReal.toReal_ofReal hr]
  rw [show r / 4 = (1 / 4 : ℝ) * r by ring, mul_pow, mul_assoc]

/-- On the symmetric inner ball, the loss from a quadratic Taylor remainder is of fourth order. -/
theorem integral_quadratic_remainder_lower [Nontrivial E]
    (u : F) (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) {v : E}
    (hv : ‖v‖ = 1) (hLv : ‖L v‖ = 1) {r M : ℝ}
    (hr : 0 ≤ r)
    (hsmall : M ^ 2 * r ^ 2 ≤ (1 / 4 : ℝ) ^ Module.finrank ℝ E / 16)
    {R : E → F} (hR : ContinuousOn R (closedBall 0 r))
    (hRem : ∀ x ∈ closedBall (0 : E) r, ‖R x‖ ≤ M * r ^ 2) :
    (‖u‖ ^ 2 / 2 + (1 / 4 : ℝ) ^ Module.finrank ℝ E * r ^ 2 / 16) *
        (volume (closedBall (0 : E) r)).toReal ≤
      ∫ x in closedBall (0 : E) r, ‖u + L x + R x‖ ^ 2 := by
  let B : Set E := closedBall 0 r
  let V := (volume B).toReal
  let δ : ℝ := (1 / 4 : ℝ) ^ Module.finrank ℝ E
  let C := M ^ 2 * r ^ 4
  let aff (x : E) : ℝ := ‖u + L x‖ ^ 2
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hlin := integral_linear_norm_sq_lower L hL hv hLv hr
  rw [quarter_closedBall_volume _ hr] at hlin
  have hAff : ‖u‖ ^ 2 * V + (r ^ 2 / 4) * (δ * V) ≤ ∫ x in B, aff x := by
    change _ ≤ ∫ x in closedBall (0 : E) r, ‖u + L x‖ ^ 2
    rw [integral_affine_norm_sq]
    exact add_le_add (le_refl _) hlin
  have hC : C ≤ δ * r ^ 2 / 16 := by
    have h := mul_le_mul_of_nonneg_right hsmall (sq_nonneg r)
    change M ^ 2 * r ^ 2 * r ^ 2 ≤ δ / 16 * r ^ 2 at h
    unfold C
    linarith only [h, show M ^ 2 * r ^ 4 = M ^ 2 * r ^ 2 * r ^ 2 by ring,
      show δ * r ^ 2 / 16 = δ / 16 * r ^ 2 by ring]
  have affInt : IntegrableOn aff B :=
    ((continuous_const.add L.continuous).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have constInt : IntegrableOn (fun _ : E ↦ C) B :=
    integrableOn_const (isCompact_closedBall _ _).measure_ne_top
  have mainInt : IntegrableOn (fun x ↦ ‖u + L x + R x‖ ^ 2) B :=
    (((continuous_const.add L.continuous).continuousOn.add hR).norm.pow 2).integrableOn_compact
      (isCompact_closedBall _ _)
  have hcompare : (∫ x in B, (1 / 2 : ℝ) * aff x - C) ≤
      ∫ x in B, ‖u + L x + R x‖ ^ 2 := by
    refine setIntegral_mono_on ((affInt.const_mul _).sub constInt) mainInt
      measurableSet_closedBall ?_
    intro x hx
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hRem x hx) 2
    have hind : ‖u + L x‖ ≤ ‖u + L x + R x‖ + ‖R x‖ := by
      simpa only [add_sub_cancel_right, norm_neg, sub_eq_add_neg, add_neg_cancel_right]
        using norm_add_le (u + L x + R x) (-R x)
    have hnorm := pow_le_pow_left₀ (norm_nonneg _) hind 2
    dsimp only [aff, C]
    nlinarith [sq_nonneg (‖u + L x + R x‖ - ‖R x‖)]
  rw [integral_sub (affInt.const_mul _) constInt, integral_const_mul, setIntegral_const,
    smul_eq_mul] at hcompare
  have hcalc : (‖u‖ ^ 2 / 2 + δ * r ^ 2 / 16) * V ≤
      (1 / 2 : ℝ) * (∫ x in B, aff x) - V * C := by
    nlinarith only [hAff, mul_le_mul_of_nonneg_left hC hV]
  exact hcalc.trans hcompare


/-- Weighted angular average on a stabilizer section with a controlled Taylor remainder.

The inner and outer coordinate radii are `r` and `κ * r`. The scalar density
lies between `a` and `b` throughout the section. Here `u` is the perpendicular
component at the center, `L` is the projected linear variation, and `R`
is the Taylor remainder. -/
theorem angular_average_on_local_fiber [Nontrivial E]
    (u : F) (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) {v : E}
    (hv : ‖v‖ = 1) (hLv : ‖L v‖ = 1) {r κ M a b : ℝ}
    (hr : 0 < r) (hκ : 1 ≤ κ) (hM : 0 ≤ M) (ha : 0 < a)
    (hsmall : M ^ 2 * r ^ 2 ≤ (1 / 4 : ℝ) ^ Module.finrank ℝ E / 16)
    (hlarge : M * (κ * r) ≤ 1)
    {s : Set E} (hs : MeasurableSet s)
    (hinner : closedBall (0 : E) r ⊆ s) (houter : s ⊆ closedBall (0 : E) (κ * r))
    {R : E → F} (hR : ContinuousOn R (closedBall 0 r))
    (hRem : ∀ x ∈ s, ‖R x‖ ≤ M * ‖x‖ ^ 2)
    {ρ : E → ℝ} (hρ : IntegrableOn ρ s)
    (hweight : IntegrableOn (fun x ↦ ρ x * ‖u + L x + R x‖ ^ 2) s)
    (hrho_bounds : ∀ x ∈ s, a ≤ ρ x ∧ ρ x ≤ b) :
    let W := ∫ x in s, ρ x
    let avg := (∫ x in s, ρ x * ‖u + L x + R x‖ ^ 2) / W
    (a / (b * κ ^ Module.finrank ℝ E)) *
        (‖u‖ ^ 2 / 2 + (1 / 4 : ℝ) ^ Module.finrank ℝ E * r ^ 2 / 16) ≤ avg ∧
      avg ≤ 2 * ‖u‖ ^ 2 + 8 * (κ * r) ^ 2 := by
  dsimp only
  let B := closedBall (0 : E) r
  let V := (volume B).toReal
  let k := κ ^ Module.finrank ℝ E
  let A := ‖u‖ ^ 2 / 2 + (1 / 4 : ℝ) ^ Module.finrank ℝ E * r ^ 2 / 16
  let W := ∫ x in s, ρ x
  let N := ∫ x in s, ρ x * ‖u + L x + R x‖ ^ 2
  have hV : 0 < V := ENNReal.toReal_pos
    (measure_closedBall_pos volume (0 : E) hr).ne' (isCompact_closedBall _ _).measure_ne_top
  have hκ₀ : 0 < κ := zero_lt_one.trans_le hκ
  have hk : 0 < k := pow_pos hκ₀ _
  have hb : 0 < b := ha.trans_le ((hrho_bounds 0 (hinner (mem_closedBall_self hr.le))).1.trans
    (hrho_bounds 0 (hinner (mem_closedBall_self hr.le))).2)
  have hρ_nonneg : ∀ x ∈ s, 0 ≤ ρ x := fun x hx ↦ ha.le.trans (hrho_bounds x hx).1
  have hVout : (volume (closedBall (0 : E) (κ * r))).toReal = k * V := by
    dsimp only [k, V, B]
    simp only [InnerProductSpace.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (mul_nonneg hκ₀.le hr.le), ENNReal.toReal_ofReal hr.le]
    rw [mul_pow, mul_assoc]
  have hW₁ : a * V ≤ W := by
    calc
      _ = ∫ _ in B, a := by rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
      _ ≤ ∫ x in B, ρ x := setIntegral_mono_on
        (integrableOn_const (isCompact_closedBall _ _).measure_ne_top) (hρ.mono_set hinner)
        measurableSet_closedBall (fun x hx ↦ (hrho_bounds x (hinner hx)).1)
      _ ≤ W := setIntegral_mono_set hρ (ae_restrict_of_forall_mem hs hρ_nonneg)
        (Filter.Eventually.of_forall hinner)
  have hW : 0 < W := (mul_pos ha hV).trans_le hW₁
  have hW₂ : W ≤ b * k * V := by
    have hfinite := ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_ne_top
      (measure_mono houter : volume s ≤ _)
    calc
      W ≤ ∫ _ in s, b := setIntegral_mono_on hρ (integrableOn_const hfinite) hs
        (fun x hx ↦ (hrho_bounds x hx).2)
      _ ≤ ∫ _ in closedBall (0 : E) (κ * r), b :=
        setIntegral_mono_set (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
          (Filter.Eventually.of_forall fun _ ↦ hb.le) (Filter.Eventually.of_forall houter)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, measureReal_def, hVout]; ring
  have hInnerRem : ∀ x ∈ B, ‖R x‖ ≤ M * r ^ 2 := by
    intro x hx
    have hx' : ‖x‖ ≤ r := by simpa [B, mem_closedBall, dist_zero_right] using hx
    exact (hRem x (hinner hx)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx' _) hM)
  have hInner := integral_quadratic_remainder_lower u L hL hv hLv hr.le hsmall hR hInnerRem
  have hN : a * (A * V) ≤ N := by
    have hintegrable : IntegrableOn (fun x ↦ ‖u + L x + R x‖ ^ 2) B :=
      (((continuous_const.add L.continuous).continuousOn.add hR).norm.pow 2).integrableOn_compact
        (isCompact_closedBall _ _)
    calc
      _ ≤ a * (∫ x in B, ‖u + L x + R x‖ ^ 2) := mul_le_mul_of_nonneg_left hInner ha.le
      _ = ∫ x in B, a * ‖u + L x + R x‖ ^ 2 := (integral_const_mul _ _).symm
      _ ≤ ∫ x in B, ρ x * ‖u + L x + R x‖ ^ 2 := setIntegral_mono_on
        (hintegrable.const_mul a) (hweight.mono_set hinner) measurableSet_closedBall
        (fun x hx ↦ mul_le_mul_of_nonneg_right (hrho_bounds x (hinner hx)).1 (sq_nonneg _))
      _ ≤ N := setIntegral_mono_set hweight (ae_restrict_of_forall_mem hs
          fun x hx ↦ mul_nonneg (hρ_nonneg x hx) (sq_nonneg _))
        (Filter.Eventually.of_forall hinner)
  change (a / (b * k)) * A ≤ N / W ∧ N / W ≤ _
  constructor
  · apply (le_div_iff₀ hW).2
    calc
      _ ≤ ((a / (b * k)) * A) * (b * k * V) :=
        mul_le_mul_of_nonneg_left hW₂ (by dsimp [A]; positivity)
      _ = a * (A * V) := by field_simp
      _ ≤ N := hN
  · apply (div_le_iff₀ hW).2
    rw [← integral_const_mul]
    refine setIntegral_mono_on hweight (hρ.const_mul _) hs ?_
    intro x hx
    rw [mul_comm _ (ρ x)]
    apply mul_le_mul_of_nonneg_left _ (hρ_nonneg x hx)
    have hx' : ‖x‖ ≤ κ * r := by simpa [dist_zero_right] using houter hx
    have hLx : ‖L x‖ ≤ ‖x‖ :=
      (L.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
    have hRx : ‖R x‖ ≤ ‖x‖ := by
      calc
        _ ≤ M * ‖x‖ ^ 2 := hRem x hx
        _ = (M * ‖x‖) * ‖x‖ := by ring
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hx' hM).trans hlarge) (norm_nonneg _)
        _ = _ := one_mul _
    have hnorm : ‖u + L x + R x‖ ≤ ‖u‖ + 2 * (κ * r) := by
      linarith [norm_add_le (u + L x) (R x), norm_add_le u (L x)]
    have hsquare := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [sq_nonneg (‖u‖ - 2 * (κ * r))]

/-- Squared fiber radius has the same boundary order as the angular variance term. -/
theorem fiber_radius_sq_bounds {l t : ℝ} (hl : 0 ≤ l) (hlt : l < t) :
    t ^ 2 * (1 - l / t) ≤ t ^ 2 - l ^ 2 ∧
      t ^ 2 - l ^ 2 ≤ 2 * (t ^ 2 * (1 - l / t)) := by
  have ht : 0 < t := hl.trans_lt hlt
  have h : t ^ 2 * (1 - l / t) = t * (t - l) := by field_simp
  rw [h]
  constructor <;> nlinarith [mul_nonneg hl (sub_nonneg.mpr hlt.le), sq_nonneg (t - l)]

end

end YauGap.Rotation
