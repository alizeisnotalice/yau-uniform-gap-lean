module

public import YauGap.Hodge.RadialField

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace
open Filter Function
open YauGap.Geometry

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

/-- The ambient trace as a continuous linear functional on Euclidean endomorphisms. -/
def traceCLM (n : ℕ) : (LocalAmbient n →L[ℝ] LocalAmbient n) →L[ℝ] ℝ :=
  ∑ i : Fin (n + 2), (innerSL ℝ (coordinateVector i)).comp
    (ContinuousLinearMap.apply ℝ (LocalAmbient n) (coordinateVector i))

theorem traceCLM_apply (T : LocalAmbient n →L[ℝ] LocalAmbient n) :
    traceCLM n T = LinearMap.trace ℝ (LocalAmbient n) T.toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin (n + 2)) ℝ)]
  simp [traceCLM, coordinateVector]

/-- Ordinary ambient divergence of an ambient vector field. -/
def ambientDivergence (V : LocalAmbient n → LocalAmbient n) (q : LocalAmbient n) : ℝ :=
  traceCLM n (fderiv ℝ V q)

theorem sphereDivergence_eq_ambient_sub {V : LocalAmbient n → LocalAmbient n}
    (q : LocalAmbient n) :
    sphereDivergence V q = ambientDivergence V q - ⟪fderiv ℝ V q q, q⟫_ℝ := by
  rw [sphereDivergence, ambientDivergence, traceCLM_apply]

theorem contDiffAt_ambientDivergence {V : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} {k : ℕ∞ω} (hV : ContDiffAt ℝ (k + 1) V q) :
    ContDiffAt ℝ k (ambientDivergence V) q :=
  (traceCLM n).contDiff.contDiffAt.comp q (hV.fderiv_right le_rfl)

theorem fderiv_ambientDivergence {V : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hV : ContDiffAt ℝ 2 V q) (w : LocalAmbient n) :
    fderiv ℝ (ambientDivergence V) q w = traceCLM n (fderiv ℝ (fderiv ℝ V) q w) := by
  have hD := (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have h := ((traceCLM n).hasFDerivAt.comp q hD).fderiv
  exact DFunLike.congr_fun h w

/-- The usual product rule has no boundary or tangency assumptions in ambient space. -/
theorem ambientDivergence_smul {V : LocalAmbient n → LocalAmbient n}
    {g : LocalAmbient n → ℝ} {q : LocalAmbient n}
    (hV : DifferentiableAt ℝ V q) (hg : DifferentiableAt ℝ g q) :
    ambientDivergence (fun y => g y • V y) q =
      g q * ambientDivergence V q + fderiv ℝ g q (V q) := by
  have h := (hg.hasFDerivAt.smul hV.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => g y • V y) q = _ at h
  rw [ambientDivergence, h]
  change traceCLM n (g q • fderiv ℝ V q + (fderiv ℝ g q).smulRight (V q)) =
    g q * traceCLM n (fderiv ℝ V q) + fderiv ℝ g q (V q)
  rw [map_add, map_smul, smul_eq_mul, traceCLM_apply (ContinuousLinearMap.smulRight _ _)]
  exact congrArg (_ + ·) (LinearMap.trace_smulRight _ _)

/-- The divergence of the convective derivative separates into the trace of the
squared first derivative and the directional derivative of the divergence. -/
theorem ambientDivergence_convective {V : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hV : ContDiffAt ℝ 2 V q) :
    ambientDivergence (fun y => fderiv ℝ V y (V y)) q =
      traceCLM n ((fderiv ℝ V q).comp (fderiv ℝ V q)) +
        fderiv ℝ (ambientDivergence V) q (V q) := by
  have hD := (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have h := (hD.clm_apply (hV.differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => fderiv ℝ V y (V y)) q = _ at h
  rw [ambientDivergence, h, map_add, fderiv_ambientDivergence hV]
  congr 1
  apply congrArg (traceCLM n)
  apply ContinuousLinearMap.ext
  intro w
  exact hV.isSymmSndFDerivAt (by simp) w (V q)

theorem sphereDivergence_sub {V W : LocalAmbient n → LocalAmbient n} {q : LocalAmbient n}
    (hV : DifferentiableAt ℝ V q) (hW : DifferentiableAt ℝ W q) :
    sphereDivergence (fun y => V y - W y) q = sphereDivergence V q - sphereDivergence W q := by
  have h := (hV.hasFDerivAt.sub hW.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => V y - W y) q = _ at h
  rw [sphereDivergence, h]
  change LinearMap.trace ℝ (LocalAmbient n) ((fderiv ℝ V q).toLinearMap -
    (fderiv ℝ W q).toLinearMap) - ⟪fderiv ℝ V q q - fderiv ℝ W q q, q⟫_ℝ = _
  simp only [sphereDivergence, map_sub, inner_sub_left]
  ring

/-- On the unit sphere, the tangential divergence of a radial field with scalar
coefficient is the coefficient times the sphere dimension. -/
theorem sphereDivergence_radial {g : LocalAmbient n → ℝ} {q : LocalAmbient n}
    (hg : DifferentiableAt ℝ g q) (hq : ‖q‖ = 1) :
    sphereDivergence (fun y => g y • y) q = (n + 1 : ℕ) * g q := by
  have h := (hg.hasFDerivAt.smul (hasFDerivAt_id q)).fderiv
  change fderiv ℝ (fun y => g y • y) q = _ at h
  rw [sphereDivergence, h]
  change LinearMap.trace ℝ (LocalAmbient n)
    (g q • LinearMap.id + (fderiv ℝ g q).toLinearMap.smulRight q) -
      ⟪g q • q + fderiv ℝ g q q • q, q⟫_ℝ = _
  simp only [map_add, LinearMap.map_smul, smul_eq_mul, LinearMap.trace_id,
    finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hq, one_pow, mul_one]
  ring

end

end YauGap.Hodge
