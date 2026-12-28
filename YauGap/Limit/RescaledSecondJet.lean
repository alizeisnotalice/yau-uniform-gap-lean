module

public import YauGap.Limit.RescaledConnection
public import YauGap.Geometry.ReillySphereField
public import YauGap.Geometry.ReillyNormal

/-! # Identifying regular Hessian directions under the spherical chart -/

@[expose] public noncomputable section

namespace YauGap.Limit

open Filter Function
open YauGap.Geometry
open scoped Topology InnerProductSpace ContDiff

variable {n m : ℕ}

/-- The regular chart density is smooth, as needed when dividing a
compactly supported test by that density. -/
theorem contDiffAt_inducedVolumeDensity {X : LocalModel n → LocalModel m} {x : LocalModel n}
    (hX : ContDiffAt ℝ ∞ X x) (himm : Injective (fderiv ℝ X x)) :
    ContDiffAt ℝ ∞ (Area.jacobian X) x := by
  have hD (i : Fin n) :
      ContDiffAt ℝ ∞ (fun y => fderiv ℝ X y (coordinateVector i)) x :=
    (hX.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hG (i j : Fin n) : ContDiffAt ℝ ∞ (fun y => Area.chartGram X y i j) x :=
    (hD i).inner ℝ (hD j)
  exact (contDiffAt_det_of_entries hG).sqrt (chartGram_posDef himm).det_pos.ne'

private theorem localSecond_comp_smooth {X : LocalModel n → LocalModel m} {f : LocalModel m → ℝ}
    {x u v : LocalModel n} (hX : ContDiffAt ℝ 2 X x) (hf : ContDiffAt ℝ 2 f (X x)) :
    localSecond (f ∘ X) x u v =
      fderiv ℝ (fderiv ℝ f) (X x) (fderiv ℝ X x u) (fderiv ℝ X x v) +
        fderiv ℝ f (X x) (localSecond X x u v) := by
  have hXd := hX.differentiableAt (by norm_num)
  have hXX := (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hff := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have heq :
      fderiv ℝ (f ∘ X) =ᶠ[𝓝 x] fun y => (fderiv ℝ f (X y)).comp (fderiv ℝ X y) := by
    have hnear := hXd.continuousAt.tendsto.eventually (hf.eventually (by decide))
    filter_upwards [hX.eventually (by decide), hnear] with y hy hfy
    exact fderiv_comp y (hfy.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  have hchain := (hff.hasFDerivAt.comp x hXd.hasFDerivAt).clm_comp hXX.hasFDerivAt
  have hid := congrArg (fun L : LocalModel n →L[ℝ] LocalModel n →L[ℝ] ℝ => L u v)
    ((heq.fderiv_eq (𝕜 := ℝ)).trans hchain.fderiv)
  change localSecond (f ∘ X) x u v =
    fderiv ℝ f (X x) (localSecond X x u v) +
      fderiv ℝ (fderiv ℝ f) (X x) (fderiv ℝ X x u) (fderiv ℝ X x v) at hid
  simpa only [add_comm] using hid

private theorem inner_chart_position_second_eq_neg {X : LocalModel n → LocalModel m}
    {x u v : LocalModel n} (hX : ContDiffAt ℝ 2 X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1) :
    ⟪X x, localSecond X x u v⟫_ℝ = -⟪fderiv ℝ X x u, fderiv ℝ X x v⟫_ℝ := by
  have hd := hX.differentiableAt (by norm_num)
  have hdd := (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hderiv := hdd.hasFDerivAt.clm_apply (hasFDerivAt_const (c := v) (x := x))
  have hinner := hd.hasFDerivAt.inner ℝ hderiv
  have hz : (fun y => ⟪X y, fderiv ℝ X y v⟫_ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hX.eventually (by decide), hs.eventually_nhds] with y hy hsy
    exact inner_chart_position_derivative_eq_zero (hy.differentiableAt (by norm_num)) hsy
  have hzero := ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hz).fderiv
  have happ := congrArg (fun L : LocalModel n →L[ℝ] ℝ => L u) (hinner.fderiv.symm.trans hzero)
  change ⟪X x, (fderiv ℝ X x) 0 + localSecond X x u v⟫_ℝ +
    ⟪fderiv ℝ X x u, fderiv ℝ X x v⟫_ℝ = 0 at happ
  simp only [map_zero, zero_add] at happ
  exact eq_neg_of_add_eq_zero_left happ

/-- The reconstructed Christoffel vector is the tangent component of
the coordinate acceleration. -/
theorem fderiv_chartConnectionCoord_eq_roundProjection
    {X : LocalModel (n + 1) → LocalAmbient n} {x v : LocalModel (n + 1)}
    (hX : ContDiffAt ℝ 2 X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : Injective (fderiv ℝ X x)) :
    fderiv ℝ X x (WithLp.toLp 2 (chartConnectionCoord X x v)) =
      roundProjection (X x) (localSecond X x v v) := by
  let D := fderiv ℝ X x
  let s := localSecond X x v v
  let P := roundProjection (X x) s
  have hd := hX.differentiableAt (by norm_num)
  have hP : P ∈ LinearMap.range D.toLinearMap := by
    change P ∈ LinearMap.range (fderiv ℝ X x).toLinearMap
    rw [range_fderiv_eq_sphereTangentPlane hd hs himm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (inner_roundProjection_eq_zero hs.self_of_nhds _)
  obtain ⟨u, hu⟩ := hP
  have hu' : D u = P := hu
  change D (WithLp.toLp 2 (chartConnectionCoord X x v)) = P
  rw [← hu']
  apply congrArg D
  ext j
  change chartConnectionCoord X x v j = u j
  have hGrad := inverseGram_inner_tangent_coordinate himm u j
  change (∑ k, (Area.chartGram X x)⁻¹ j k * ⟪D u, D (coordinateVector k)⟫_ℝ) = u j at hGrad
  rw [hu'] at hGrad
  unfold chartConnectionCoord
  change (∑ k, (Area.chartGram X x)⁻¹ j k * ⟪s, D (coordinateVector k)⟫_ℝ) = u j
  rw [← hGrad]
  apply Finset.sum_congr rfl
  intro k _
  have horth : ⟪X x, D (coordinateVector k)⟫_ℝ = 0 :=
    inner_chart_position_derivative_eq_zero hd hs
  simp only [P, roundProjection, inner_sub_left, real_inner_smul_left, horth, mul_zero, sub_zero]

/-- Evaluating the covariant Hessian in spherical coordinates subtracts
precisely the Christoffel correction from the ordinary coordinate
second derivative. -/
theorem localSecond_comp_sub_chartConnection_eq_roundHessian
    {X : LocalModel (n + 1) → LocalAmbient n} {f : LocalAmbient n → ℝ}
    {x v : LocalModel (n + 1)}
    (hX : ContDiffAt ℝ 2 X x) (hf : ContDiffAt ℝ 2 f (X x))
    (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1) (himm : Injective (fderiv ℝ X x)) :
    localSecond (f ∘ X) x v v -
      fderiv ℝ (f ∘ X) x (WithLp.toLp 2 (chartConnectionCoord X x v)) =
        roundHessian f (X x) (fderiv ℝ X x v) (fderiv ℝ X x v) := by
  rw [localSecond_comp_smooth hX hf, fderiv_comp x (hf.differentiableAt (by norm_num))
    (hX.differentiableAt (by norm_num)), ContinuousLinearMap.comp_apply,
    fderiv_chartConnectionCoord_eq_roundProjection hX hs himm]
  unfold roundProjection roundHessian
  rw [map_sub, map_smul, smul_eq_mul,
    real_inner_comm (X x) (localSecond X x v v), inner_chart_position_second_eq_neg hX hs]
  ring

end YauGap.Limit
