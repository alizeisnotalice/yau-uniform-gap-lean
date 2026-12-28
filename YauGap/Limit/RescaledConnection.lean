module

public import YauGap.Limit.RescaledMetric
public import YauGap.Geometry.ReillyChartDivergence

/-! # Coordinate Christoffel contractions in the rescaled chart -/

@[expose] public noncomputable section

namespace YauGap.Limit

open Filter Set
open YauGap.Geometry
open scoped BigOperators ContDiff InnerProductSpace Topology Matrix

variable {n m : ℕ}

/-- The (j)-th coordinate of the tangential part of (D²X[v,v]),
recovered from its scalar products with the chart frame. -/
def chartConnectionCoord (X : LocalModel n → LocalModel m) (x v : LocalModel n)
    (j : Fin n) : ℝ :=
  ∑ k, (Area.chartGram X x)⁻¹ j k *
    ⟪localSecond X x v v, fderiv ℝ X x (coordinateVector k)⟫_ℝ

private theorem continuousAt_chartGram {X : LocalModel n → LocalModel m} {x : LocalModel n}
    (hX : ContDiffAt ℝ 1 X x) : ContinuousAt (Area.chartGram X) x := by
  have hD : ContinuousAt (fderiv ℝ X) x := hX.continuousAt_fderiv (by norm_num)
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  exact (hD.clm_apply (continuousAt_const (y := EuclideanSpace.basisFun (Fin n) ℝ i))).inner
    (hD.clm_apply (continuousAt_const (y := EuclideanSpace.basisFun (Fin n) ℝ j)))

theorem continuousAt_chartConnectionCoord {X : LocalModel n → LocalModel m} {x : LocalModel n}
    (hX : ContDiffAt ℝ 2 X x) (hdet : (Area.chartGram X x).det ≠ 0)
    (v : LocalModel n) (j : Fin n) : ContinuousAt (fun z => chartConnectionCoord X z v j) x := by
  have hG := continuousAt_chartGram (hX.of_le (by norm_num))
  have hGinv : ContinuousAt (fun z => (Area.chartGram X z)⁻¹) x :=
    (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)).comp hG
  have hD := hX.continuousAt_fderiv (by norm_num)
  have hD₂ : ContinuousAt (fderiv ℝ (fderiv ℝ X)) x :=
    (hX.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv (by norm_num)
  unfold chartConnectionCoord
  apply tendsto_finsetSum
  intro k _
  have hi : ContinuousAt (fun z => (Area.chartGram X z)⁻¹ j k) x :=
    (continuousAt_pi.mp (continuousAt_pi.mp hGinv j) k)
  have hd₂ : ContinuousAt (fun z => localSecond X z v v) x :=
    (hD₂.clm_apply continuousAt_const).clm_apply continuousAt_const
  exact hi.mul (hd₂.inner (hD.clm_apply continuousAt_const))

/-- The connection after dilation acquires exactly one factor of the
dilating radius. The inverse metric cancels two of the three factors in
the numerator. -/
theorem chartConnectionCoord_dilate {X : LocalModel n → LocalModel m}
    (hX : ContDiff ℝ 2 X) {r : ℝ} (hr : r ≠ 0) {x : LocalModel n}
    (hdet : (Area.chartGram X (r • x)).det ≠ 0) (v : LocalModel n) (j : Fin n) :
    chartConnectionCoord (fun z => X (r • z)) x v j =
      r * chartConnectionCoord X (r • x) v j := by
  let r₂ : ℝˣ := Units.mk0 (r ^ 2) (pow_ne_zero 2 hr)
  have hG : (Area.chartGram (fun z => X (r • z)) x)⁻¹ =
      (r ^ 2)⁻¹ • (Area.chartGram X (r • x))⁻¹ := by
    rw [chartGram_dilate]
    exact Matrix.inv_smul' (Area.chartGram X (r • x)) r₂ (isUnit_iff_ne_zero.mpr hdet)
  have hD : fderiv ℝ (fun z => X (r • z)) x = r • fderiv ℝ X (r • x) :=
    fderiv_comp_smul r
  have hD₂ : localSecond (fun z => X (r • z)) x v v = r ^ 2 • localSecond X (r • x) v v := by
    have h := congrArg (fun f : LocalModel n → (LocalModel n [×2]→L[ℝ] LocalModel m) =>
      f x ![v, v]) (iteratedFDeriv_comp_const_smul r hX)
    simpa [localSecond, iteratedFDeriv_two_apply] using h
  unfold chartConnectionCoord
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [hG, hD, hD₂]
  simp only [Matrix.smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  field_simp

/-- On bounded rescaled coordinate regions the Christoffel coefficients
therefore tend uniformly to zero. -/
theorem rescaled_chartConnectionCoord_tendsto {X : LocalModel n → LocalModel m}
    (hX : ContDiff ℝ 2 X) (h0 : Area.chartGram X 0 = 1)
    {K : Set (LocalModel n)} (hK : Bornology.IsBounded K) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hr₀ : ∀ᶠ i in atTop, r i ≠ 0)
    (v : LocalModel n) (j : Fin n) :
    TendstoUniformlyOn (fun i x => chartConnectionCoord (fun z => X (r i • z)) x v j)
      (fun _ => 0) atTop K := by
  have hdet₀ : (Area.chartGram X 0).det = 1 := by simp [h0]
  have hd : ContinuousAt (fun x => (Area.chartGram X x).det) 0 :=
    continuous_id.matrix_det.continuousAt.comp (continuousAt_chartGram (hX.of_le (by simp)).contDiffAt)
  have hdu := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_dilate_of_continuousAt hK hd hr) 1 zero_lt_one
  have hconn := continuousAt_chartConnectionCoord hX.contDiffAt
    (show (Area.chartGram X 0).det ≠ 0 by rw [hdet₀]; exact one_ne_zero) v j
  have hsmall := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_scaled_dilate_of_continuousAt hK hconn hr)
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [hr₀, hdu, hsmall ε hε] with i hi hiD hiΓ x hx
  have hdet : (Area.chartGram X (r i • x)).det ≠ 0 := by
    intro h
    simpa [hdet₀, h] using hiD x hx
  rw [chartConnectionCoord_dilate hX hi hdet]
  exact hiΓ x hx

end YauGap.Limit
