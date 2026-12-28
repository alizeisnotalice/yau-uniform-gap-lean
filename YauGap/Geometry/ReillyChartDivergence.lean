module

public import YauGap.Area.Linearization
public import YauGap.Geometry.LocalImmersion
public import YauGap.Geometry.ReillyJacobi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix
open Function

namespace YauGap.Geometry

noncomputable section

variable {n m : ℕ}

theorem chartGram_posDef {X : LocalModel n → LocalModel m} {x : LocalModel n}
    (himm : Injective (fderiv ℝ X x)) : (Area.chartGram X x).PosDef :=
  Matrix.posDef_gram_of_linearIndependent
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.map'
      (fderiv ℝ X x).toLinearMap (LinearMap.ker_eq_bot.mpr himm))

theorem fderiv_chartGram_apply {X : LocalModel n → LocalModel m} {x : LocalModel n}
    (hX : ContDiffAt ℝ 2 X x) (u : LocalModel n) (i j : Fin n) :
    fderiv ℝ (fun y => Area.chartGram X y i j) x u =
      ⟪fderiv ℝ X x (coordinateVector i), localSecond X x u (coordinateVector j)⟫_ℝ +
        ⟪localSecond X x u (coordinateVector i), fderiv ℝ X x (coordinateVector j)⟫_ℝ := by
  have hXX := (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hi := hXX.hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (coordinateVector i) x)
  have hj := hXX.hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (coordinateVector j) x)
  have h := congrArg (fun L : LocalModel n →L[ℝ] ℝ => L u) (hi.inner ℝ hj).fderiv
  change _ =
      ⟪fderiv ℝ X x (coordinateVector i),
        fderiv ℝ X x 0 + localSecond X x u (coordinateVector j)⟫_ℝ +
      ⟪fderiv ℝ X x 0 + localSecond X x u (coordinateVector i),
        fderiv ℝ X x (coordinateVector j)⟫_ℝ at h
  change fderiv ℝ (fun y => ⟪fderiv ℝ X y (coordinateVector i),
    fderiv ℝ X y (coordinateVector j)⟫_ℝ) x u = _
  simpa only [map_zero, zero_add] using h

theorem chartGram_inv_entry_comm (X : LocalModel n → LocalModel m) (x : LocalModel n)
    (i j : Fin n) : (Area.chartGram X x)⁻¹ i j = (Area.chartGram X x)⁻¹ j i := by
  have hHerm : (Area.chartGram X x).IsHermitian := Matrix.isHermitian_gram ℝ _
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A j i) hHerm.inv.eq
  simpa [Matrix.conjTranspose_apply] using h

/-- A row of the inverse induced metric recovers the corresponding coordinate of a
vector of the parameter space from its tangent inner products. -/
theorem inverseGram_inner_tangent_coordinate
    {X : LocalModel n → LocalModel m} {x : LocalModel n}
    (himm : Injective (fderiv ℝ X x)) (w : LocalModel n) (i : Fin n) :
    (∑ j, (Area.chartGram X x)⁻¹ i j *
      ⟪fderiv ℝ X x w, fderiv ℝ X x (coordinateVector j)⟫_ℝ) = w i := by
  let DX := fderiv ℝ X x
  let g := Area.chartGram X x
  let b (j : Fin n) := ⟪DX w, DX (coordinateVector j)⟫_ℝ
  let c (j : Fin n) := w j
  have hsum : ∑ k, c k • DX (coordinateVector k) = DX w := by
    have h := congrArg DX ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w)
    simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr, c] using h
  have hvec : g *ᵥ c = b := by
    funext j
    rw [Matrix.mulVec, dotProduct]
    calc
      (∑ k, g j k * c k) = ∑ k, c k * ⟪DX (coordinateVector k), DX (coordinateVector j)⟫_ℝ := by
        apply Finset.sum_congr rfl
        intro k _
        change ⟪DX (coordinateVector j), DX (coordinateVector k)⟫_ℝ * c k = _
        rw [real_inner_comm, mul_comm]
      _ = b j := by
        change _ = ⟪DX w, DX (coordinateVector j)⟫_ℝ
        rw [← hsum, sum_inner]
        simp only [real_inner_smul_left]
  have hinv : g⁻¹ *ᵥ b = c := by
    rw [← hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (chartGram_posDef himm).det_pos.ne'), Matrix.one_mulVec]
  exact congrFun hinv i

/-- The coordinate metric contraction of the derivative of a vector field along an
immersion. When the field is tangent, this is its intrinsic divergence. -/
def chartDivergence (X V : LocalModel n → LocalModel m) (x : LocalModel n) : ℝ :=
  metricTrace (Area.chartGram X x) (fun i j =>
    ⟪fderiv ℝ V x (coordinateVector i), fderiv ℝ X x (coordinateVector j)⟫_ℝ)

/-- In parameter coordinates the divergence of a pushforward field splits into the
coordinate divergence and the term from differentiating the chart frame. -/
theorem chartDivergence_pushforward_eq
    {X : LocalModel n → LocalModel m} {U : LocalModel n → LocalModel n} {x : LocalModel n}
    (hX : ContDiffAt ℝ 2 X x) (hU : DifferentiableAt ℝ U x)
    (himm : Injective (fderiv ℝ X x)) :
    chartDivergence X (fun y => fderiv ℝ X y (U y)) x =
      (∑ i, fderiv ℝ U x (coordinateVector i) i) +
        metricTrace (Area.chartGram X x) (fun i j =>
          ⟪localSecond X x (U x) (coordinateVector i), fderiv ℝ X x (coordinateVector j)⟫_ℝ) := by
  have hXX := (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hD (i : Fin n) : fderiv ℝ (fun y => fderiv ℝ X y (U y)) x (coordinateVector i) =
      fderiv ℝ X x (fderiv ℝ U x (coordinateVector i)) +
        localSecond X x (U x) (coordinateVector i) := by
    have h := congrArg
      (fun L : LocalModel n →L[ℝ] LocalModel m => L (coordinateVector i))
      (hXX.hasFDerivAt.clm_apply hU.hasFDerivAt).fderiv
    change _ = fderiv ℝ X x (fderiv ℝ U x (coordinateVector i)) +
      fderiv ℝ (fderiv ℝ X) x (coordinateVector i) (U x) at h
    rw [h, hX.isSymmSndFDerivAt (by simp)]
    rfl
  unfold chartDivergence
  simp_rw [hD, inner_add_left, metricTrace_add]
  congr 1
  unfold metricTrace
  simp_rw [smul_eq_mul, inverseGram_inner_tangent_coordinate himm]

/-- The coordinate contraction of the metric derivative is twice the chart-frame term
in the divergence. This is the contraction appearing in Jacobi's formula. -/
theorem inverseGram_metricDerivative_trace
    {X : LocalModel n → LocalModel m} {x : LocalModel n}
    (hX : ContDiffAt ℝ 2 X x) (u : LocalModel n) :
    ((Area.chartGram X x)⁻¹ *
      Matrix.of (fun i j => fderiv ℝ (fun y => Area.chartGram X y i j) x u)).trace =
        2 * metricTrace (Area.chartGram X x) (fun i j =>
          ⟪localSecond X x u (coordinateVector i), fderiv ℝ X x (coordinateVector j)⟫_ℝ) := by
  let T (i j : Fin n) :=
    ⟪localSecond X x u (coordinateVector i), fderiv ℝ X x (coordinateVector j)⟫_ℝ
  let g := Area.chartGram X x
  have hEntry (i j : Fin n) : fderiv ℝ (fun y => Area.chartGram X y j i) x u = T i j + T j i := by
    rw [fderiv_chartGram_apply hX u j i, real_inner_comm]
  have hswap : (∑ i, ∑ j, g⁻¹ i j * T j i) = ∑ i, ∑ j, g⁻¹ i j * T i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [chartGram_inv_entry_comm X x j i]
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, hEntry,
    mul_add, Finset.sum_add_distrib]
  change (∑ i, ∑ j, g⁻¹ i j * T i j) + (∑ i, ∑ j, g⁻¹ i j * T j i) = _
  rw [hswap]
  unfold metricTrace
  change (∑ i, ∑ j, g⁻¹ i j * T i j) + (∑ i, ∑ j, g⁻¹ i j * T i j) =
    2 * ∑ i, ∑ j, g⁻¹ i j * T i j
  rw [two_mul]

private theorem contDiffAt_chartGram_entry {X : LocalModel n → LocalModel m}
    {x : LocalModel n} (hX : ContDiffAt ℝ 2 X x) (i j : Fin n) :
    ContDiffAt ℝ 1 (fun y => Area.chartGram X y i j) x := by
  have hv (k : Fin n) : ContDiffAt ℝ 1 (fun y => fderiv ℝ X y (coordinateVector k)) x :=
    (ContinuousLinearMap.apply ℝ (LocalModel m) (coordinateVector k)).contDiff.contDiffAt.comp x
      (hX.fderiv_right (by norm_num))
  exact (hv i).inner ℝ (hv j)

private theorem differentiableAt_chartGram_entry {X : LocalModel n → LocalModel m}
    {x : LocalModel n} (hX : ContDiffAt ℝ 2 X x) (i j : Fin n) :
    DifferentiableAt ℝ (fun y => Area.chartGram X y i j) x :=
  (contDiffAt_chartGram_entry hX i j).differentiableAt_one

private theorem contDiffAt_det_chartGram {X : LocalModel n → LocalModel m}
    {x : LocalModel n} (hX : ContDiffAt ℝ 2 X x) :
    ContDiffAt ℝ 1 (fun y => (Area.chartGram X y).det) x := by
  simp_rw [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (contDiffAt_prod (fun i _ => contDiffAt_chartGram_entry hX (σ i) i))

/-- The chart Jacobian is continuously differentiable at a regular twice continuously
differentiable parametrization point. -/
theorem contDiffAt_chartJacobian {X : LocalModel n → LocalModel m}
    {x : LocalModel n} (hX : ContDiffAt ℝ 2 X x)
    (himm : Injective (fderiv ℝ X x)) : ContDiffAt ℝ 1 (Area.jacobian X) x :=
  (contDiffAt_det_chartGram hX).sqrt (chartGram_posDef himm).det_pos.ne'

theorem differentiableAt_chartJacobian {X : LocalModel n → LocalModel m}
    {x : LocalModel n} (hX : ContDiffAt ℝ 2 X x)
    (himm : Injective (fderiv ℝ X x)) :
    DifferentiableAt ℝ (Area.jacobian X) x :=
  (contDiffAt_chartJacobian hX himm).differentiableAt_one

/-- The derivative of the induced area density accounts for the differentiated chart frame. -/
theorem fderiv_chartJacobian_eq {X : LocalModel n → LocalModel m}
    {x : LocalModel n} (hX : ContDiffAt ℝ 2 X x)
    (himm : Injective (fderiv ℝ X x)) (u : LocalModel n) :
    fderiv ℝ (Area.jacobian X) x u =
      Area.jacobian X x * metricTrace (Area.chartGram X x) (fun i j =>
        ⟪localSecond X x u (coordinateVector i), fderiv ℝ X x (coordinateVector j)⟫_ℝ) := by
  let J := Area.jacobian X
  let g := Area.chartGram X
  let T := metricTrace (g x) (fun i j =>
    ⟪localSecond X x u (coordinateVector i), fderiv ℝ X x (coordinateVector j)⟫_ℝ)
  have hJ := differentiableAt_chartJacobian hX himm
  have hJpos : 0 < J x := Real.sqrt_pos.2 (chartGram_posDef himm).det_pos
  have hSq (y : LocalModel n) : J y * J y = (g y).det :=
    Real.mul_self_sqrt (Matrix.posSemidef_gram ℝ _).det_nonneg
  have hSqEq : (J * J) = (fun y => (g y).det) := funext hSq
  have hD := congrArg (fun L : LocalModel n →L[ℝ] ℝ => L u)
    (hJ.hasFDerivAt.mul hJ.hasFDerivAt).fderiv
  rw [hSqEq] at hD
  change fderiv ℝ (fun y => (g y).det) x u =
    J x * fderiv ℝ J x u + J x * fderiv ℝ J x u at hD
  have hJacobi := fderiv_det_apply_eq_det_mul_trace_inv
    (differentiableAt_chartGram_entry hX) (chartGram_posDef himm).det_pos.ne' u
  change fderiv ℝ (fun y => (g y).det) x u =
    (g x).det * ((g x)⁻¹ *
      Matrix.of (fun i j => fderiv ℝ (fun y => g y i j) x u)).trace at hJacobi
  rw [inverseGram_metricDerivative_trace hX u, ← hSq x] at hJacobi
  have hcancel : (2 * J x) * fderiv ℝ J x u = (2 * J x) * (J x * T) := by
    calc
      (2 * J x) * fderiv ℝ J x u = fderiv ℝ (fun y => (g y).det) x u := by
        rw [hD]
        ring
      _ = _ := by
        rw [hJacobi]
        dsimp only [T, g]
        ring
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hJpos.ne') hcancel

/-- The divergence times the area density is the coordinate divergence of the weighted
contravariant components of the field. -/
theorem chartJacobian_mul_chartDivergence_pushforward
    {X : LocalModel n → LocalModel m} {U : LocalModel n → LocalModel n} {x : LocalModel n}
    (hX : ContDiffAt ℝ 2 X x) (hU : DifferentiableAt ℝ U x)
    (himm : Injective (fderiv ℝ X x)) :
    Area.jacobian X x * chartDivergence X (fun y => fderiv ℝ X y (U y)) x =
      ∑ i, fderiv ℝ (fun y => Area.jacobian X y • U y) x (coordinateVector i) i := by
  let J := Area.jacobian X
  have hJ := differentiableAt_chartJacobian hX himm
  have hprod (i : Fin n) : fderiv ℝ (fun y => J y • U y) x (coordinateVector i) i =
      J x * fderiv ℝ U x (coordinateVector i) i + fderiv ℝ J x (coordinateVector i) * U x i := by
    have h := hJ.hasFDerivAt.smul hU.hasFDerivAt
    change HasFDerivAt (fun y => J y • U y) _ x at h
    exact congrArg (fun L : LocalModel n →L[ℝ] LocalModel n => L (coordinateVector i) i) h.fderiv
  have hrepr : ∑ i, U x i • coordinateVector i = U x :=
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (U x)
  have hsum : ∑ i, fderiv ℝ J x (coordinateVector i) * U x i = fderiv ℝ J x (U x) := by
    have h := congrArg (fun w => fderiv ℝ J x w) hrepr
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using h
  change J x * chartDivergence X (fun y => fderiv ℝ X y (U y)) x =
    ∑ i, fderiv ℝ (fun y => J y • U y) x (coordinateVector i) i
  rw [chartDivergence_pushforward_eq hX hU himm]
  simp only [hprod, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum, fderiv_chartJacobian_eq hX himm]
  ring

end

end YauGap.Geometry
