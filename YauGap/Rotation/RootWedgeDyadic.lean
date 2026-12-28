module
public import YauGap.Rotation.RootWedgeCompensation
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace YauGap.Rotation

/-- Finite geometric weights, with exact constants. -/
theorem root_wedge_geom_sum_le (q:ℝ) (hq:0≤q) (hq1:q<1) (N:ℕ) :
    ∑ j∈Finset.range N,q^j≤1/(1-q) := by
  have he : (∑ j∈Finset.range N,q^j)=(1-q^N)/(1-q) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ,ih,pow_succ]; field_simp [ne_of_gt (sub_pos.mpr hq1)]; ring
  rw [he]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hq _)) (sub_nonneg.mpr hq1.le)

/-- Weighted triangle/Cauchy estimate on actual vectors. -/
theorem root_wedge_weighted_triangle {F:Type*} [NormedAddCommGroup F]
    (N:ℕ)(u:ℕ→F) :
    ‖∑ j∈Finset.range N,u j‖^2≤4*(∑ j∈Finset.range N,‖u j‖^2/(3/4:ℝ)^j) := by
  let w:=fun j:ℕ=>(3/4:ℝ)^j
  have hw (j:ℕ):0<w j:=pow_pos (by norm_num) _
  have hCS:=Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range N)
    (r:=fun j=>‖u j‖) (f:=w) (g:=fun j=>‖u j‖^2/w j)
    (fun j _=>(hw j).le) (fun j _=>div_nonneg (sq_nonneg _) (hw j).le)
    (fun j _=>by rw [mul_div_cancel₀ _ (hw j).ne'])
  calc
    _≤(∑ j∈Finset.range N,‖u j‖)^2:=pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _≤(∑ j∈Finset.range N,w j)*(∑ j∈Finset.range N,‖u j‖^2/w j):=hCS
    _≤_:=by
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun j _=>div_nonneg (sq_nonneg _) (hw j).le))
      convert root_wedge_geom_sum_le (3/4) (by norm_num) (by norm_num) N using 1 <;> norm_num

/-- Geometric sum in squared L² with no profile-count loss. The domain may
include a finite counting measure for all radius/profile pairs. -/
theorem root_wedge_dyadic_finite {X F:Type*}[MeasurableSpace X]
    [NormedAddCommGroup F][MeasurableSpace F][BorelSpace F][SecondCountableTopology F]
    (μ:Measure X) (u:ℕ→X→F) (hm:∀j,Measurable (u j)) (B:ℝ≥0∞)
    (hBudget:∀j,(∫⁻ x,ENNReal.ofReal (‖u j x‖^2)∂μ)≤ENNReal.ofReal ((1/2:ℝ)^j)*B) (N:ℕ) :
    (∫⁻ x,ENNReal.ofReal (‖∑ j∈Finset.range N,u j x‖^2)∂μ)≤12*B := by
  have hmeas (j:ℕ):Measurable (fun x=>ENNReal.ofReal (‖u j x‖^2/(3/4:ℝ)^j)):=
    (((hm j).norm.pow_const 2).div_const _).ennreal_ofReal
  calc
    _≤∫⁻ x,4*(∑ j∈Finset.range N,ENNReal.ofReal (‖u j x‖^2/(3/4:ℝ)^j))∂μ:=by
      apply lintegral_mono
      intro x
      have h:=ENNReal.ofReal_le_ofReal (root_wedge_weighted_triangle N (fun j=>u j x))
      rw [ENNReal.ofReal_mul (by norm_num : 0≤(4:ℝ)),ENNReal.ofReal_ofNat,
        ENNReal.ofReal_sum_of_nonneg (fun j _=>div_nonneg (sq_nonneg _) (by positivity))] at h
      exact h
    _=4*(∑ j∈Finset.range N,∫⁻ x,ENNReal.ofReal (‖u j x‖^2/(3/4:ℝ)^j)∂μ):=by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun j _=>hmeas j)),lintegral_finsetSum _ (fun j _=>hmeas j)]
    _≤4*(∑ j∈Finset.range N,ENNReal.ofReal ((2/3:ℝ)^j)*B):=by
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro j hj
      simp_rw [div_eq_mul_inv,ENNReal.ofReal_mul (sq_nonneg _)]
      rw [lintegral_mul_const _ ((hm j).norm.pow_const 2).ennreal_ofReal]
      calc
        _≤(ENNReal.ofReal ((1/2:ℝ)^j)*B)*ENNReal.ofReal (((3/4:ℝ)^j)⁻¹):=
          mul_le_mul_left (hBudget j) _
        _=ENNReal.ofReal ((2/3:ℝ)^j)*B:=by
          rw [mul_right_comm,←ENNReal.ofReal_mul (by positivity),←div_eq_mul_inv,←div_pow]
          norm_num
    _=4*(ENNReal.ofReal (∑ j∈Finset.range N,(2/3:ℝ)^j)*B):=by
      rw [←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun j _=>by positivity)]
    _≤_:=by
      have h : ENNReal.ofReal (∑ j∈Finset.range N,(2/3:ℝ)^j) ≤ (3:ℝ≥0∞) := by
        have hh: (∑ j∈Finset.range N,(2/3:ℝ)^j)≤3 := by
          convert root_wedge_geom_sum_le (2/3) (by norm_num) (by norm_num) N using 1 <;> norm_num
        simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hh
      calc
        _≤4*(3*B):=mul_le_mul_right (mul_le_mul_left h _) _
        _=12*B:=by ring

/-- Genuine limit of the dyadic normal wedge sum. The convergence is on
volume a.e. points, which permits the diagonal/interface null set. -/
theorem root_wedge_dyadic_limit {X F:Type*}[MeasurableSpace X]
    [NormedAddCommGroup F][MeasurableSpace F][BorelSpace F][SecondCountableTopology F]
    (μ:Measure X) (u:ℕ→X→F) (hm:∀j,Measurable (u j)) (B:ℝ≥0∞)
    (hBudget:∀j,(∫⁻ x,ENNReal.ofReal (‖u j x‖^2)∂μ)≤ENNReal.ofReal ((1/2:ℝ)^j)*B)
    (g:X→F) (hlim:∀ᵐ x∂μ,Tendsto (fun N=>∑ j∈Finset.range N,u j x) atTop (𝓝 (g x))) :
    (∫⁻ x,ENNReal.ofReal (‖g x‖^2)∂μ)≤12*B := by
  let q (N:ℕ)(x:X):=ENNReal.ofReal (‖∑ j∈Finset.range N,u j x‖^2)
  have hQ (N:ℕ):Measurable (q N) := ((Finset.measurable_sum _ (fun j _=>hm j)).norm.pow_const 2).ennreal_ofReal
  have hLim : ∀ᵐ x∂μ,ENNReal.ofReal (‖g x‖^2)=liminf (fun N=>q N x) atTop := by
    filter_upwards [hlim] with x hx
    exact (ENNReal.tendsto_ofReal (hx.norm.pow 2)).liminf_eq.symm
  rw [lintegral_congr_ae hLim]
  exact (lintegral_liminf_le hQ).trans (liminf_le_of_frequently_le' ((Eventually.of_forall
    (root_wedge_dyadic_finite μ u hm B hBudget)).frequently))

end YauGap.Rotation
