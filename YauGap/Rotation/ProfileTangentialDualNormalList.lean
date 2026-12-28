module
public import YauGap.Rotation.ProfileTangentialDualPotentialList
public import YauGap.Rotation.AngularScaleGeometryNormalBound

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal Classical
namespace YauGap.Rotation

/-- Actual signed vector Bochner integrals over one measure, with the
pointwise finite squared-list bound. The positive row is only a
domination of the original signed vector outputs, never a replacement.
The inequality stays valid when a kernel integral is undefined; in
the application fixed smooth geometry yields genuine integrability. -/
theorem profileVectorList_lintegral {X H ι:Type*}[MeasurableSpace X]
    [NormedAddCommGroup H][InnerProductSpace ℝ H][CompleteSpace H]
    (μ:Measure X)(J:Finset ι)(L:X→H)(G:ι→X→ℝ){A:ℝ}(hA:0≤A)
    (hList:∀ᵐ x∂μ,(∑m∈J,(G m x)^2)≤A^2):
    ENNReal.ofReal (∑m∈J,‖∫x,G m x•L x∂μ‖^2)≤
      (ENNReal.ofReal A)^2*(∫⁻x,ENNReal.ofReal ‖L x‖∂μ)^2:=by
  let F(m:ι):H:=∫x,G m x•L x∂μ
  let S₀:ℝ:=∑m∈J,‖F m‖^2
  have hS₀:0≤S₀:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  let g(m:ι)(x:X):ℝ:=⟪F m,G m x•L x⟫_ℝ
  have hi(m:ι):Integrable (g m) μ:=by
    by_cases h:Integrable (fun x=>G m x•L x) μ
    · exact (h.inner_const (F m)).congr (ae_of_all _ fun x=>real_inner_comm _ _)
    · have hz:F m=0:=integral_undef h
      simp [g,hz]
  have hEq(m:ι):(∫x,g m x∂μ)=‖F m‖^2:=by
    by_cases h:Integrable (fun x=>G m x•L x) μ
    · rw [show (∫x,g m x∂μ)=⟪F m,F m⟫_ℝ from integral_inner h (F m),real_inner_self_eq_norm_sq]
    · have hz:F m=0:=integral_undef h
      simp [g,hz]
  have hSum:S₀=∫x,∑m∈J,g m x∂μ:=by
    rw [integral_finsetSum _ (fun m _=>hi m)]
    simp_rw [hEq]
    rfl
  have hPoint:∀ᵐ x∂μ,|∑m∈J,g m x|≤Real.sqrt S₀*A*‖L x‖:=by
    filter_upwards [hList] with x hx
    calc
      _≤∑m∈J,|g m x|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑m∈J,‖F m‖*|G m x| * ‖L x‖:=Finset.sum_le_sum fun m _=>by
        unfold g
        rw [real_inner_smul_right,abs_mul]
        have hh:=mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (F m) (L x)) (abs_nonneg (G m x))
        exact hh.trans_eq (by ring)
      _=(∑m∈J,‖F m‖*|G m x|)*‖L x‖:=by rw [Finset.sum_mul]
      _≤_:=by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hh:=Real.sum_mul_le_sqrt_mul_sqrt J (fun m=>‖F m‖) (fun m=>|G m x|)
        simp_rw [sq_abs] at hh
        have hR:Real.sqrt (∑m∈J,(G m x)^2)≤A:=(Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq hA)
        exact hh.trans (mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _))
  have hgi:=integrable_finsetSum J (fun m _=>hi m)
  have hAbs:(ENNReal.ofReal S₀)≤ENNReal.ofReal (Real.sqrt S₀*A)*(∫⁻x,ENNReal.ofReal ‖L x‖∂μ):=by
    calc
      _≤ENNReal.ofReal (∫ x,|∑m∈J,g m x|∂μ):=by
        apply ENNReal.ofReal_le_ofReal
        rw [hSum]
        exact integral_mono_ae hgi hgi.abs (ae_of_all _ fun _=>le_abs_self _)
      _=∫⁻ x,ENNReal.ofReal |∑m∈J,g m x|∂μ:=ofReal_integral_eq_lintegral_ofReal hgi.abs (ae_of_all _ fun _=>abs_nonneg _)
      _≤_:=by
        rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_mono_ae
        filter_upwards [hPoint] with x hx
        exact (ENNReal.ofReal_le_ofReal hx).trans_eq (ENNReal.ofReal_mul (by positivity))
  change ENNReal.ofReal S₀≤_
  by_cases hS:S₀=0
  · simp [hS]
  · have hp:0<Real.sqrt S₀:=Real.sqrt_pos.2 (lt_of_le_of_ne hS₀ (Ne.symm hS))
    have he:ENNReal.ofReal S₀=(ENNReal.ofReal (Real.sqrt S₀))^2:=by
      rw [←ENNReal.ofReal_pow hp.le,Real.sq_sqrt hS₀]
    rw [he,ENNReal.ofReal_mul hp.le, mul_assoc] at hAbs
    have hh:ENNReal.ofReal (Real.sqrt S₀)≤ENNReal.ofReal A*(∫⁻x,ENNReal.ofReal ‖L x‖∂μ):=by
      have h:=hAbs
      rw [pow_two] at h
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp h
    rw [he,←mul_pow]
    exact pow_le_pow_left₀ zero_le hh 2

end YauGap.Rotation
