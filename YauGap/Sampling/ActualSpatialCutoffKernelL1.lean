module

public import YauGap.Rotation.ExponentialRadialProfile
public import YauGap.Rotation.ExponentialGreenAngleMeasure
public import YauGap.Rotation.ExponentialSphereHausdorff

/-! # Actual radial derivative L¹ row on the physical round sphere -/

@[expose] public noncomputable section
open Filter Function MeasureTheory Metric Set Real
open scoped ENNReal InnerProductSpace Topology
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Rotation
variable {n:ℕ}

def actualSpatialRadialDerivative (K:ℝ→ℝ) (t:ℝ) : ℝ→ℝ≥0∞ :=
  (Ioo 0 t).indicator (fun l=>ENNReal.ofReal |deriv K l|)

theorem actualSpatialRadialDerivative_measurable (K:ℝ→ℝ) (t:ℝ) :
    Measurable (actualSpatialRadialDerivative K t) :=
  by
  have h : Measurable (fun l=>|deriv K l|):=by simpa only [Real.norm_eq_abs] using (measurable_deriv K).norm
  exact h.ennreal_ofReal.indicator measurableSet_Ioo

theorem actualSpatialRadialDerivative_probability_row (n:ℕ) (y:RoundSphere n) (K:ℝ→ℝ)
    {t C:ℝ} (ht:0<t) (htπ:t≤Real.pi/2) (hC:0≤C)
    (hK:∀ l∈Ioo 0 t,|deriv K l|≤C*edgeWeight n (l/t)/l^n) :
    (∫⁻ x:RoundSphere n,actualSpatialRadialDerivative K t (sphericalRotationDistance y x)
      ∂sphericalProbability (E (n+2)))≤ENNReal.ofReal (sphericalRadialAreaRatio (E (n+2)) n*C*t) := by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let ω:=sphericalRadialAreaRatio (E (n+2)) n
  have hω:=sphericalRadialAreaRatio_pos (F:=E (n+2)) n
  rw [lintegral_sphericalProbability_angle n b y (actualSpatialRadialDerivative_measurable K t)]
  have hPoint (l:ℝ) : ENNReal.ofReal (Real.sin l^n)*actualSpatialRadialDerivative K t l≤
      (Ioo 0 t).indicator (fun _=>ENNReal.ofReal C) l := by
    by_cases hl:l∈Ioo (0:ℝ) t
    · rw [actualSpatialRadialDerivative,indicator_of_mem hl,indicator_of_mem hl,
        ←ENNReal.ofReal_mul]
      · apply ENNReal.ofReal_le_ofReal
        have hs:0≤Real.sin l:=(Real.sin_pos_of_pos_of_lt_pi hl.1 (by linarith [hl.2,Real.pi_pos])).le
        have hsp:Real.sin l^n≤l^n:=pow_le_pow_left₀ hs (Real.sin_lt hl.1).le _
        have hE:=edgeWeight_le_one n (div_nonneg hl.1.le ht.le)
        have hnE:0≤edgeWeight n (l/t):=by unfold edgeWeight;positivity
        calc
          _≤l^n*|deriv K l|:=mul_le_mul_of_nonneg_right hsp (abs_nonneg _)
          _≤l^n*(C*edgeWeight n (l/t)/l^n):=mul_le_mul_of_nonneg_left (hK l hl) (pow_nonneg hl.1.le _)
          _=C*edgeWeight n (l/t):=by field_simp [pow_ne_zero _ hl.1.ne']
          _≤C:=mul_le_of_le_one_right hC hE
      · exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hl.1.le (by linarith [hl.2,Real.pi_pos])) _
    · rw [actualSpatialRadialDerivative,indicator_of_notMem hl,indicator_of_notMem hl,mul_zero]
  have hInt : (∫⁻ l in Ioo (0:ℝ) Real.pi,ENNReal.ofReal (Real.sin l^n)*actualSpatialRadialDerivative K t l)≤
      ENNReal.ofReal (C*t):=by
    calc
      _≤∫⁻ l in Ioo (0:ℝ) Real.pi,(Ioo 0 t).indicator (fun _=>ENNReal.ofReal C) l:=lintegral_mono hPoint
      _≤∫⁻ l,(Ioo 0 t).indicator (fun _=>ENNReal.ofReal C) l:=lintegral_mono' Measure.restrict_le_self le_rfl
      _=ENNReal.ofReal (C*t):=by
        rw [lintegral_indicator measurableSet_Ioo,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,
          Real.volume_Ioo,sub_zero,←ENNReal.ofReal_mul hC]
  exact (mul_le_mul_right hInt _).trans_eq (by rw [←ENNReal.ofReal_mul hω.le];congr 1;ring)

/-- Convert to the genuine physical (unnormalized Hausdorff) sphere
volume. This is the true row bound needed for the second cutoff error. -/
theorem actualSpatialRadialDerivative_volume_row (n:ℕ) (y:RoundSphere n) (K:ℝ→ℝ)
    {t C:ℝ} (ht:0<t) (htπ:t≤Real.pi/2) (hC:0≤C)
    (hK:∀ l∈Ioo 0 t,|deriv K l|≤C*edgeWeight n (l/t)/l^n) :
    (∫⁻ x,actualSpatialRadialDerivative K t (Real.arccos ⟪(y:E (n+2)),x⟫_ℝ)
      ∂sphereVolume n)≤
      ENNReal.ofReal (((roundVolume n).real univ*sphericalRadialAreaRatio (E (n+2)) n)*C*t) := by
  let f:=fun x:E (n+2)=>actualSpatialRadialDerivative K t (Real.arccos ⟪(y:E (n+2)),x⟫_ℝ)
  have hf:Measurable f:=(actualSpatialRadialDerivative_measurable K t).comp
    ((Real.continuous_arccos.comp (continuous_const.inner continuous_id)).measurable)
  have hMassPos:0<(roundVolume n).real univ:=roundVolume_mass_pos n
  have hMass:roundVolume n univ≠0:=by
    intro h
    simp only [measureReal_def,h,ENNReal.toReal_zero,lt_self_iff_false] at hMassPos
  have he : roundVolume n=(roundVolume n univ)•sphericalProbability (E (n+2)):=by
    rw [sphericalProbability_eq_roundProbability_all,roundProbability,smul_smul,
      ENNReal.mul_inv_cancel hMass (measure_ne_top _ _),one_smul]
  change (∫⁻ x,f x∂sphereVolume n)≤_
  rw [←map_roundVolume n,lintegral_map hf measurable_subtypeVal]
  nth_rw 1 [he]
  rw [lintegral_smul_measure,smul_eq_mul]
  have h := actualSpatialRadialDerivative_probability_row n y K ht htπ hC hK
  change (∫⁻ x:RoundSphere n,f x∂sphericalProbability (E (n+2)))≤_ at h
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [←ENNReal.ofReal_toReal (measure_ne_top (roundVolume n) univ),←ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  congr 1;rw [measureReal_def];ring

end YauGap.Sampling
