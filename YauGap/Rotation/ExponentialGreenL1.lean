module
public import YauGap.Rotation.ExponentialGreenGlobalSphere

/-! True global Green kernel is L¹ with a uniform radial mass bound.
The same estimate works for truncated flux primitives, using only
unimodality of the actual sin^n spherical density about the equator. -/
@[expose] public noncomputable section
open Set Filter Function MeasureTheory Metric Real
open scoped Topology ENNReal InnerProductSpace
namespace YauGap.Rotation
noncomputable section

theorem greenFluxPrimitive_measurable (n:ℕ) {ω:ℝ} {F:ℝ→ℝ}
    (hω:0<ω) (hF:ContinuousOn F (Ioo 0 π)):
    Measurable (greenFluxPrimitive n ω F) := by
  have hC:ContinuousOn (greenFluxPrimitive n ω F) (Ioo 0 π):=fun x hx=>
    (greenFluxPrimitive_hasDerivAt n hω hF hx).continuousAt.continuousWithinAt
  have he:(greenFluxPrimitive n ω F)=(Ioo 0 π).piecewise (greenFluxPrimitive n ω F) (fun _=>0):=by
    funext x
    by_cases hx:x∈Ioo 0 π
    · simp [Set.piecewise,hx]
    · simp [Set.piecewise,greenFluxPrimitive,hx]
  rw [he]
  exact hC.measurable_piecewise continuousOn_const measurableSet_Ioo

theorem spherical_sin_density_inward {a l:ℝ} (hl:l∈Ioo 0 π)
    (ha:a∈uIcc (π/2) l) : Real.sin l≤Real.sin a := by
  by_cases h:l≤π/2
  · rw [uIcc_of_ge h] at ha
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hl.1,pi_pos]) ha.2 ha.1
  · have hle:π/2≤l:=le_of_not_ge h
    rw [uIcc_of_le hle] at ha
    rw [←Real.sin_pi_sub l,←Real.sin_pi_sub a]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hl.2,pi_pos]) (by linarith [ha.1]) (by linarith [ha.2])

theorem greenFluxPrimitive_weighted_bound (n:ℕ) {ω B l:ℝ} {F:ℝ→ℝ}
    (hω:0<ω) (hB:0≤B) (hl:l∈Ioo 0 π)
    (hF:∀ a∈Ioo 0 π,|F a|≤B) :
    |greenFluxPrimitive n ω F l| *(ω*Real.sin l^n)≤B*(π/2) := by
  let d (a:ℝ):ℝ:=ω*Real.sin a^n
  have heq:greenFluxPrimitive n ω F l=∫ a in π/2..l,F a/d a:=by simp [greenFluxPrimitive,hl,d]
  have hPos:0<d l:=mul_pos hω (pow_pos (Real.sin_pos_of_pos_of_lt_pi hl.1 hl.2) _)
  have H:∀ a∈uIoc (π/2) l,‖F a/d a‖≤B/d l:=by
    intro a ha
    have ha':a∈uIcc (π/2) l:=uIoc_subset_uIcc ha
    have haI:a∈Ioo 0 π:=⟨(lt_min pi_div_two_pos hl.1).trans_le ha'.1,
      ha'.2.trans_lt (max_lt (by linarith [pi_pos]) hl.2)⟩
    have hD:d l≤d a:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Real.sin_nonneg_of_mem_Icc ⟨hl.1.le,hl.2.le⟩) (spherical_sin_density_inward hl ha') _) hω.le
    rw [norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (hPos.le.trans hD)]
    exact (div_le_div_of_nonneg_right (hF a haI) (hPos.le.trans hD)).trans
      (div_le_div_of_nonneg_left hB hPos hD)
  have hNorm:=intervalIntegral.norm_integral_le_of_norm_le_const H
  rw [←heq,Real.norm_eq_abs] at hNorm
  calc
    _≤(|l-π/2| *(B/d l))*d l:=by simpa [d,mul_comm,mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_right hNorm hPos.le
    _=B*|l-π/2|:=by field_simp [hPos.ne']
    _≤B*(π/2):=mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hl.1],by linarith [hl.2]⟩) hB

variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

theorem sphericalGlobalGreen_flux_bound (n:ℕ) (b:OrthonormalBasis (Fin (n+2)) ℝ F)
    (y:sphere (0:F) 1) {l:ℝ} (hl:l∈Ioo 0 π):
    |∫ a in π..l,sphericalRadialAreaRatio F n*Real.sin a^n|≤1:=by
  let d (a:ℝ):ℝ:=sphericalRadialAreaRatio F n*Real.sin a^n
  have hd:Continuous d:=continuous_const.mul (Real.continuous_sin.pow _)
  have hPos:∀ a∈Icc 0 π,0≤d a:=fun a ha=>mul_nonneg (sphericalRadialAreaRatio_pos n).le
    (pow_nonneg (Real.sin_nonneg_of_mem_Icc ha) _)
  rw [intervalIntegral.integral_symm l π,abs_neg,abs_of_nonneg (intervalIntegral.integral_nonneg hl.2.le (fun a ha=>hPos a ⟨hl.1.le.trans ha.1,ha.2⟩))]
  exact (intervalIntegral.integral_mono_interval hl.1.le hl.2.le le_rfl
    (ae_restrict_of_forall_mem measurableSet_Ioc fun a ha=>hPos a ⟨ha.1.le,ha.2⟩) (hd.intervalIntegrable _ _)).trans_eq
      (sphericalRadialAreaRatio_integral n b y)

theorem sphericalGlobalGreen_measurable (n:ℕ) :
    Measurable (sphericalGlobalGreenRadial F n) := by
  apply greenFluxPrimitive_measurable n (sphericalRadialAreaRatio_pos n)
  exact (((continuous_const.mul (Real.continuous_sin.pow n)).intervalIntegrable 0 π).absolutelyContinuousOnInterval_intervalIntegral
    (c:=π) right_mem_uIcc).continuousOn.mono (by rw [uIcc_of_le pi_pos.le];exact Ioo_subset_Icc_self)

theorem sphericalGlobalGreen_weighted_bound (n:ℕ) (b:OrthonormalBasis (Fin (n+2)) ℝ F)
    (y:sphere (0:F) 1) {l:ℝ} (hl:l∈Ioo 0 π):
    |sphericalGlobalGreenRadial F n l| *(sphericalRadialAreaRatio F n*Real.sin l^n)≤π/2:=by
  simpa only [sphericalGlobalGreenRadial,one_mul] using
    greenFluxPrimitive_weighted_bound n (sphericalRadialAreaRatio_pos (F:=F) n) zero_le_one hl
      (fun a ha=>sphericalGlobalGreen_flux_bound n b y ha)

theorem sphericalGlobalGreen_L1 (n:ℕ) (b:OrthonormalBasis (Fin (n+2)) ℝ F)
    (y:sphere (0:F) 1):
    let G (x:sphere (0:F) 1):ℝ:=sphericalGlobalGreenRadial F n (sphericalRotationDistance y x)
    Integrable G (sphericalProbability F) ∧
      (∫ x,|G x|∂sphericalProbability F)≤π^2/2 := by
  let G (x:sphere (0:F) 1):ℝ:=sphericalGlobalGreenRadial F n (sphericalRotationDistance y x)
  let ω:=sphericalRadialAreaRatio F n
  have hω:0<ω:=sphericalRadialAreaRatio_pos n
  have hGm:Measurable G:=(sphericalGlobalGreen_measurable n).comp
    ((Real.continuous_arccos.comp (continuous_const.inner continuous_subtypeVal)).measurable)
  have hm:Measurable (fun a:ℝ=>ENNReal.ofReal |sphericalGlobalGreenRadial F n a|):=
    (continuous_abs.measurable.comp (sphericalGlobalGreen_measurable (F:=F) n)).ennreal_ofReal
  have he:(∫⁻ x,ENNReal.ofReal |G x|∂sphericalProbability F)=
      ∫⁻ a in Ioo 0 π,ENNReal.ofReal (|sphericalGlobalGreenRadial F n a| *(ω*Real.sin a^n)):=by
    change ∫⁻ x,ENNReal.ofReal |sphericalGlobalGreenRadial F n (sphericalRotationDistance y x)|∂sphericalProbability F=_
    rw [lintegral_sphericalProbability_angle n b y hm]
    have hf:Measurable (fun a:ℝ=>ENNReal.ofReal (Real.sin a^n)*ENNReal.ofReal |sphericalGlobalGreenRadial F n a|):=
      (Real.continuous_sin.pow n).measurable.ennreal_ofReal.mul hm
    rw [←lintegral_const_mul _ hf]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro a ha
    change ENNReal.ofReal ω*(ENNReal.ofReal (Real.sin a^n)*ENNReal.ofReal |sphericalGlobalGreenRadial F n a|)=ENNReal.ofReal (|sphericalGlobalGreenRadial F n a| * (ω*Real.sin a^n))
    rw [ENNReal.ofReal_mul (abs_nonneg _),ENNReal.ofReal_mul hω.le]
    ac_rfl
  have hB:(∫⁻ x,ENNReal.ofReal |G x|∂sphericalProbability F)≤ENNReal.ofReal (π^2/2):=by
    rw [he]
    calc
      _≤∫⁻ _ in Ioo (0:ℝ) π,ENNReal.ofReal (π/2):=
        setLIntegral_mono' measurableSet_Ioo fun a ha=>ENNReal.ofReal_le_ofReal (sphericalGlobalGreen_weighted_bound n b y ha)
      _=ENNReal.ofReal (π^2/2):=by
        rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,←ENNReal.ofReal_mul pi_div_two_pos.le]
        congr 1
        ring
  have hI:Integrable G (sphericalProbability F):=⟨hGm.aestronglyMeasurable,by
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs]
    exact hB.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hI,?_⟩
  have H:= (ofReal_integral_eq_lintegral_ofReal hI.abs (ae_of_all _ fun x=>abs_nonneg (G x))).trans_le hB
  have H':=ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun x=>abs_nonneg (G x)),ENNReal.toReal_ofReal (by positivity)] at H'

end
end YauGap.Rotation
