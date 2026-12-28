module
public import YauGap.Rotation.RootWedgeRadialAnnulus

@[expose] public noncomputable section
set_option maxHeartbeats 1500000
open MeasureTheory Metric Set
open scoped InnerProductSpace ENNReal BigOperators
namespace YauGap.Rotation
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
local notation "S" => sphere (0:F) 1

/-- Integrability of a literal bounded annular radial normal piece, with
only a.e. source normal information. -/
theorem root_wedge_radial_normal_integrable (μ:Measure S) [IsFiniteMeasure μ]
    (K:ℝ→ℝ) {n:ℕ} {t h C A:ℝ} (ht:0<t) (hh:0<h) (hC:0≤C) (hA:0≤A)
    (hDeriv:∀l∈Ioo 0 t,|deriv K l|≤C*edgeWeight n (l/t)/l^n)
    (G:S→ℝ) (hG:Measurable G) (hGbd:∀ᵐ y∂μ,|G y|≤A)
    (N:S→F) (hNm:Measurable N) (hN:∀ᵐ y∂μ,‖N y‖=1 ∧ ⟪(y:F),N y⟫_ℝ=0) (x:S) :
    Integrable (fun y=> (rootWedgeRadialDerivative K t h x y*G y) • directSphereTransport (y:F) (x:F) (N y)) μ := by
  apply Integrable.mono' (integrable_const (C*2^n/h^n*A))
  · have hk:Measurable (rootWedgeRadialDerivative K t h x):=
      by
      have hL : Measurable (fun y:S=>sphericalRotationDistance y x) := by unfold sphericalRotationDistance; fun_prop
      unfold rootWedgeRadialDerivative
      exact ((measurable_deriv K).comp hL).ite ((measurableSet_le measurable_const hL).inter
        ((measurableSet_lt hL measurable_const).inter (measurableSet_lt hL measurable_const))) measurable_const
    have hT:Measurable (fun y:S=>directSphereTransport (y:F) (x:F) (N y)):=by unfold directSphereTransport; fun_prop
    exact ((hk.mul hG).smul hT).aestronglyMeasurable
  · filter_upwards [hN,hGbd] with y hn hg
    rw [norm_smul,Real.norm_eq_abs,abs_mul,directSphereTransport_norm y x hn.2,hn.1,mul_one]
    exact mul_le_mul (root_wedge_radial_size K ht hh hC hDeriv x y) hg (abs_nonneg _) (by positivity)

/-- The sum of the joint projected norm budgets for a genuine common finite
profile list. The pointwise square-sum condition is used before integration. -/
theorem root_wedge_profile_joint_sum {ι:Type*} (s:Finset ι)
    (μ ν:Measure S) [SFinite ν] (r:ℝ) (N v:S→F)
    (hNm:Measurable N) (hvm:Measurable v) (G:ι→S→ℝ) (hG:∀j∈s,Measurable (G j))
    (A:ℝ) (hA:0≤A) (hGbd:∀ᵐ y∂μ,∑ j∈s,(G j y)^2≤A^2) :
    (∑ j∈s,∫⁻ y,∫⁻ x in ball y r,(ENNReal.ofReal (|G j y| *rootWedgeProjected N v x y))^2∂ν∂μ)≤
      ENNReal.ofReal (A^2)*(∫⁻ y,∫⁻ x in ball y r,(ENNReal.ofReal (rootWedgeProjected N v x y))^2∂ν∂μ) := by
  let P := fun y:S=>∫⁻ x in ball y r,(ENNReal.ofReal (rootWedgeProjected N v x y))^2∂ν
  have hpj : Measurable (Function.uncurry (rootWedgeProjected N v)) := rootWedgeProjected_measurable N v hNm hvm
  have hPm : Measurable P := by
    have hs : MeasurableSet {p:S×S|dist p.2 p.1<r}:=measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
    have hj : Measurable (fun p:S×S=>(ball p.1 r).indicator
      (fun x=>(ENNReal.ofReal (rootWedgeProjected N v x p.1))^2) p.2) :=
      (((hpj.comp measurable_swap).ennreal_ofReal).pow_const 2).indicator hs
    have hh : Measurable (fun y=>∫⁻ x,(ball y r).indicator
      (fun x=>(ENNReal.ofReal (rootWedgeProjected N v x y))^2) x∂ν):=hj.lintegral_prod_right'
    convert hh using 1
    funext y
    rw [lintegral_indicator measurableSet_ball]
  have he (j:ι) (y:S): (∫⁻ x in ball y r,(ENNReal.ofReal (|G j y| *rootWedgeProjected N v x y))^2∂ν)=
      ENNReal.ofReal ((G j y)^2)*P y := by
    simp_rw [ENNReal.ofReal_mul (abs_nonneg _),mul_pow]
    have hM : Measurable (fun x=>(ENNReal.ofReal (rootWedgeProjected N v x y))^2) :=
      ((hpj.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal).pow_const 2
    rw [lintegral_const_mul _ hM,←ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  simp_rw [he]
  rw [←lintegral_finsetSum s (f:=fun j y=>ENNReal.ofReal (G j y^2)*P y)
    (fun j hj=>((hG j hj).pow_const 2).ennreal_ofReal.mul hPm)]
  calc
    _ ≤ ∫⁻ y,ENNReal.ofReal (A^2)*P y∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hGbd] with y hy
      rw [←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun j _=>sq_nonneg (G j y))]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hy) _
    _ = _ := lintegral_const_mul _ hPm

end YauGap.Rotation
