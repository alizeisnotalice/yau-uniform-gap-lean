module
public import YauGap.Rotation.IncrementWeightedCauchy
public import YauGap.Limit.ActualIncrementH1ComponentFormula

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "T" => CovariantTensor n
local notation "ρ" => sphericalProbability V
set_option maxHeartbeats 1600000

theorem increment_sphere_gradient_norm_memLp {b:V→ℝ}(hb:ContDiff ℝ ∞ b):
    MemLp (fun x:S=>‖roundGradient b x‖) 2 ρ:=
  actual_normalized_test_memLp ((continuous_roundGradient (hb.of_le (by simp))).norm.comp continuous_subtypeVal)

theorem increment_sphere_value_memLp {b:V→ℝ}(hb:ContDiff ℝ ∞ b):
    MemLp (fun x:S=>b x) 2 ρ:=actual_normalized_test_memLp (hb.continuous.comp continuous_subtypeVal)

theorem increment_radialGrad_norm_top {M:Set V}{c:Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:Separation.GlobalSides (Separation.wall M) c)
    {ξ:V→ℝ}{K:ℝ≥0}(hξ:LipschitzOnWith K ξ (unitSphere n)):
    MemLp (fun x:S=>‖gradient (radialExtension ξ) x‖) ∞ ρ:=by
  obtain ⟨P⟩:=actualProduct_scalar_data_sphere hM hc ξ hξ
  let g(j:ℕ)(x:S):V:=roundGradient (P.u j) x
  have hRep(j:ℕ)(x:S):g j x=gradient (radialExtension (P.u j)) x:=by
    rw [gradient_radialExtension_eq_sphereProjectedGradient (mem_sphere_zero_iff_norm.mp x.property)
      ((P.smooth j).differentiable (by simp) _)]
    rfl
  have hLim:∀ᵐ x:S ∂ρ,Tendsto (fun j=>g j x) atTop (𝓝 (gradient (radialExtension ξ) x)):=by
    filter_upwards [actual_normalized_ae_transfer P.radial_limit] with x hx
    exact hx.congr (fun j=>(hRep j x).symm)
  have hBd:∀ᵐ x:S ∂ρ,‖gradient (radialExtension ξ) x‖≤P.B:=by
    filter_upwards [hLim] with x hx
    exact le_of_tendsto hx.norm (Eventually.of_forall fun j=>by rw [hRep];exact P.radial_bound j x (mem_sphere_zero_iff_norm.mp x.property))
  apply memLp_top_of_bound (actualRadialGradientN_memLp hM hc hξ).norm.aestronglyMeasurable P.B
  filter_upwards [hBd] with x hx
  rwa [Real.norm_of_nonneg (norm_nonneg _)]

/-- Actual differentiated multiplier pairing. The source norm is exactly
the product ‖T_f‖|dξ|, not a global multiplier bound. -/
theorem increment_multiplier_derivative_pairs {M:Set V}{c:Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:Separation.GlobalSides (Separation.wall M) c)
    {ξ:V→ℝ}{K:ℝ≥0}(hξ:LipschitzOnWith K ξ (unitSphere n))
    (Tf:Lp T 2 ρ)(e v:V)(he:‖e‖≤1)(hv:‖v‖≤1)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b):
    let φ:=incrementScalarDivTest b v
    let B:=incrementWedgeTestLip ξ (fun _=>v) (gradient b)
    let D:=Real.sqrt (∫x:S,(‖Tf x‖*‖gradient (radialExtension ξ) x‖)^2∂ρ)
    |∫x:S,⟪actualTensorColumnCLM e (Tf x),B x⟫_ℝ∂ρ|≤
      2*D*Real.sqrt (∫x:S,‖roundGradient b x‖^2∂ρ)∧
    |∫x:S,φ x*⟪actualTensorColumnCLM e (Tf x),gradient (radialExtension ξ) x⟫_ℝ∂ρ|≤
      D*Real.sqrt (∫x:S,(φ x)^2∂ρ):=by
  dsimp only
  let φ:=incrementScalarDivTest b v
  let f(x:S):ℝ:=‖Tf x‖*‖gradient (radialExtension ξ) x‖
  have hK:MemLp f 2 ρ:=(Lp.memLp Tf).norm.mul (increment_radialGrad_norm_top hM hc hξ)
  have hG:=increment_sphere_gradient_norm_memLp hb
  have hφ:=increment_sphere_value_memLp (increment_scalarDivTest_smooth hb v)
  have hCol(x:S):‖actualTensorColumnCLM e (Tf x)‖≤‖Tf x‖:=
    ((actualTensorColumnCLM e).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ((incrementTensorColumn_opNorm_le e).trans he))
  constructor
  · apply increment_majorized_inner hK hG (by norm_num: (0:ℝ)≤2)
    apply ae_of_all
    intro x
    have hB:=increment_wedge_Lip_test_bound v hv b ξ (mem_sphere_zero_iff_norm.mp x.property)
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),abs_of_nonneg (norm_nonneg _)]
    exact (mul_le_mul (hCol x) hB (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  · have h:=increment_majorized_pair hK hφ (by norm_num: (0:ℝ)≤1)
      (h:=fun x:S=>φ x*⟪actualTensorColumnCLM e (Tf x),gradient (radialExtension ξ) x⟫_ℝ)
      (ae_of_all _ fun x=>by
        rw [abs_mul,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),one_mul]
        calc
          _≤|φ x| *(‖actualTensorColumnCLM e (Tf x)‖*‖gradient (radialExtension ξ) x‖):=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
          _≤|φ x| *(‖Tf x‖*‖gradient (radialExtension ξ) x‖):=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hCol x) (norm_nonneg _)) (abs_nonneg _)
          _=_:=by ring)
    simpa only [one_mul] using h

/-- True surface first-order tests. This lemma permits any measurable
source subset, without bounding the number of surface patches. -/
theorem increment_surface_firstOrder_pairs {M:Set V}{c:Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:Separation.GlobalSides (Separation.wall M) c)
    (μ:Measure S)[IsFiniteMeasure μ](hμ:∀ᵐ x:S∂μ,(x:V)∈M)
    (D:S→V)(hD:MemLp D 2 μ)(e v:V)(he:‖e‖≤1)(hv:‖v‖≤1)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b):
    let φ:=incrementScalarDivTest b v
    let Q:=incrementSurfaceWedgeTest M c e (fun _=>v) (gradient b)
    let B:=Real.sqrt (∫x:S,‖D x‖^2∂μ)
    |∫x:S,⟪D x,Q x⟫_ℝ∂μ|≤2*B*Real.sqrt (∫x:S,‖roundGradient b x‖^2∂μ)∧
    |∫x:S,φ x*⟪D x,e⟫_ℝ∂μ|≤B*Real.sqrt (∫x:S,(φ x)^2∂μ):=by
  dsimp only
  let φ:=incrementScalarDivTest b v
  let Q:=incrementSurfaceWedgeTest M c e (fun _=>v) (gradient b)
  have hY:MemLp (fun x:S=>‖roundGradient b x‖) 2 μ:=
    actual_normalized_test_memLp ((continuous_roundGradient (hb.of_le (by simp))).norm.comp continuous_subtypeVal)
  have hφ:MemLp (fun x:S=>φ x) 2 μ:=
    actual_normalized_test_memLp ((increment_scalarDivTest_smooth hb v).continuous.comp continuous_subtypeVal)
  constructor
  · apply increment_majorized_inner hD.norm hY (by norm_num: (0:ℝ)≤2)
    filter_upwards [hμ] with x hx
    have hN:‖outwardSphereNormal M c x‖=1:=(outwardSphereNormal_spec hM hc hx).1
    have hQ:=increment_surface_gradient_test_bound e v he hv b (mem_sphere_zero_iff_norm.mp x.property) hN
    rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hQ (norm_nonneg _)).trans_eq (by ring)
  · have h:=increment_majorized_pair hD.norm hφ (by norm_num: (0:ℝ)≤1)
      (h:=fun x:S=>φ x*⟪D x,e⟫_ℝ)
      (ae_of_all _ fun x=>by
        rw [abs_mul,abs_of_nonneg (norm_nonneg _),one_mul]
        calc
          _≤|φ x| *(‖D x‖*‖e‖):=mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
          _≤|φ x| *‖D x‖:=mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) he) (abs_nonneg _)
          _=_:=by ring)
    simpa only [one_mul] using h

end YauGap.Rotation
