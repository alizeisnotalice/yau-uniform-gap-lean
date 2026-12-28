module
public import YauGap.Rotation.RootWedgeIntegral

@[expose] public noncomputable section
open MeasureTheory Metric Set
open scoped InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
local notation "S" => sphere (0:F) 1

theorem root_wedge_scaled_normal_norm (c:ℝ) (y x:S) {N v:F}
    (hN:‖N‖=1) (hy:⟪(y:F),N⟫_ℝ=0) (hx:⟪(x:F),v⟫_ℝ=0) :
    ‖rootWedgeLinear v (c • directSphereTransport (y:F) (x:F) N)‖ =
      |c| *‖rootWedgeTangential N (directSphereTransport (x:F) (y:F) v)‖ := by
  have hs:=root_wedge_linear_norm_sq v (c • directSphereTransport (y:F) (x:F) N)
  rw [root_wedge_scaled_normal c y x hN hy hx, ←sq_abs c,←mul_pow] at hs
  exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hs.le)
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hs.ge)

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- All the geometry is actual. A measurable volume gradient and surface
normal field define the joint projected norm, including boundary values. -/
def rootWedgeProjected (N : S→F) (v:S→F) (x y:S):ℝ:=
  ‖rootWedgeTangential (N y) (directSphereTransport (x:F) (y:F) (v x))‖

theorem rootWedgeProjected_measurable (N v:S→F) (hN:Measurable N) (hv:Measurable v) :
    Measurable (Function.uncurry (rootWedgeProjected N v)) := by
  unfold rootWedgeProjected rootWedgeTangential directSphereTransport Function.uncurry
  fun_prop

/-- The normal part of the actual vector kernel, integrated over the true
source measure. The output is a joint ball integral, not a supremum of v. -/
theorem root_wedge_actual_normal_annulus (μ ν : Measure S) [SFinite μ] [SFinite ν]
    (r:ℝ) (k:S→S→ℝ) (G:S→ℝ) (N v:S→F)
    (hk:Measurable (Function.uncurry k)) (hG:Measurable G)
    (hNm:Measurable N) (hvm:Measurable v)
    (hN:∀ᵐ y∂μ,‖N y‖=1 ∧ ⟪(y:F),N y⟫_ℝ=0)
    (hv:∀x:S,⟪(x:F),v x⟫_ℝ=0)
    (hInt:∀x,Integrable (fun y=>(k x y*G y) • directSphereTransport (y:F) (x:F) (N y)) μ)
    (B D:ℝ≥0∞) (hμ:∀x,μ (ball x r)≤B)
    (hK:∀x y,ENNReal.ofReal |k x y|≤D) (hSupport:∀x y,y∉ball x r→k x y=0) :
    (∫⁻ x,ENNReal.ofReal (rootWedgeSquared
      (∫ y,(k x y*G y) • directSphereTransport (y:F) (x:F) (N y)∂μ) (v x))∂ν) ≤
      (D*D*B)*(∫⁻ y,∫⁻ x in ball y r, (ENNReal.ofReal (|G y| *rootWedgeProjected N v x y))^2∂ν∂μ) := by
  let K := fun x y=>ENNReal.ofReal |k x y|
  let A := fun x y=>ENNReal.ofReal (|G y| *rootWedgeProjected N v x y)
  have hKm : Measurable (Function.uncurry K) := (continuous_abs.measurable.comp hk).ennreal_ofReal
  have hAm : Measurable (Function.uncurry A) := (((continuous_abs.measurable.comp hG).comp measurable_snd).mul (rootWedgeProjected_measurable N v hNm hvm)).ennreal_ofReal
  have hRow (x:S) : ENNReal.ofReal ‖rootWedgeLinear (v x)
      (∫ y,(k x y*G y) • directSphereTransport (y:F) (x:F) (N y)∂μ)‖ ≤ ∫⁻ y,K x y*A x y∂μ := by
    refine (ENNReal.ofReal_le_ofReal (root_wedge_integral_norm_le μ (v x) _ (hInt x))).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal (((rootWedgeLinear (v x)).integrable_comp (hInt x)).norm) (ae_of_all _ fun _=>norm_nonneg _)]
    apply lintegral_mono_ae
    filter_upwards [hN] with y hy
    rw [root_wedge_scaled_normal_norm _ y x hy.1 hy.2 (hv x),abs_mul]
    simp only [K,A,rootWedgeProjected]
    rw [←ENNReal.ofReal_mul (abs_nonneg _)]
    rw [mul_assoc]
  calc
    _ ≤ ∫⁻ x,(∫⁻ y,K x y*A x y∂μ)^2∂ν := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [root_wedge_squared_ofReal]
      exact pow_le_pow_left₀ (by positivity) (hRow x) 2
    _ ≤ _ := root_wedge_annulus_sq μ ν r K A hKm hAm B D hμ hK (fun x y hy=>by simp [K,hSupport x y hy])

end YauGap.Rotation
