module
public import YauGap.Rotation.IncrementFixedComponentReceiver
public import YauGap.Rotation.IncrementWeightedCauchy

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 2000000

theorem incrementVolume_Lp_norm_sq {X F:Type*}[MeasurableSpace X][NormedAddCommGroup F][InnerProductSpace ℝ F]
    {μ:Measure X}(p:Lp F 2 μ):
    (∫x,‖p x‖^2∂μ)=‖p‖^2:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>(real_inner_self_eq_norm_sq _).symm

/-- Actual normalization and bounded-energy scaling of any smooth
scalar inverse test or gradient magnitude. -/
theorem incrementVolume_normalized_test {g:V→ℝ}(hg:Continuous g){t C:ℝ}
    (ht:0≤t)(hC:0≤C)(hS:(∫q,g q^2∂sphereVolume n)≤C*t^2):
    MemLp (fun x:S=>g x) 2 ρ ∧
    Real.sqrt (∫x:S,g x^2∂ρ)≤Real.sqrt (W⁻¹*C)*t:=by
  refine ⟨actual_normalized_test_memLp (hg.comp continuous_subtypeVal),?_⟩
  rw [integral_sphericalProbability_ambient_ae (fun q=>g q^2) (hg.pow 2).aestronglyMeasurable]
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr (roundVolume_mass_pos n).le))).trans_eq ?_
  rw [←mul_assoc,Real.sqrt_mul (by positivity : 0≤W⁻¹*C),Real.sqrt_sq ht]

theorem incrementVolume_component_tests {t C:ℝ}(ht:0≤t)(hC:0≤C)
    {b:SmoothSphereTests n}{d:ℝ}(hb:IncrementComponentTest t C b d)(v:V)(hv:‖v‖≤1):
    let φ:=incrementScalarDivTest b.val v
    MemLp (fun x:S=>‖roundGradient b.val x‖) 2 ρ ∧
    Real.sqrt (∫x:S,‖roundGradient b.val x‖^2∂ρ)≤Real.sqrt (W⁻¹*C)*t ∧
    MemLp (fun x:S=>φ x) 2 ρ ∧
    Real.sqrt (∫x:S,φ x^2∂ρ)≤Real.sqrt (W⁻¹*(2*(1+((n:ℝ)-1)^2)*C))*t:=by
  dsimp only
  have hG:ContDiff ℝ ∞ (roundGradient b.val):=contDiff_iff_contDiffAt.mpr fun q=>
    contDiffAt_sphereProjectedGradient_of_contDiffAt b.property.contDiffAt
  have hφ:=increment_scalarDivTest_smooth b.property v
  obtain ⟨ha,hg⟩:=incrementVolume_normalized_test hG.continuous.norm ht hC hb.grad
  have hp: (∫q,(incrementScalarDivTest b.val v q)^2∂sphereVolume n)≤
      (2*(1+((n:ℝ)-1)^2)*C)*t^2:=by
    have h:=(increment_scalarDivTest_integrated b.property v hv).1
    change (∫q,‖incrementScalarDivTest b.val v q‖^2∂sphereVolume n)≤_ at h
    simp only [Real.norm_eq_abs,sq_abs] at h
    have hB:(∫q,(b.val q)^2∂sphereVolume n)≤C*t^2:=hb.value
    exact h.trans (by
      have he:=add_le_add hb.grad (mul_le_mul_of_nonneg_left hB (sq_nonneg ((n:ℝ)-1)))
      refine (mul_le_mul_of_nonneg_left he (by norm_num: (0:ℝ)≤2)).trans_eq ?_
      ring)
  obtain ⟨hM,hS⟩:=incrementVolume_normalized_test hφ.continuous ht (show 0≤2*(1+((n:ℝ)-1)^2)*C by positivity) hp
  exact ⟨ha,hg,hM,hS⟩

end YauGap.Rotation
