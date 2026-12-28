module
public import YauGap.Rotation.IncrementWeakPoissonTrace

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Limit
namespace YauGap.Rotation
variable {n:ℕ}{M:Set (LocalAmbient n)}
local notation "V" => LocalAmbient n

/-- Literal first estimate of (5.2), from the true localized trace inequality
at scale r and the actual round mean-zero Poincaré inequality. -/
theorem increment_poisson_gradient_scale (n:ℕ):
    ∃ Cn:ℝ,0<Cn ∧ ∀ (M:Set (LocalAmbient n))(hM:Hypersurface M)(G:Lp ℝ 2 (surfaceMeasure M))
      (P:Set (LocalAmbient n)),MeasurableSet P→
      (∀ᵐ q∂surfaceMeasure M,q∉P→G q=0)→
      ∀ κ r C : ℝ, 0 ≤ κ → 0 < r → r ≤ 1 → 0 ≤ C →
      (∀ f:LocalAmbient n→ℝ,ContDiff ℝ ∞ f→
        (∫q in P,f q^2∂surfaceMeasure M)≤
          C*κ*(r⁻¹*(∫q,f q^2∂sphereVolume n)+r*(∫q,‖roundGradient f q‖^2∂sphereVolume n)))→
      ‖sphereGradientVolume n (spherePoissonJet hM G)‖≤Real.sqrt (Cn*C*κ/r)*‖G‖:=by
  obtain ⟨C₀,hC₀,hPoincare⟩:=sphere_poincare n
  let Cn:=C₀+1
  refine ⟨Cn,by positivity,?_⟩
  intro M hM G P hP hs κ r C hκ hr hr1 hC hTrace
  apply increment_poisson_gradient_of_trace hM G hP hs (by positivity)
  intro f
  let a:=f.val.val
  let hf:=SmoothSphereTests.smooth f.val
  let E:=∫q,‖roundGradient a q‖^2∂sphereVolume n
  have hE:0≤E:=integral_nonneg fun _=>sq_nonneg _
  have hA:‖sideGradientL2 (unitSphere n) (centeredSphereJetIn n f).val‖^2=E:=by
    change ‖sideGradientL2 (unitSphere n) (sideJetL2 (unitSphere n) a hf)‖^2=_
    rw [sideGradientL2_sideJetL2_norm_sq,sideMeasure_unitSphere]
  have hP:=hPoincare a hf f.property
  have hR:r≤r⁻¹:=by
    rw [←one_div]
    apply (le_div_iff₀ hr).2
    nlinarith [mul_le_mul_of_nonneg_left hr1 hr.le]
  calc
    _≤C*κ*(r⁻¹*(∫q,a q^2∂sphereVolume n)+r*E):=hTrace a hf
    _≤C*κ*(r⁻¹*(C₀*E)+r⁻¹*E):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left hP (by positivity)) (mul_le_mul_of_nonneg_right hR hE)
    _=Cn*C*κ/r*‖sideGradientL2 (unitSphere n) (centeredSphereJetIn n f).val‖^2:=by
      rw [hA]
      unfold Cn
      ring

end YauGap.Rotation
