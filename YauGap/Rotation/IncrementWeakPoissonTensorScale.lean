module
public import YauGap.Rotation.IncrementWeakTensorTrace

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Limit
namespace YauGap.Rotation

/-- Actual original localized p/T estimate in physical measure.
The H⁻¹ bound is expressed on genuine arbitrary smooth tangent tensor tests
with their covariant column H¹ norm, and the scale factor is exactly sqrt(κ/r). -/
theorem increment_poisson_tensor_scale (n:ℕ)(hn:0<n):
    ∃ C:ℝ,0<C ∧ ∀ (M:Set (LocalAmbient n))(hM:Hypersurface M)(c:Round n→Bool)
      (hc:GlobalSides (wall M) c)(b:LocalAmbient n→ℝ)(hb:ContDiff ℝ ∞ b)
      (P:Set (LocalAmbient n)),MeasurableSet P→P⊆M→
      (∀ᵐ q∂surfaceMeasure M,q∉P→b q=0)→
      ∀ r κ : ℝ, 0 < r → r ≤ 1/8 → 0 ≤ κ →
      (∀q∈P,∀s,0<s→s≤6*r→surfaceMeasure M (ball q s)≤ENNReal.ofReal (κ*s^n))→
      let G:=surfaceL2 hM b hb.continuous
      let p:=sphereGradientVolume n (spherePoissonJet hM G)
      let T:=actualCanonicalPoissonT hM hc hn b hb
      (‖p‖≤C*Real.sqrt (κ/r)*‖G‖)∧
      (∀H:LocalAmbient n→LocalAmbient n→L[ℝ]LocalAmbient n,
        ContDiff ℝ ∞ H→(∀q,‖q‖=1→∀u,⟪q,H q u⟫_ℝ=0)→
        ‖∫q,⟪T q,covariantCoordinates (H q)⟫_ℝ∂sphereVolume n‖≤
          C*Real.sqrt (κ/r)*‖G‖*Real.sqrt (incrementTensorH1Sq H)):=by
  obtain ⟨C₀,hC₀,hGrad⟩:=increment_poisson_gradient_scale n
  obtain ⟨C₁,hC₁,hTrace⟩:=angularScale_trace_global_scalar_real n
  obtain ⟨C₂,hC₂,hNormal⟩:=increment_tensor_normal_trace_scale n
  obtain ⟨C₃,hC₃,hDiv⟩:=increment_tensor_divergence_integrated n
  let K:=Real.sqrt (C₀*C₁)
  let C:=1+K+Real.sqrt C₂+K*Real.sqrt C₃
  have hK:0≤K:=Real.sqrt_nonneg _
  have hC:0<C:=by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro M hM c hc b hb P hP hPM hs r κ hr hrSmall hκ hGrowth
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hPS:P⊆unitSphere n:=by
    intro q hq
    rw [unitSphere_eq_sphere]
    exact mem_sphere_zero_iff_norm.mpr (hM.2.2.1 q (hPM hq))
  let G:=surfaceL2 hM b hb.continuous
  let p:=sphereGradientVolume n (spherePoissonJet hM G)
  let T:=actualCanonicalPoissonT hM hc hn b hb
  have hSupp:∀ᵐ q∂surfaceMeasure M,q∉P→G q=0:=by
    filter_upwards [surfaceL2_ae hM b hb.continuous,hs] with q he hq hqn
    change G q=b q at he
    rw [he,hq hqn]
  have hp0:=hGrad M hM G P hP hSupp κ r C₁ hκ hr (by linarith) hC₁.le
    (by
      intro f hf
      have h:=hTrace hP MeasurableSet.univ hPS (surfaceMeasure M) hr hrSmall hκ
        (fun _ _=>subset_univ _) hGrowth (hf.of_le (by simp))
      rw [setIntegral_univ,setIntegral_univ] at h
      simp only [Real.norm_eq_abs,sq_abs] at h
      change _≤C₁*κ/r*(∫q,f q^2∂sphereVolume n)+
        C₁*κ*r*(∫q,‖roundGradient f q‖^2∂sphereVolume n) at h
      convert h using 1
      ring)
  have hp:‖p‖≤K*Real.sqrt (κ/r)*‖G‖:=by
    refine hp0.trans_eq ?_
    dsimp [K]
    congr 1
    rw [show C₀*C₁*κ/r=(C₀*C₁)*(κ/r) by ring,Real.sqrt_mul (by positivity)]
  refine ⟨hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (norm_nonneg _)),?_⟩
  · unfold C
    nlinarith [Real.sqrt_nonneg C₂,mul_nonneg hK (Real.sqrt_nonneg C₃)]
  · intro H hH hTan
    let N:=fun q=>⟪outwardSphereNormal M c q,H q (outwardSphereNormal M c q)⟫_ℝ
    let D:=poissonFullTensorDiv H
    let A:=incrementTensorH1Sq H
    have hA:0≤A:=incrementTensorH1Sq_nonneg H
    have hN:=hNormal M hM c hc P hP hPM r κ hr hrSmall hκ hGrowth H hH hTan
    have hD:=hDiv H hH hTan
    have hN':Real.sqrt (∫q in P,N q^2∂surfaceMeasure M)≤Real.sqrt C₂*Real.sqrt (κ/r)*Real.sqrt A:=by
      refine (Real.sqrt_le_sqrt hN).trans_eq ?_
      rw [show C₂*κ/r*A=C₂*(κ/r)*A by ring,Real.sqrt_mul (by positivity : 0≤C₂*(κ/r)),Real.sqrt_mul hC₂.le]
    have hD':Real.sqrt (∫q,‖D q‖^2∂sphereVolume n)≤Real.sqrt C₃*Real.sqrt A:=by
      refine (Real.sqrt_le_sqrt hD).trans_eq ?_
      rw [Real.sqrt_mul hC₃.le]
    have hT:=increment_tensor_dual_bound hM hc hn hb hP hs hH hTan
    change ‖∫q,⟪T q,covariantCoordinates (H q)⟫_ℝ∂sphereVolume n‖≤_
    refine hT.trans ?_
    calc
      _≤‖G‖*(Real.sqrt C₂*Real.sqrt (κ/r)*Real.sqrt A)+
        (K*Real.sqrt (κ/r)*‖G‖)*(Real.sqrt C₃*Real.sqrt A):=
          add_le_add (mul_le_mul_of_nonneg_left hN' (norm_nonneg _))
            (mul_le_mul hp hD' (Real.sqrt_nonneg _) (by positivity))
      _=(Real.sqrt C₂+K*Real.sqrt C₃)*Real.sqrt (κ/r)*‖G‖*Real.sqrt A:=by ring
      _≤_:=by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        unfold C
        nlinarith

end YauGap.Rotation
