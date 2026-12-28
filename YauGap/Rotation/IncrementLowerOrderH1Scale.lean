module
public import YauGap.Rotation.IncrementLowerOrderH1Weak
public import YauGap.Rotation.IncrementLowerOrderPair

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Limit YauGap.Resolvent
namespace YauGap.Rotation

/-- Actual closed H1 charge localized p/T estimate in physical measure.
The H⁻¹ bound is expressed on genuine arbitrary smooth tangent tensor tests
with their covariant column H¹ norm, and the scale factor is exactly sqrt(κ/r). -/
theorem increment_poisson_H1_tensor_scale (n:ℕ)(hn:0<n):
    ∃ C:ℝ,0<C ∧ ∀ (M:Set (LocalAmbient n))(hM:Hypersurface M)(c:Round n→Bool)
      (hc:GlobalSides (wall M) c)(A:graphClosure hM)
      (P:Set (LocalAmbient n)),MeasurableSet P→P⊆M→
      (∀ᵐ q∂surfaceMeasure M,q∉P→A.val.fst q=0)→
      ∀ r κ : ℝ, 0 < r → r ≤ 1/8 → 0 ≤ κ →
      (∀q∈P,∀s,0<s→s≤6*r→surfaceMeasure M (ball q s)≤ENNReal.ofReal (κ*s^n))→
      let G:=A.val.fst
      let p:=sphereGradientVolume n (spherePoissonJet hM G)
      let T:=actualPoissonH1T hM hc hn A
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
  intro M hM c hc A P hP hPM hs r κ hr hrSmall hκ hGrowth
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hPS:P⊆unitSphere n:=by
    intro q hq
    rw [unitSphere_eq_sphere]
    exact mem_sphere_zero_iff_norm.mpr (hM.2.2.1 q (hPM hq))
  let G:=A.val.fst
  let p:=sphereGradientVolume n (spherePoissonJet hM G)
  let T:=actualPoissonH1T hM hc hn A
  have hSupp:∀ᵐ q∂surfaceMeasure M,q∉P→G q=0:=hs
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
    let E:=incrementTensorH1Sq H
    have hA:0≤E:=incrementTensorH1Sq_nonneg H
    have hN:=hNormal M hM c hc P hP hPM r κ hr hrSmall hκ hGrowth H hH hTan
    have hD:=hDiv H hH hTan
    have hN':Real.sqrt (∫q in P,N q^2∂surfaceMeasure M)≤Real.sqrt C₂*Real.sqrt (κ/r)*Real.sqrt E:=by
      refine (Real.sqrt_le_sqrt hN).trans_eq ?_
      rw [show C₂*κ/r*E=C₂*(κ/r)*E by ring,Real.sqrt_mul (by positivity : 0≤C₂*(κ/r)),Real.sqrt_mul hC₂.le]
    have hD':Real.sqrt (∫q,‖D q‖^2∂sphereVolume n)≤Real.sqrt C₃*Real.sqrt E:=by
      refine (Real.sqrt_le_sqrt hD).trans_eq ?_
      rw [Real.sqrt_mul hC₃.le]
    have hT:=increment_H1_tensor_dual_bound hM hc hn A hP hs hH hTan
    change ‖∫q,⟪T q,covariantCoordinates (H q)⟫_ℝ∂sphereVolume n‖≤_
    refine hT.trans ?_
    calc
      _≤‖G‖*(Real.sqrt C₂*Real.sqrt (κ/r)*Real.sqrt E)+
        (K*Real.sqrt (κ/r)*‖G‖)*(Real.sqrt C₃*Real.sqrt E):=
          add_le_add (mul_le_mul_of_nonneg_left hN' (norm_nonneg _))
            (mul_le_mul hp hD' (Real.sqrt_nonneg _) (by positivity))
      _=(Real.sqrt C₂+K*Real.sqrt C₃)*Real.sqrt (κ/r)*‖G‖*Real.sqrt E:=by ring
      _≤_:=by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        unfold C
        nlinarith


/-- True localized rank-one scalar pairing, using actual physical
covariant tensor and fixed ambient Haar normalization. -/
theorem incrementRankTest_H1_scale (n:ℕ)(hn:0<n):
    ∃ C:ℝ,0<C∧∀(M:Set (LocalAmbient n))(hM:Hypersurface M)(c:Separation.Round n→Bool)
      (hc:Separation.GlobalSides (Separation.wall M) c)(A:graphClosure hM)
      (P:Set (LocalAmbient n)),MeasurableSet P→P⊆M→(∀ᵐ q∂surfaceMeasure M,q∉P→A.val.fst q=0)→
      ∀ r κ : ℝ, 0 < r → r ≤ 1/8 → 0 ≤ κ →
      (∀q∈P,∀s,0<s→s≤6*r→surfaceMeasure M (ball q s)≤ENNReal.ofReal (κ*s^n))→
      ∀i j:Fin (n+2),∀b:LocalAmbient n→ℝ,ContDiff ℝ ∞ b→
      let T:=actualPoissonH1TN hM hc hn A
      let G:=A.val.fst
      ‖∫q:RoundSphere n,b q*⟪actualTensorColumnCLM ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i) (T q),(EuclideanSpace.basisFun (Fin (n+2)) ℝ) j⟫_ℝ∂sphericalProbability (LocalAmbient n)‖≤
        (Measure.real (roundVolume n) univ)⁻¹*C*Real.sqrt (κ/r)*‖G‖*
          Real.sqrt ((∫q,b q^2∂sphereVolume n)+(∫q,‖roundGradient b q‖^2∂sphereVolume n)):=by
  obtain ⟨C,hC,hB⟩:=increment_poisson_H1_tensor_scale n hn
  obtain ⟨K,hK,hJ⟩:=incrementRankTest_basis_H1 n
  refine ⟨C*Real.sqrt K,by positivity,?_⟩
  intro M hM c hc A P hP hPM hs r κ hr hrS hκ hGrowth i j b hb
  let H:=incrementRankTest b ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i) ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) j)
  have hH:=incrementRankTest_smooth hb ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i) ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) j)
  have hT:∀q,‖q‖=1→∀u,⟪q,H q u⟫_ℝ=0:=incrementRankTest_tangent b ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i) ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) j)
  have hWeak:=(hB M hM c hc A P hP hPM hs r κ hr hrS hκ hGrowth).2 H hH hT
  let T₀:=actualPoissonH1T hM hc hn A
  let G:=A.val.fst
  let T:=actualPoissonH1TN hM hc hn A
  have hEq:(∫q:RoundSphere n,b q*⟪actualTensorColumnCLM ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i) (T q),(EuclideanSpace.basisFun (Fin (n+2)) ℝ) j⟫_ℝ∂sphericalProbability (LocalAmbient n))=
      (Measure.real (roundVolume n) univ)⁻¹*(∫q,⟪T₀ q,covariantCoordinates (H q)⟫_ℝ∂sphereVolume n):=by
    rw [←incrementRankTest_H1_pair hM hc hn A b ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i) ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) j)]
    exact increment_normalizedVolume_pair T₀ (covariantCoordinates_continuous.comp hH.continuous).aestronglyMeasurable
  change ‖∫q:RoundSphere n,b q*⟪actualTensorColumnCLM ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i) (T q),(EuclideanSpace.basisFun (Fin (n+2)) ℝ) j⟫_ℝ∂sphericalProbability (LocalAmbient n)‖≤_
  rw [hEq,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (measureReal_nonneg))]
  have hW:0≤(Measure.real (roundVolume n) univ)⁻¹:=inv_nonneg.mpr measureReal_nonneg
  rw [show (Measure.real (roundVolume n) univ)⁻¹*(C*Real.sqrt K)*Real.sqrt (κ/r)*‖A.val.fst‖*
      Real.sqrt ((∫q,b q^2∂sphereVolume n)+(∫q,‖roundGradient b q‖^2∂sphereVolume n))=
      (Measure.real (roundVolume n) univ)⁻¹*((C*Real.sqrt K)*Real.sqrt (κ/r)*‖G‖*
      Real.sqrt ((∫q,b q^2∂sphereVolume n)+(∫q,‖roundGradient b q‖^2∂sphereVolume n))) by
    change _=_
    ring]
  refine mul_le_mul_of_nonneg_left (hWeak.trans ?_) hW
  have hJ':Real.sqrt (incrementTensorH1Sq H)≤Real.sqrt K*Real.sqrt ((∫q,b q^2∂sphereVolume n)+(∫q,‖roundGradient b q‖^2∂sphereVolume n)):=by
    refine (Real.sqrt_le_sqrt (hJ i j b hb)).trans_eq ?_
    rw [Real.sqrt_mul hK.le]
  calc
    _≤C*Real.sqrt (κ/r)*‖G‖*(Real.sqrt K*Real.sqrt ((∫q,b q^2∂sphereVolume n)+(∫q,‖roundGradient b q‖^2∂sphereVolume n))):=
      mul_le_mul_of_nonneg_left hJ' (by positivity)
    _=_:=by ring


end YauGap.Rotation
