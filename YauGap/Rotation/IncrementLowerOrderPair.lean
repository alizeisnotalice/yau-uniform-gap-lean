module
public import YauGap.Rotation.IncrementLowerOrderPairAlgebra
public import YauGap.Limit.ActualCanonicalTensorGeometry
public import YauGap.Limit.ActualPoissonH1Geometry

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace BigOperators
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "B" => V→L[ℝ]V
local notation "ρ" => sphericalProbability V
set_option maxHeartbeats 2000000

theorem incrementRankTest_canonical_pair {M:Set V}{c:Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:Separation.GlobalSides (Separation.wall M) c)(hn:0<n)
    {f:V→ℝ}(hf:ContDiff ℝ ∞ f)(b:V→ℝ)(e v:V):
    let T:=actualCanonicalTensorN hM hc hn f hf
    (∫q:S,⟪T q,covariantCoordinates (incrementRankTest b e v q)⟫_ℝ∂ρ)=
      ∫q:S,b q*⟪actualTensorColumnCLM e (T q),v⟫_ℝ∂ρ:=by
  dsimp only
  apply incrementRankTest_integral_pair
  filter_upwards [actualCanonicalTensorN_geometry hM hc hn hf] with q hq
  exact ⟨hq.1,hq.2.1⟩

theorem incrementRankTest_H1_pair {M:Set V}{c:Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:Separation.GlobalSides (Separation.wall M) c)(hn:0<n)
    (A:graphClosure hM)(b:V→ℝ)(e v:V):
    let T:=actualPoissonH1TN hM hc hn A
    (∫q:S,⟪T q,covariantCoordinates (incrementRankTest b e v q)⟫_ℝ∂ρ)=
      ∫q:S,b q*⟪actualTensorColumnCLM e (T q),v⟫_ℝ∂ρ:=by
  dsimp only
  apply incrementRankTest_integral_pair
  filter_upwards [actualPoissonH1TN_geometry hM hc hn A] with q hq
  exact ⟨hq.1,hq.2.1⟩

/-- True localized rank-one scalar pairing, using actual physical
covariant tensor and fixed ambient Haar normalization. -/
theorem incrementRankTest_canonical_scale (n:ℕ)(hn:0<n):
    ∃ C:ℝ,0<C∧∀(M:Set (LocalAmbient n))(hM:Hypersurface M)(c:Separation.Round n→Bool)
      (hc:Separation.GlobalSides (Separation.wall M) c)(f:LocalAmbient n→ℝ)(hf:ContDiff ℝ ∞ f)
      (P:Set (LocalAmbient n)),MeasurableSet P→P⊆M→(∀ᵐ q∂surfaceMeasure M,q∉P→f q=0)→
      ∀ r κ : ℝ, 0 < r → r ≤ 1/8 → 0 ≤ κ →
      (∀q∈P,∀s,0<s→s≤6*r→surfaceMeasure M (ball q s)≤ENNReal.ofReal (κ*s^n))→
      ∀i j:Fin (n+2),∀b:LocalAmbient n→ℝ,ContDiff ℝ ∞ b→
      let T:=actualCanonicalTensorN hM hc hn f hf
      let G:=surfaceL2 hM f hf.continuous
      ‖∫q:RoundSphere n,b q*⟪actualTensorColumnCLM ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i) (T q),(EuclideanSpace.basisFun (Fin (n+2)) ℝ) j⟫_ℝ∂sphericalProbability (LocalAmbient n)‖≤
        (Measure.real (roundVolume n) univ)⁻¹*C*Real.sqrt (κ/r)*‖G‖*
          Real.sqrt ((∫q,b q^2∂sphereVolume n)+(∫q,‖roundGradient b q‖^2∂sphereVolume n)):=by
  obtain ⟨C,hC,hB⟩:=increment_poisson_tensor_scale n hn
  obtain ⟨K,hK,hJ⟩:=incrementRankTest_basis_H1 n
  refine ⟨C*Real.sqrt K,by positivity,?_⟩
  intro M hM c hc f hf P hP hPM hs r κ hr hrS hκ hGrowth i j b hb
  let H:=incrementRankTest b ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i) ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) j)
  have hH:=incrementRankTest_smooth hb ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i) ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) j)
  have hT:∀q,‖q‖=1→∀u,⟪q,H q u⟫_ℝ=0:=incrementRankTest_tangent b ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i) ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) j)
  have hWeak:=(hB M hM c hc f hf P hP hPM hs r κ hr hrS hκ hGrowth).2 H hH hT
  let T₀:=actualCanonicalPoissonT hM hc hn f hf
  let G:=surfaceL2 hM f hf.continuous
  let T:=actualCanonicalTensorN hM hc hn f hf
  have hEq:(∫q:RoundSphere n,b q*⟪actualTensorColumnCLM ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i) (T q),(EuclideanSpace.basisFun (Fin (n+2)) ℝ) j⟫_ℝ∂sphericalProbability (LocalAmbient n))=
      (Measure.real (roundVolume n) univ)⁻¹*(∫q,⟪T₀ q,covariantCoordinates (H q)⟫_ℝ∂sphereVolume n):=by
    rw [←incrementRankTest_canonical_pair hM hc hn hf b ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i) ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) j)]
    have hAE:∀ᵐ q:RoundSphere n ∂sphericalProbability (LocalAmbient n),T q=T₀ q:=normalizedVolumeL2_ae T₀
    calc
      _=∫q:RoundSphere n,⟪T₀ q,covariantCoordinates (H q)⟫_ℝ∂sphericalProbability (LocalAmbient n):=by
        apply integral_congr_ae
        filter_upwards [hAE] with q hq
        rw [hq]
      _=_:=integral_sphericalProbability_ambient_ae _ ((Lp.aestronglyMeasurable T₀).inner
        (covariantCoordinates_continuous.comp hH.continuous).aestronglyMeasurable)
  change ‖∫q:RoundSphere n,b q*⟪actualTensorColumnCLM ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i) (T q),(EuclideanSpace.basisFun (Fin (n+2)) ℝ) j⟫_ℝ∂sphericalProbability (LocalAmbient n)‖≤_
  rw [hEq,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (measureReal_nonneg))]
  have hW:0≤(Measure.real (roundVolume n) univ)⁻¹:=inv_nonneg.mpr measureReal_nonneg
  rw [show (Measure.real (roundVolume n) univ)⁻¹*(C*Real.sqrt K)*Real.sqrt (κ/r)*‖surfaceL2 hM f hf.continuous‖*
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
