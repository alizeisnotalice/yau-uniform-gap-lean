module
public import YauGap.Rotation.ContactMetricTest

/-! Variable-coefficient distributional receiver. The negative singular
part of a distance Hessian cannot disappear: all finite difference
weights are nonnegative, and the divergence drift is canceled exactly. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Function YauGap Geometry Matrix
open scoped Topology ContDiff BigOperators InnerProductSpace NNReal Matrix
namespace YauGap.Rotation
variable {n:ℕ} {O:Set (E n)} {A:E n→Matrix (Fin n) (Fin n) ℝ}
  {μ:Measure (E n)} [μ.IsAddHaarMeasure] {u ψ:E n→ℝ} {K:ℝ≥0}

def metricFlux (A:E n→Matrix (Fin n) (Fin n) ℝ) (ψ u:E n→ℝ) (x:E n) : ℝ :=
  ∑ j,coordD u x j*(∑ i,coordD ψ x i*A x i j)

def metricDriftPairing (A:E n→Matrix (Fin n) (Fin n) ℝ) (ψ u:E n→ℝ) (x:E n) : ℝ :=
  ∑ j,coordD u x j*(ψ x*∑ i,coordD (fun y=>A y i j) x i)

theorem coordD_smooth {f:E n→ℝ} {x:E n} (hf:ContDiffAt ℝ ∞ f x) (i:Fin n) :
    ContDiffAt ℝ ∞ (fun y=>coordD f y i) x :=
  (ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)).contDiff.contDiffAt.comp
    _ (hf.fderiv_right (by simp))

theorem metricFlux_integrable (hO:IsOpen O)
    (hA:∀ x∈O,∀ i j,ContDiffAt ℝ ∞ (fun y=>A y i j) x)
    (hψ:ContDiff ℝ ∞ ψ) (hs:tsupport ψ⊆O) (hc:HasCompactSupport ψ)
    (hu:LipschitzWith K u) : Integrable (metricFlux A ψ u) μ := by
  unfold metricFlux
  apply integrable_finsetSum
  intro j _
  apply lipschitz_fderiv_mul_integrable hu _ (coordinateVector j)
  apply integrable_finsetSum
  intro i _
  apply Continuous.integrable_of_hasCompactSupport
  · exact (compactTest_mul_smooth hO
      ((ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)).contDiff.comp (hψ.fderiv_right (by simp)))
      ((tsupport_fderiv_apply_subset ℝ (coordinateVector i)).trans hs) (fun x hx=>hA x hx i j)).continuous
  · exact (hc.fderiv_apply ℝ (coordinateVector i)).mul_right

theorem metricDriftPairing_integrable (hO:IsOpen O)
    (hA:∀ x∈O,∀ i j,ContDiffAt ℝ ∞ (fun y=>A y i j) x)
    (hψ:ContDiff ℝ ∞ ψ) (hs:tsupport ψ⊆O) (hc:HasCompactSupport ψ)
    (hu:LipschitzWith K u) : Integrable (metricDriftPairing A ψ u) μ := by
  unfold metricDriftPairing
  apply integrable_finsetSum
  intro j _
  apply lipschitz_fderiv_mul_integrable hu _ (coordinateVector j)
  apply Continuous.integrable_of_hasCompactSupport
  · apply (compactTest_mul_smooth hO hψ hs _).continuous
    intro x hx
    exact ContDiffAt.sum fun i _=>coordD_smooth (hA x hx i j) i
  · exact hc.mul_right

/-- For a fixed compact supported test, all local metric directions are
genuine constant coordinate vectors. The right hand side can include
quadratic first-order information from simultaneous smooth touching
supports. -/
theorem weakMetricContactReceiver (hO:IsOpen O)
    (hA:∀ x∈O,∀ i j,ContDiffAt ℝ ∞ (fun y=>A y i j) x)
    (hψ:ContDiff ℝ ∞ ψ) (hs:tsupport ψ⊆O) (hc:HasCompactSupport ψ)
    (hψ0:∀ x,0≤ψ x) (hu:LipschitzWith K u)
    (X:Matrix (Fin n) (Fin n) ℝ) (hX:IsUnit X.det)
    (hSym:∀ x∈tsupport ψ,(A x)ᵀ=A x)
    {δ:ℝ} (hδ:0≤δ)
    (hNear:∀ x∈tsupport ψ,(∀ i,(n:ℝ)*δ≤normalMetric X (A x) i i) ∧
      (∀ i j,i≠j→|normalMetric X (A x) i j|≤δ))
    {B:ℝ} (hUpper:∀ k:ℕ,∀ x∈tsupport ψ,∀ i,
      centralDiff u (contactStep k) (metricDirections X i) x≤B)
    {b:E n→ℝ} (hb:Integrable (fun x=>ψ x*b x) μ)
    (hTouch:∀ x∈tsupport ψ,DifferentiableAt ℝ u x →
      ∃ F:E n→ℝ,ContDiffAt ℝ 2 F x ∧ F x=u x ∧
        (∀ᶠ y in 𝓝 x,u y≤F y) ∧
        (∑ i,∑ j,A x i j*localSecond F x (coordinateVector i) (coordinateVector j)) +
           (∑ j,coordD u x j*∑ i,coordD (fun y=>A y i j) x i) ≤ b x) :
    -(∫ x,metricFlux A ψ u x ∂μ)≤∫ x,ψ x*b x ∂μ := by
  let v:=metricDirections X
  let φ:=metricTest X δ A ψ
  let g (x:E n):ℝ:=ψ x*b x-metricDriftPairing A ψ u x
  let BB (x:E n):ℝ:=∑ i,φ i x*B
  have hφ:∀ i,ContDiff ℝ ∞ (φ i):=fun i=>metricTest_smooth hO hA hψ hs X δ i
  have hφc:∀ i,HasCompactSupport (φ i):=fun i=>metricTest_compact hc X δ i
  have hφ0:∀ i x,0≤φ i x:=fun i x=>metricTest_nonneg hψ0 X hδ hNear i x
  have hDrift:=metricDriftPairing_integrable (μ:=μ) hO hA hψ hs hc hu
  have hFlux:=metricFlux_integrable (μ:=μ) hO hA hψ hs hc hu
  have hg:Integrable g μ:=hb.sub hDrift
  have hBB:Integrable BB μ:=by
    apply integrable_finsetSum
    intro i _
    exact ((hφ i).continuous.integrable_of_hasCompactSupport (hφc i)).mul_const B
  have hup : ∀ k,∀ᵐ x ∂μ,weightedCentralDiff u v φ (contactStep k) x≤BB x := by
    intro k
    filter_upwards with x
    by_cases hx:x∈tsupport ψ
    · exact Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hUpper k x hx i) (hφ0 i x)
    · have h0:ψ x=0:=notMem_support.mp fun h=>hx (subset_tsupport _ h)
      simp [weightedCentralDiff,BB,φ,metricTest,h0]
  have htouch : ∀ᵐ x ∂μ, ((∀ i,φ i x=0) ∧ 0≤g x) ∨
      ∃ F:E n→ℝ,ContDiff ℝ 2 F ∧ F x=u x ∧
        (∀ᶠ y in 𝓝 x,u y≤F y) ∧
        ∑ i,φ i x*iteratedFDeriv ℝ 2 F x ![v i,v i]≤g x := by
    filter_upwards [hu.ae_differentiableAt (μ:=μ)] with x hdu
    by_cases hx:x∈tsupport ψ
    · right
      obtain ⟨F,hF,he,hsup,hL⟩:=hTouch x hx hdu
      obtain ⟨G,hG,hGe,hGsup,hGeD,hGeDD⟩:=local_upper_support_global hF he hsup
      refine ⟨G,hG,hGe,hGsup,?_⟩
      simp_rw [hGeDD]
      rw [metricTest_hessian X hX hSym δ x]
      have hLe:=mul_le_mul_of_nonneg_left hL (hψ0 x)
      unfold g metricDriftPairing
      have heq:(∑ j,coordD u x j*(ψ x*∑ i,coordD (fun y=>A y i j) x i))=
          ψ x*(∑ j,coordD u x j*∑ i,coordD (fun y=>A y i j) x i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [heq]
      linarith only [hLe]
    · left
      have h0:ψ x=0:=notMem_support.mp fun h=>hx (subset_tsupport _ h)
      simp [φ,metricTest,g,metricDriftPairing,h0]
  have H:=weightedDistribution_of_touching_or_zero (μ:=μ) hu.continuous hg hBB
      hφ hφc hφ0 v hup htouch
  rw [weightedHessian_weak_pairing hu v φ hφ hφc] at H
  have hp:(fun x=>∑ k,fderiv ℝ (φ k) x (v k)*fderiv ℝ u x (v k))=
      fun x=>metricFlux A ψ u x+metricDriftPairing A ψ u x := by
    funext x
    exact metricTest_pairing_pointwise hO hA hψ hs X hX hSym δ x
  rw [hp,integral_add hFlux hDrift] at H
  change -( (∫ x,metricFlux A ψ u x ∂μ)+(∫ x,metricDriftPairing A ψ u x ∂μ))≤
      ∫ x,ψ x*b x-metricDriftPairing A ψ u x ∂μ at H
  rw [integral_sub hb hDrift] at H
  linarith only [H]

end YauGap.Rotation
