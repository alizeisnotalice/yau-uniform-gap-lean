module

public import YauGap.Rotation.ProjectorVariableActualC1CompBudget

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Normal YauGap.Separation YauGap.Regularity

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Genuine finite-overlap C¹ tests multiplied by varying smooth profiles of
the same actual harmonic extension. One common exact-trace approximating
sequence is used for every active test, so no independent trace selection or
unverified multiplier closure is assumed. -/
theorem projectorVariable_C1_harmonic_comp_finite {M:Set V} (hM:Hypersurface M)
    {c:Round n → Bool} (hc:GlobalSides (wall M) c) {f:V → ℝ} {hf:ContDiff ℝ ∞ f}
    (A:ActualChamberExtension hM hc f hf) {κ d:ℝ} (hd:0≤d)
    (hDual:∀Y (hY:ContDiff ℝ 1 Y),|∫ q,⟪surfaceGradient M f q,radialTangentField Y q⟫_ℝ
      ∂(ENNReal.ofReal κ•surfaceMeasure M)|≤d*‖projectorVariable_C1JetL2 Y hY‖)
    {ι:Type*} (I:Finset ι) (W:ι → V → V) (g:ι → ℝ → ℝ)
    (hW:∀k,ContDiff ℝ 1 (W k)) (hg:∀k,ContDiff ℝ ∞ (g k))
    (L L':ι → ℝ≥0) (hL:∀k,LipschitzWith (L k) (g k)) (hL':∀k,LipschitzWith (L' k) (deriv (g k)))
    (hDer:∀k t,‖deriv (g k) t‖≤(L k:ℝ))
    (S:ι → Set V) (N:ℕ) (hSupp:∀k∈I,tsupport (W k)⊆S k)
    (hOverlap:∀q∈unitSphere n,(I.filter fun k=>q∈S k).card≤N)
    (G:ι → V → ℝ) (hG:∀k,Integrable (G k) (sphereVolume n))
    (hMajor:∀k s,∀ᵐ q∂sideMeasure (region M c s),
      4*((g k (A.chambers s q))^2*‖oneFormJetRep (W k) q‖^2+
        ‖roundGradient (g k∘A.chambers s) q‖^2*‖radialTangentField (W k) q‖^2)≤G k q)
    {K:ℝ} (hK:0≤K) (hBound:∀k∈I,(∫ q,G k q∂sphereVolume n)≤K) :
    ∑ k∈I,(∫ q,g k (f q)*⟪surfaceGradient M f q,radialTangentField (W k) q⟫_ℝ
      ∂(ENNReal.ofReal κ•surfaceMeasure M))^2≤d^2*(N:ℝ)*K := by
  obtain ⟨u,hu,hTrace,hLim⟩:=exists_gluedHarmonicSideJet_approximants hM hc f hf
  let p:=gluedHarmonicSideJet hM hc f hf
  let E j:=sideJetL2 (unitSphere n) (u j) (hu j)-p
  change Tendsto (fun j=>sideJetL2 (unitSphere n) (u j) (hu j)) atTop (𝓝 p) at hLim
  have hE:Tendsto E atTop (𝓝 0):=by simpa only [E,sub_self] using hLim.sub_const p
  choose C hC hBudget using fun k=>projectorVariable_C1_harmonic_comp_approx_budget hM hc A (hW k) (hg k)
    (hL k) (hL' k) (hDer k) (hG k) (hMajor k) u hu
  let C₀:=∑ k∈I,C k
  have hC₀:0≤C₀:=Finset.sum_nonneg fun k _=>hC k
  let Z j k (q:V):=g k (u j q)•W k q
  have hZ j k:ContDiff ℝ 1 (Z j k):=((hg k |>.comp (hu j)).of_le (by simp)).smul (hW k)
  have hZS j k (hk:k∈I):tsupport (Z j k)⊆S k:=projectorVariable_product_support.trans (hSupp k hk)
  have hB j k (hk:k∈I):‖projectorVariable_C1JetL2 (Z j k) (hZ j k)‖^2≤K+C₀*‖E j‖^2:=by
    exact (hBudget k j).trans (add_le_add (hBound k hk) (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun l _=>hC l) hk) (sq_nonneg _)))
  let μ:=ENNReal.ofReal κ•surfaceMeasure M
  have hμ:∀ᵐ q∂μ,q∈M:=Measure.ae_smul_measure (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) _
  have hPair j k : (∫ q,⟪surfaceGradient M f q,radialTangentField (Z j k) q⟫_ℝ∂μ)=
      ∫ q,g k (f q)*⟪surfaceGradient M f q,radialTangentField (W k) q⟫_ℝ∂μ := by
    apply integral_congr_ae
    filter_upwards [hμ] with q hq
    simp only [Z,radialTangentField_smul]
    change ⟪surfaceGradient M f q,radialExtension (g k∘u j) q•radialTangentField (W k) q⟫_ℝ=_
    rw [radialExtension,Function.comp_apply,Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one (hM.2.2.1 q hq),
      hTrace j hq,real_inner_smul_right]
  have hFinal j := projectorVariable_C1_finite_duality hM hd hf hDual I (Z j) (hZ j) S N
    (hZS j) hOverlap (show 0≤K+C₀*‖E j‖^2 by positivity) (hB j)
  have hFinal' j : ∑ k∈I,(∫ q,g k (f q)*⟪surfaceGradient M f q,radialTangentField (W k) q⟫_ℝ∂μ)^2
      ≤d^2*(N:ℝ)*(K+C₀*‖E j‖^2):=by
    have hh:=hFinal j
    change (∑ k∈I,(∫ q,⟪surfaceGradient M f q,radialTangentField (Z j k) q⟫_ℝ∂μ)^2)≤_ at hh
    simpa only [hPair j] using hh
  have hT:Tendsto (fun j=>d^2*(N:ℝ)*(K+C₀*‖E j‖^2)) atTop (𝓝 (d^2*(N:ℝ)*K)):=by
    simpa only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] using
      ((tendsto_const_nhds.add ((hE.norm.pow 2).const_mul C₀)).const_mul (d^2*(N:ℝ)))
  exact ge_of_tendsto hT (Eventually.of_forall hFinal')

/-- The actual selected same-charge sequence version used by the profile
argument, with true current harmonic multiplier and finite varying tests.
The geometric majorant carries the actual volume norm, not a pairing bound. -/
theorem selected_projectorVariable_C1_harmonic_comp_finite {M:ℕ → Set V} {hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM) (hn:0<n)
    {ι:Type*} (I:ℕ → Finset ι) (W:ℕ → ι → V → V) (g:ℕ → ι → ℝ → ℝ)
    (hW:∀i k,ContDiff ℝ 1 (W i k)) (hg:∀i k,ContDiff ℝ ∞ (g i k))
    (L L':ℕ → ι → ℝ≥0) (hL:∀i k,LipschitzWith (L i k) (g i k))
    (hL':∀i k,LipschitzWith (L' i k) (deriv (g i k))) (hDer:∀i k t,‖deriv (g i k) t‖≤(L i k:ℝ))
    (S:ℕ → ι → Set V) (N:ℕ) (hSupp:∀i k,k∈I i → tsupport (W i k)⊆S i k)
    (hOverlap:∀i q,q∈unitSphere n → ((I i).filter fun k=>q∈S i k).card≤N)
    (G:ℕ → ι → V → ℝ) (hG:∀i k,Integrable (G i k) (sphereVolume n))
    {K:ℝ} (hK:0≤K) (hBound:∀i k,k∈I i → (∫ q,G i k q∂sphereVolume n)≤K) :
    let Q:=P.filtered hn
    (∀i k s,∀ᵐ q∂sideMeasure (region (Q.M i) (Q.c i) s),
      4*((g i k ((Q.B i).chambers s q))^2*‖oneFormJetRep (W i k) q‖^2+
        ‖roundGradient (g i k∘(Q.B i).chambers s) q‖^2*‖radialTangentField (W i k) q‖^2)≤G i k q) → 
    Tendsto (fun i=>(∑ k∈I i,(∫ q,g i k (Q.f i q)*⟪surfaceGradient (Q.M i) (Q.f i) q,
      radialTangentField (W i k) q⟫_ℝ∂Q.area i)^2)/P.σ i) atTop (𝓝 0) := by
  intro Q hMajor
  obtain ⟨e,he0,he,hDual⟩:=selected_projectorVariable_C1_dual_small P hn
  apply squeeze_zero (fun i=>div_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (P.hσ i).le)
    (g:=fun i=>(e i)^2*(N:ℝ)*K) ?_
    (by simpa only [zero_pow (by decide : (2:ℕ)≠0),zero_mul] using ((he.pow 2).mul_const (N:ℝ)).mul_const K)
  intro i
  have hh:=projectorVariable_C1_harmonic_comp_finite (Q.hM i) (Q.hc i) (Q.B i) (κ:=P.κ i)
    (d:=Real.sqrt (P.σ i)*e i) (mul_nonneg (Real.sqrt_nonneg _) (he0 i)) (hDual i)
    (I i) (W i) (g i) (hW i) (hg i) (L i) (L' i) (hL i) (hL' i) (hDer i)
    (S i) N (hSupp i) (hOverlap i) (G i) (hG i) (hMajor i) hK (hBound i)
  rw [mul_pow,Real.sq_sqrt (P.hσ i).le] at hh
  apply (div_le_iff₀ (P.hσ i)).2
  exact hh.trans_eq (by ring)

end YauGap.Rotation
