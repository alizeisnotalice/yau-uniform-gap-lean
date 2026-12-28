module

public import YauGap.Rotation.ProjectorVariableActualC1Composition

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Normal YauGap.Separation YauGap.Regularity

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- True product jet approximation budget for a nonlinear smooth profile of
the actual harmonic multiplier and a C¹ test. The approximants retain the
literal trace g(f) and converge in the required local budget. -/
theorem projectorVariable_C1_harmonic_comp_approx_budget {M:Set V} (hM:Hypersurface M)
    {c:Round n→Bool} (hc:GlobalSides (wall M) c) {f:V→ℝ} {hf:ContDiff ℝ ∞ f}
    (A:ActualChamberExtension hM hc f hf) {W:V→V} (hW:ContDiff ℝ 1 W)
    {g:ℝ→ℝ} (hg:ContDiff ℝ ∞ g) {L L':ℝ≥0} (hL:LipschitzWith L g)
    (hL':LipschitzWith L' (deriv g)) (hDer:∀t,‖deriv g t‖≤(L:ℝ))
    {G:V→ℝ} (hG:Integrable G (sphereVolume n))
    (hMajor:∀ s,∀ᵐ q∂sideMeasure (region M c s),
      4*((g (A.chambers s q))^2*‖oneFormJetRep W q‖^2+
        ‖roundGradient (g∘A.chambers s) q‖^2*‖radialTangentField W q‖^2)≤G q)
    (u:ℕ→V→ℝ) (hu:∀j,ContDiff ℝ ∞ (u j)) :
    ∃ C₀≥0,∀j,
      ‖projectorVariable_C1JetL2 (fun q=>g (u j q)•W q) (((hg.comp (hu j)).of_le (by simp)).smul hW)‖^2≤
      (∫ q,G q∂sphereVolume n)+C₀*‖sideJetL2 (unitSphere n) (u j) (hu j)-gluedHarmonicSideJet hM hc f hf‖^2 := by
  let p:=gluedHarmonicSideJet hM hc f hf
  let Z j (q:V):=g (u j q)•W q
  have hZ j : ContDiff ℝ 1 (Z j):=((hg.comp (hu j)).of_le (by simp)).smul hW
  let E j:=sideJetL2 (unitSphere n) (u j) (hu j)-p
  obtain ⟨C,hC⟩:=(isCompact_sphere (0:V) 1).bddAbove_image
    (f:=fun q=>‖oneFormJetRep W q‖^2) ((projectorVariable_C1_jet_continuous hW).norm.pow 2)
  let K:=max 0 C
  have hK : 0≤K:=le_max_left _ _
  have hB q (hq:q∈unitSphere n):‖oneFormJetRep W q‖^2≤K:=(hC (mem_image_of_mem _ (show q∈sphere (0:V) 1 from (unitSphere_eq_sphere ▸ hq)))).trans (le_max_right _ _)
  have hB' q (hq:q∈unitSphere n):‖radialTangentField W q‖^2≤K:=by
    have h:=hB q hq
    rw [oneFormJetRep_norm_sq] at h
    exact le_trans (le_add_of_nonneg_right (tensorNormSquared_nonneg _)) h
  have hEInt j : Integrable (fun q=>‖E j q‖^2) (sphereVolume n):=by
    exact ((Lp.memLp (E j)).integrable_norm_pow (by decide)).mono_measure (le_of_eq (sideMeasure_unitSphere n).symm)
  have hEeq j : (∫ q,‖E j q‖^2∂sphereVolume n)=‖E j‖^2:=by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    have he : (∫ q,‖E j q‖^2∂sphereVolume n) = ∫ q,‖E j q‖^2∂sideMeasure (unitSphere n) :=
      congrArg (fun μ=>∫ q,‖E j q‖^2∂μ) (sideMeasure_unitSphere n).symm
    rw [he]
    apply integral_congr_ae
    exact Eventually.of_forall fun q=> (real_inner_self_eq_norm_sq _).symm
  obtain ⟨H₀,hH₀⟩:=(isCompact_unitSphere n).bddAbove_image
    (f:=fun q=>‖roundGradient (A.chambers false) q‖) ((continuous_roundGradient ((A.smooth false).of_le (by simp))).norm.continuousOn)
  obtain ⟨H₁,hH₁⟩:=(isCompact_unitSphere n).bddAbove_image
    (f:=fun q=>‖roundGradient (A.chambers true) q‖) ((continuous_roundGradient ((A.smooth true).of_le (by simp))).norm.continuousOn)
  let H:=max 0 (max H₀ H₁)
  have hH:0≤H:=le_max_left _ _
  have hAg(s:Bool) q (hq:q∈unitSphere n):‖roundGradient (A.chambers s) q‖≤H:=by
    cases s
    · exact (hH₀ (mem_image_of_mem _ hq)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hH₁ (mem_image_of_mem _ hq)).trans ((le_max_right _ _).trans (le_max_right _ _))
  let C₀:=4*K*((L:ℝ)^2+((L:ℝ)+(L':ℝ)*H)^2)
  have hC₀:0≤C₀:=by dsimp [C₀];positivity
  have hPt j : ∀ᵐ q∂sphereVolume n,‖oneFormJetRep (Z j) q‖^2≤G q+C₀*‖E j q‖^2 := by
    rw [sphereVolume_eq_sideMeasure_add hM hc,ae_add_measure_iff]
    have hOne(s:Bool) : ∀ᵐ q∂sideMeasure (region M c s),‖oneFormJetRep (Z j) q‖^2≤G q+C₀*‖E j q‖^2:=by
      let D:=region M c s
      have hMono : sideMeasure D≤sideMeasure (unitSphere n):=by rw [sideMeasure_unitSphere]; exact Measure.restrict_le_self
      have hSub:∀ᵐ q∂sideMeasure D,E j q=sideJetL2 (unitSphere n) (u j) (hu j) q-p q:=
        (Lp.coeFn_sub _ _).filter_mono (ae_mono hMono)
      have hU:∀ᵐ q∂sideMeasure D,sideJetL2 (unitSphere n) (u j) (hu j) q=roundJet (u j) q:=
        (sideJetL2_ae (D:=unitSphere n) (u j) (hu j)).filter_mono (ae_mono hMono)
      have hP:∀ᵐ q∂sideMeasure D,p q=glueSphereRegions M c (roundJet ∘ A.chambers) q:=
        (projectorVariable_gluedJet_actual hM hc A).filter_mono (ae_mono hMono)
      filter_upwards [hSub,hU,hP,hMajor s,ae_restrict_mem (hc.region_measurable hM s)] with q hSub hU hP hGq hq
      have hqS : q∈unitSphere n:=by
        rw [unitSphere_eq_sphere]
        exact (region_subset M c s hq).1
      have hq1:‖q‖=1:=hqS
      rw [hSub,hU,hP,eqOn_glueSphereRegions (roundJet ∘ A.chambers) s hq]
      change ‖oneFormJetRep (Z j) q‖^2≤G q+C₀*‖roundJet (u j) q-roundJet (A.chambers s) q‖^2
      obtain ⟨h0,h1⟩:=projectorVariable_composition_slot_comparison (hu j) (A.smooth s) hg hL hL' hDer hH (hAg s q hqS)
      have h0':=mul_le_mul_of_nonneg_right h0 (sq_nonneg ‖oneFormJetRep W q‖)
      have h1':=mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖radialTangentField W q‖)
      have h0K:=mul_le_mul_of_nonneg_left (hB q hqS) (mul_nonneg (sq_nonneg (L:ℝ)) (sq_nonneg ‖roundJet (u j) q-roundJet (A.chambers s) q‖))
      have h1K:=mul_le_mul_of_nonneg_left (hB' q hqS) (mul_nonneg (sq_nonneg ((L:ℝ)+(L':ℝ)*H)) (sq_nonneg ‖roundJet (u j) q-roundJet (A.chambers s) q‖))
      have hprod:=projectorVariable_C1_product_raw (hg.comp (hu j)) hW hq1
      change ‖oneFormJetRep (Z j) q‖^2≤_ at hprod
      simp only [Function.comp_apply] at hprod
      dsimp [C₀]
      exact hprod.trans (by nlinarith only [h0',h1',h0K,h1K,hGq])
    exact ⟨hOne false,hOne true⟩
  have hNorm j : ‖projectorVariable_C1JetL2 (Z j) (hZ j)‖^2≤(∫ q,G q∂sphereVolume n)+C₀*‖E j‖^2 := by
    rw [projectorVariable_C1_jet_norm_sq,←hEeq,←integral_const_mul,←integral_add hG ((hEInt j).const_mul _)]
    exact integral_mono_ae ((projectorVariable_C1_jet_memLp (hZ j)).integrable_norm_pow (by decide))
      (hG.add ((hEInt j).const_mul _)) (hPt j)
  exact ⟨C₀,hC₀,hNorm⟩

end YauGap.Rotation
