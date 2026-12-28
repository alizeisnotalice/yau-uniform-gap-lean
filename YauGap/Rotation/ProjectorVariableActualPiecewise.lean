module

public import YauGap.Rotation.ProjectorVariableActualProduct
public import YauGap.Geometry.ReillyNormalInverse
public import YauGap.Limit.PhysicalNormalData

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Separation YauGap.Regularity

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The full weak jet, not only its scalar representative, is the actual
piecewise smooth jet almost everywhere in spherical volume. -/
theorem projectorVariable_gluedJet_actual {M:Set V} (hM:Hypersurface M)
    {c:Round n→Bool} (hc:GlobalSides (wall M) c) {f:V→ℝ} {hf:ContDiff ℝ ∞ f}
    (A:ActualChamberExtension hM hc f hf) :
    (gluedHarmonicSideJet hM hc f hf : V→Jet (n+2))=ᵐ[sideMeasure (unitSphere n)]
      glueSphereRegions M c (roundJet ∘ A.chambers) := by
  have hSide (s:Bool) :
      (gluedHarmonicSideJet hM hc f hf : V→Jet (n+2))=ᵐ[sideMeasure (region M c s)]
        glueSphereRegions M c (roundJet ∘ A.chambers) := by
    have he := (harmonicSideJet_eq_sideJetL2_of_ae_valueSlot hM hc s hf (A.smooth s) (A.rep s)).1
    filter_upwards [gluedHarmonicSideJet_ae hM hc s f hf,
      sideJetL2_ae (D:=region M c s) (A.chambers s) (A.smooth s),
      ae_restrict_mem (hc.region_measurable hM s)] with q hq hA hs
    rw [hq,he,hA,eqOn_glueSphereRegions (roundJet ∘ A.chambers) s hs]
    rfl
  have hAll : (gluedHarmonicSideJet hM hc f hf : V→Jet (n+2))=ᵐ[sideMeasure (region M c false)+sideMeasure (region M c true)]
      glueSphereRegions M c (roundJet ∘ A.chambers) := ae_add_measure_iff.mpr ⟨hSide false,hSide true⟩
  exact hAll.filter_mono (ae_mono (le_of_eq ((sideMeasure_unitSphere n).trans (sphereVolume_eq_sideMeasure_add hM hc))))

theorem projectorVariable_jet_product_raw {a:V→ℝ} {W:V→V}
    (ha:ContDiff ℝ ∞ a) (hW:ContDiff ℝ ∞ W) {q:V} (hq:‖q‖=1) :
    ‖oneFormJetRep (fun y=>a y•W y) q‖^2≤
      2*a q^2*‖oneFormJetRep W q‖^2+
      2*‖roundGradient a q‖^2*‖radialTangentField W q‖^2 := by
  rw [oneFormJetRep_norm_sq,oneFormJetRep_norm_sq,radialTangentField_smul]
  change ‖radialExtension a q•radialTangentField W q‖^2+_≤_
  rw [radialExtension,Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one hq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hD:=covariantEnergy_smul_le_roundGradient hq
    (ha.differentiable (by simp) q) (hW.contDiffAt.of_le (by simp))
  have h:=add_le_add_right hD (a q^2*‖radialTangentField W q‖^2)
  nlinarith only [h,mul_nonneg (sq_nonneg (a q)) (sq_nonneg ‖radialTangentField W q‖)]

theorem projectorVariable_roundJet_slot_comparison {a b:V→ℝ} (q:V) :
    a q^2≤2*(b q)^2+2*‖roundJet a q-roundJet b q‖^2 ∧
    ‖roundGradient a q‖^2≤2*‖roundGradient b q‖^2+2*‖roundJet a q-roundJet b q‖^2 := by
  have hF : ‖a q-b q‖≤‖roundJet a q-roundJet b q‖:=
    WithLp.norm_fst_le (p:=2) ℝ (roundJet a q-roundJet b q)
  have hS : ‖roundGradient a q-roundGradient b q‖≤‖roundJet a q-roundJet b q‖:=
    WithLp.norm_snd_le (p:=2) ℝ (roundJet a q-roundJet b q)
  have hf:=norm_le_norm_sub_add (a q) (b q)
  have hg:=norm_le_norm_sub_add (roundGradient a q) (roundGradient b q)
  rw [Real.norm_eq_abs (a q),Real.norm_eq_abs (b q)] at hf
  constructor
  · have h:=pow_le_pow_left₀ (abs_nonneg _) (hf.trans (add_le_add_left hF _)) 2
    rw [sq_abs] at h
    nlinarith only [h,sq_nonneg (|b q|-‖roundJet a q-roundJet b q‖),sq_abs (b q)]
  · have h:=pow_le_pow_left₀ (norm_nonneg _) (hg.trans (add_le_add_left hS _)) 2
    nlinarith only [h,sq_nonneg (‖roundGradient b q‖-‖roundJet a q-roundJet b q‖)]

/-- Exact-trace smooth approximation extends the established physical dual
estimate to the genuine harmonic multiplier V times a smooth field W. The
right-hand budget is the real chamber value and round gradient, controlled
by an integrable volume majorant. No surface-a.e. inference from volume-a.e. -/
theorem projectorVariable_dual_harmonic_product {M:Set V} (hM:Hypersurface M)
    {c:Round n→Bool} (hc:GlobalSides (wall M) c) {f:V→ℝ} {hf:ContDiff ℝ ∞ f}
    (A:ActualChamberExtension hM hc f hf) {W:V→V} (hW:ContDiff ℝ ∞ W)
    (μ:Measure V) (hμ:∀ᵐ q∂μ,q∈M) {g:V→ℝ} (hg:Integrable g (sphereVolume n))
    {δ:ℝ} (hδ:0≤δ)
    (hDual:∀Y (hY:ContDiff ℝ ∞ Y), |∫ q,⟪surfaceGradient M f q,radialTangentField Y q⟫_ℝ∂μ|
      ≤δ*‖oneFormJetL2 Y hY‖)
    (hMajor:∀ s,∀ᵐ q∂sideMeasure (region M c s),
      4*((A.chambers s q)^2*‖oneFormJetRep W q‖^2+
        ‖roundGradient (A.chambers s) q‖^2*‖radialTangentField W q‖^2)≤g q) :
    |∫ q,f q*⟪surfaceGradient M f q,radialTangentField W q⟫_ℝ∂μ|
      ≤δ*Real.sqrt (∫ q,g q∂sphereVolume n) := by
  obtain ⟨u,hu,hTrace,hLim⟩:=exists_gluedHarmonicSideJet_approximants hM hc f hf
  let p:=gluedHarmonicSideJet hM hc f hf
  let Z j (q:V):=u j q•W q
  have hZ j : ContDiff ℝ ∞ (Z j):=(hu j).smul hW
  let E j:=sideJetL2 (unitSphere n) (u j) (hu j)-p
  change Tendsto (fun j=>sideJetL2 (unitSphere n) (u j) (hu j)) atTop (𝓝 p) at hLim
  have hE:Tendsto E atTop (𝓝 0):=by simpa only [E,sub_self] using hLim.sub_const p
  obtain ⟨C,hC⟩:=(isCompact_sphere (0:V) 1).bddAbove_image
    (f:=fun q=>‖oneFormJetRep W q‖^2) ((continuousOn_oneFormJetRep hW).norm.pow 2)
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
  have hPt j : ∀ᵐ q∂sphereVolume n,‖oneFormJetRep (Z j) q‖^2≤g q+8*K*‖E j q‖^2 := by
    rw [sphereVolume_eq_sideMeasure_add hM hc,ae_add_measure_iff]
    have hOne(s:Bool) : ∀ᵐ q∂sideMeasure (region M c s),‖oneFormJetRep (Z j) q‖^2≤g q+8*K*‖E j q‖^2:=by
      let D:=region M c s
      have hMono : sideMeasure D≤sideMeasure (unitSphere n):=by rw [sideMeasure_unitSphere]; exact Measure.restrict_le_self
      have hSub:∀ᵐ q∂sideMeasure D,E j q=sideJetL2 (unitSphere n) (u j) (hu j) q-p q:=
        (Lp.coeFn_sub _ _).filter_mono (ae_mono hMono)
      have hU:∀ᵐ q∂sideMeasure D,sideJetL2 (unitSphere n) (u j) (hu j) q=roundJet (u j) q:=
        (sideJetL2_ae (D:=unitSphere n) (u j) (hu j)).filter_mono (ae_mono hMono)
      have hP:∀ᵐ q∂sideMeasure D,p q=glueSphereRegions M c (roundJet ∘ A.chambers) q:=
        (projectorVariable_gluedJet_actual hM hc A).filter_mono (ae_mono hMono)
      filter_upwards [hSub,hU,hP,hMajor s,ae_restrict_mem (hc.region_measurable hM s)] with q hSub hU hP hgq hq
      have hqS : q∈unitSphere n:=by
        rw [unitSphere_eq_sphere]
        exact (region_subset M c s hq).1
      have hq1:‖q‖=1:=hqS
      rw [hSub,hU,hP,eqOn_glueSphereRegions (roundJet ∘ A.chambers) s hq]
      change ‖oneFormJetRep (Z j) q‖^2≤g q+8*K*‖roundJet (u j) q-roundJet (A.chambers s) q‖^2
      obtain ⟨h0,h1⟩:=projectorVariable_roundJet_slot_comparison (a:=u j) (b:=A.chambers s) q
      have h0':=mul_le_mul_of_nonneg_right h0 (sq_nonneg ‖oneFormJetRep W q‖)
      have h1':=mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖radialTangentField W q‖)
      have h0K:=mul_le_mul_of_nonneg_left (hB q hqS) (sq_nonneg ‖roundJet (u j) q-roundJet (A.chambers s) q‖)
      have h1K:=mul_le_mul_of_nonneg_left (hB' q hqS) (sq_nonneg ‖roundJet (u j) q-roundJet (A.chambers s) q‖)
      have hprod:=projectorVariable_jet_product_raw (hu j) hW hq1
      exact hprod.trans (by nlinarith only [h0',h1',h0K,h1K,hgq])
    exact ⟨hOne false,hOne true⟩
  have hNorm j : ‖oneFormJetL2 (Z j) (hZ j)‖^2≤(∫ q,g q∂sphereVolume n)+8*K*‖E j‖^2 := by
    rw [projectorVariable_jet_norm_sq,←hEeq,←integral_const_mul,←integral_add hg ((hEInt j).const_mul _)]
    exact integral_mono_ae ((memLp_oneFormJetRep (hZ j)).integrable_norm_pow (by decide))
      (hg.add ((hEInt j).const_mul _)) (hPt j)
  have hPair (j:ℕ) : |∫ q,f q*⟪surfaceGradient M f q,radialTangentField W q⟫_ℝ∂μ|
      ≤δ*Real.sqrt ((∫ q,g q∂sphereVolume n)+8*K*‖E j‖^2) := by
    have h:=hDual (Z j) (hZ j)
    have hEq:(∫ q,⟪surfaceGradient M f q,radialTangentField (Z j) q⟫_ℝ∂μ)=
      ∫ q,f q*⟪surfaceGradient M f q,radialTangentField W q⟫_ℝ∂μ:=by
      apply integral_congr_ae
      filter_upwards [hμ] with q hq
      rw [radialTangentField_smul]
      change ⟪surfaceGradient M f q,radialExtension (u j) q•radialTangentField W q⟫_ℝ=_
      have hq1:‖q‖=1:=hM.2.2.1 q hq
      rw [radialExtension,Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one hq1,
        hTrace j hq,real_inner_smul_right]
    rw [hEq] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((le_of_eq (Real.sqrt_sq (norm_nonneg _)).symm).trans
      (Real.sqrt_le_sqrt (hNorm j))) hδ)
  have hT:Tendsto (fun j=>δ*Real.sqrt ((∫ q,g q∂sphereVolume n)+8*K*‖E j‖^2)) atTop
      (𝓝 (δ*Real.sqrt (∫ q,g q∂sphereVolume n))):=by
    simpa only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] using
      ((tendsto_const_nhds.add ((hE.norm.pow 2).const_mul (8*K))).sqrt.const_mul δ)
  exact ge_of_tendsto hT (Eventually.of_forall hPair)

end YauGap.Rotation
