module

public import YauGap.Rotation.ProjectorVariableActualC1Jet

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Physical one-form jet of a merely C¹ ambient field. -/
def projectorVariable_C1JetL2 (Y:V → V) (hY:ContDiff ℝ 1 Y):OneFormJetL2 n:=
  (projectorVariable_C1_jet_memLp hY).toLp (oneFormJetRep Y)

theorem projectorVariable_C1JetL2_ae (Y:V → V) (hY:ContDiff ℝ 1 Y):
    (projectorVariable_C1JetL2 Y hY:V → OneFormJet n)=ᵐ[sphereVolume n] oneFormJetRep Y:=
  (projectorVariable_C1_jet_memLp hY).coeFn_toLp

theorem projectorVariable_C1JetL2_norm (Y:V → V) (hY:ContDiff ℝ 1 Y):
    ‖projectorVariable_C1JetL2 Y hY‖^2=
      ∫ q,‖radialTangentField Y q‖^2+covariantEnergy Y q∂sphereVolume n:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [projectorVariable_C1JetL2_ae Y hY] with q hq
  rw [hq,real_inner_self_eq_norm_sq,oneFormJetRep_norm_sq]

/-- Uniform C¹ approximation on the sphere gives strong convergence of
the actual one-form jets, keeping the full covariant tensor derivative. -/
theorem projectorVariable_C1JetL2_error {Y Z:V → V} (hY:ContDiff ℝ 1 Y) (hZ:ContDiff ℝ ∞ Z)
    {ε:ℝ} (hε:0≤ε)
    (hV:∀q∈unitSphere n,‖Z q-Y q‖≤ε)
    (hD:∀q∈unitSphere n,‖fderiv ℝ Z q-fderiv ℝ Y q‖≤ε) :
    ‖oneFormJetL2 Z hZ-projectorVariable_C1JetL2 Y hY‖≤
      ε*Real.sqrt ((4+(n+2:ℝ)^2*36)*(sphereVolume n).real univ) := by
  let L:=oneFormJetL2 Z hZ-projectorVariable_C1JetL2 Y hY
  let C:=4+(n+2:ℝ)^2*36
  letI:IsFiniteMeasure (sphereVolume n):=finite_sphereVolume n
  have hC:0≤C:=by dsimp [C];positivity
  have hBound:‖L‖^2≤C*ε^2*(sphereVolume n).real univ:=by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    calc
      _≤∫ _ :V,C*ε^2∂sphereVolume n:=by
        apply integral_mono_ae ((show MemLp (fun q=>L q) 2 (sphereVolume n) from Lp.memLp L).integrable_norm_pow (by decide) |>.congr (Eventually.of_forall fun q=>(real_inner_self_eq_norm_sq (L q)).symm)) (integrable_const _)
        filter_upwards [Lp.coeFn_sub (oneFormJetL2 Z hZ) (projectorVariable_C1JetL2 Y hY),
          oneFormJetL2_ae hZ,projectorVariable_C1JetL2_ae Y hY,
          ae_restrict_mem (μ:=(μHE[n+1]:Measure V)) (isCompact_unitSphere n).measurableSet] with q hL h1 h2 hq
        change L q=_ at hL
        rw [hL,Pi.sub_apply,h1,h2,real_inner_self_eq_norm_sq,←projectorVariable_C1_jet_sub (hZ.of_le (by simp)) hY (show ‖q‖=1 from hq)]
        have h:=projectorVariable_C1_jet_bound ((hZ.of_le (by simp : (1:ℕ∞ω)≤(∞:ℕ∞ω))).sub hY) (show ‖q‖=1 from hq)
        rw [show fderiv ℝ (fun x=>Z x-Y x) q=fderiv ℝ Z q-fderiv ℝ Y q from
          ((hZ.differentiable (by simp) q).hasFDerivAt.sub (hY.differentiable_one q).hasFDerivAt).fderiv] at h
        refine h.trans ?_
        have h0:=pow_le_pow_left₀ (norm_nonneg _) (hV q hq) 2
        have h1:=pow_le_pow_left₀ (show 0≤4*‖fderiv ℝ Z q-fderiv ℝ Y q‖+2*‖Z q-Y q‖ from by positivity)
          (add_le_add (mul_le_mul_of_nonneg_left (hD q hq) (by norm_num))
            (mul_le_mul_of_nonneg_left (hV q hq) (by norm_num))) 2
        calc
          _≤4*ε^2+(n+2:ℝ)^2*(4*ε+2*ε)^2:=add_le_add
            (mul_le_mul_of_nonneg_left h0 (by norm_num)) (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
          _=_:=by dsimp [C];ring
      _=_:=by rw [integral_const,smul_eq_mul,mul_comm]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hC measureReal_nonneg)]
  exact hBound.trans_eq (by ring)

/-- The genuine C¹ dual extension, with the same continuous dual constant
as the smooth statement. -/
theorem projectorVariable_C1_dual {M:Set V} (hM:Hypersurface M)
    {κ δ:ℝ} (hκ:0<κ) (hδ:0≤δ) {f:V → ℝ} (hf:ContDiff ℝ ∞ f) :
    let μ:=ENNReal.ofReal κ•surfaceMeasure M
    (∀Y (hY:ContDiff ℝ ∞ Y),|∫ q,⟪surfaceGradient M f q,radialTangentField Y q⟫_ℝ∂μ|
      ≤δ*‖oneFormJetL2 Y hY‖)  → 
    ∀Y (hY:ContDiff ℝ 1 Y),|∫ q,⟪surfaceGradient M f q,radialTangentField Y q⟫_ℝ∂μ|
      ≤δ*‖projectorVariable_C1JetL2 Y hY‖ := by
  intro μ hDual Y hY
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure μ:=Measure.smul_finite _ ENNReal.ofReal_ne_top
  obtain ⟨Z,hZ,hV,hD⟩:=projectorVariable_C1_approximation hY
  let d:=surfaceGradient M f
  have hd:ContinuousOn d M:=continuousOn_surfaceGradient hM.2.2.2.1 (hf.of_le (by simp))
  obtain ⟨B,hB⟩:=hM.1.bddAbove_image hd.norm
  let K:=max 0 B
  have hK:0≤K:=le_max_left _ _
  have hB' q (hq:q∈M):‖d q‖≤K:=(hB (mem_image_of_mem _ hq)).trans (le_max_right _ _)
  have hI (W:V → V) (hW:ContDiff ℝ 1 W):Integrable (fun q=>⟪d q,radialTangentField W q⟫_ℝ) μ:=by
    have hC:ContinuousOn (radialTangentField W) M:=by
      intro q hq
      have hq1:=hM.2.2.1 q hq
      have hq0:q≠0:=by intro h; simp [h] at hq1
      exact (contDiffAt_radialTangentField hq0 hW.contDiffAt).continuousAt.continuousWithinAt
    exact (surface_integrable_of_continuousOn hM (hd.inner hC)).smul_measure ENNReal.ofReal_ne_top
  have hμ:∀ᵐ q∂μ,q∈M:=Measure.ae_smul_measure (ae_restrict_mem
    (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) _
  let A:=Real.sqrt ((4+(n+2:ℝ)^2*36)*(sphereVolume n).real univ)
  let l:=∫ q,⟪d q,radialTangentField Y q⟫_ℝ∂μ
  have hEvery (ε:ℝ) (hε:0<ε):|l|≤δ*‖projectorVariable_C1JetL2 Y hY‖+ε*(δ*A+2*K*μ.real univ):=by
    obtain ⟨i,hi⟩:=( (hV ε hε).and (hD ε hε)).exists
    let l' := ∫ q,⟪d q,radialTangentField (Z i) q⟫_ℝ∂μ
    have hErr:|l-l'|≤2*K*ε*μ.real univ:=by
      dsimp [l,l']
      rw [←integral_sub (hI Y hY) (hI (Z i) ((hZ i).of_le (by simp))),←Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (integrable_const (2*K*ε)) ?_).trans_eq (by rw [integral_const,smul_eq_mul,mul_comm])
      filter_upwards [hμ] with q hq
      have hq1:=hM.2.2.1 q hq
      have hDiff:‖radialTangentField Y q-radialTangentField (Z i) q‖≤2*ε:=by
        rw [←show radialTangentField (fun y=>Y y-Z i y) q=radialTangentField Y q-radialTangentField (Z i) q from congrFun (radialTangentField_sub _ _) q,
          radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq1]
        exact (projectorVariable_roundProjection_norm hq1 _).trans (mul_le_mul_of_nonneg_left
          (by rw [norm_sub_rev];exact hi.1 q (hM.2.2.1 q hq)) (by norm_num))
      rw [←inner_sub_right,Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hB' q hq) hDiff (norm_nonneg _) hK).trans_eq (by ring))
    have hZnorm:‖oneFormJetL2 (Z i) (hZ i)‖≤‖projectorVariable_C1JetL2 Y hY‖+ε*A:=by
      have hb:=projectorVariable_C1JetL2_error hY (hZ i) hε.le hi.1 hi.2
      exact (norm_le_norm_sub_add _ _).trans ((add_le_add_left hb _).trans_eq (add_comm _ _))
    calc
      _≤|l-l'|+|l'|:=by simpa only [Real.norm_eq_abs] using norm_le_norm_sub_add l l'
      _≤2*K*ε*μ.real univ+δ*(‖projectorVariable_C1JetL2 Y hY‖+ε*A):=add_le_add hErr
        ((hDual (Z i) (hZ i)).trans (mul_le_mul_of_nonneg_left hZnorm hδ))
      _=_:=by ring
  have hlim:Tendsto (fun i:ℕ=>δ*‖projectorVariable_C1JetL2 Y hY‖+
      (1/((i:ℝ)+1))*(δ*A+2*K*μ.real univ)) atTop (𝓝 (δ*‖projectorVariable_C1JetL2 Y hY‖)):=by
    simpa only [zero_mul,add_zero] using ((tendsto_const_nhds (x:=δ*‖projectorVariable_C1JetL2 Y hY‖)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).mul_const (δ*A+2*K*μ.real univ)))
  exact ge_of_tendsto hlim (Eventually.of_forall fun i=>hEvery (1/((i:ℝ)+1)) (by positivity))

theorem selected_projectorVariable_C1_dual_small {M:ℕ → Set V} {hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM) (hn:0<n):
    ∃e:ℕ → ℝ,(∀i,0≤e i)∧Tendsto e atTop (𝓝 0)∧
    ∀i Y (hY:ContDiff ℝ 1 Y),
      |∫ q,⟪surfaceGradient (M (P.k i)) ((P.filtered hn).f i) q,radialTangentField Y q⟫_ℝ
        ∂(P.filtered hn).area i|≤Real.sqrt (P.σ i)*e i*‖projectorVariable_C1JetL2 Y hY‖ := by
  obtain ⟨e,he0,he,hDual⟩:=selected_projectorVariable_dual_small P hn
  exact ⟨e,he0,he,fun i=>projectorVariable_C1_dual (hM (P.k i)) (P.hκ i)
    (mul_nonneg (Real.sqrt_nonneg _) (he0 i)) ((P.filtered hn).hf i) (hDual i)⟩

end YauGap.Rotation
