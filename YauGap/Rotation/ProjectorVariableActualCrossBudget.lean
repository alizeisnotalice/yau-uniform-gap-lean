module

public import YauGap.Rotation.ProjectorVariableActualCutoffJet
public import YauGap.Rotation.ProjectorVariableActualResidual

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Separation YauGap.Regularity YauGap.Spectral

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The actual piecewise harmonic test has the literal r^(n−3) volume cost,
including n=2. Its dual application is valid by exact-trace approximation. -/
theorem projectorVariable_actual_cross_budget {M:Set V} (hM:Hypersurface M)
    {c:Round n→Bool} (hc:GlobalSides (wall M) c) {f:V→ℝ} {hf:ContDiff ℝ ∞ f}
    (A:ActualChamberExtension hM hc f hf) {ψ:V→ℝ} (hψ:ContDiff ℝ ∞ ψ)
    (μ:Measure V) (hμ:∀ᵐ q∂μ,q∈M)
    {ι:Type*} (I:Finset ι) (S:ι→Set V) (r:ι→ℝ)
    {B D L δ:ℝ} (hB:0≤B) (hD:0≤D) (hL:0≤L) (hδ:0≤δ)
    (hS:∀j∈I,MeasurableSet (S j)) (hr:∀j∈I,r j∈Ioc (0:ℝ) 1)
    (hSupport:tsupport ψ⊆⋃ j∈I,S j)
    (hVol:∀j∈I,(sphereVolume n).real (S j)≤L*(r j)^(n+1))
    (hMult:∀j∈I,∀s q,q∈S j→q∈region M c s→
      |A.chambers s q|≤B ∧ ‖roundGradient (A.chambers s) q‖≤B/r j)
    (hCut:∀j∈I,∀q∈S j,‖fderiv ℝ ψ q‖≤D/r j ∧ ‖fderiv ℝ (fderiv ℝ ψ) q‖≤D/(r j)^2)
    (hDual:∀Y (hY:ContDiff ℝ ∞ Y), |∫ q,⟪surfaceGradient M f q,radialTangentField Y q⟫_ℝ ∂μ|
      ≤δ*‖oneFormJetL2 Y hY‖) :
    |∫ q,f q*⟪surfaceGradient M f q,surfaceGradient M ψ q⟫_ℝ∂μ|≤
      δ*Real.sqrt (L*(4*B^2*(8*D^2+(n+2:ℝ)^2*(16*D)^2))*
        ∑ j∈I,(r j)^n/(r j)^3) := by
  classical
  letI:IsFiniteMeasure (sphereVolume n):=finite_sphereVolume n
  let W:=gradient ψ
  have hW:ContDiff ℝ ∞ W:=contDiff_iff_contDiffAt.mpr fun _=>contDiffAt_sphereGradient_of_contDiffAt hψ.contDiffAt
  let C:=4*B^2*(8*D^2+(n+2:ℝ)^2*(16*D)^2)
  let w j:ℝ:=C/(r j)^4
  let g q:=∑ j∈I,(S j).indicator (fun _ :V=>w j) q
  have hC:0≤C:=by dsimp [C];positivity
  have hw (j:ι) (q:V):0≤(S j).indicator (fun _ :V=>w j) q:=
    indicator_nonneg (fun _ _=>div_nonneg hC (by positivity)) q
  have hgI j (hj:j∈I):Integrable ((S j).indicator (fun _ :V=>w j)) (sphereVolume n):=
    (integrable_const _).indicator (hS j hj)
  have hg:Integrable g (sphereVolume n):=integrable_finsetSum I hgI
  have hMajor s : ∀ᵐ q∂sideMeasure (region M c s),
      4*((A.chambers s q)^2*‖oneFormJetRep W q‖^2+
        ‖roundGradient (A.chambers s) q‖^2*‖radialTangentField W q‖^2)≤g q := by
    filter_upwards [ae_restrict_mem (hc.region_measurable hM s)] with q hq
    have hqS:q∈unitSphere n:=by rw [unitSphere_eq_sphere]; exact (region_subset M c s hq).1
    have hq1:‖q‖=1:=hqS
    by_cases hU:q∈⋃ j∈I,S j
    · obtain ⟨j,hj,hqj⟩:=mem_iUnion₂.mp hU
      have hp:0<r j:=(hr j hj).1
      have hr2:r j^2≤r j:=by nlinarith only [(hr j hj).2,hp.le,mul_nonneg hp.le (sub_nonneg.mpr (hr j hj).2)]
      have hCut0:‖fderiv ℝ ψ q‖≤D/r j:=(hCut j hj q hqj).1
      have hCut1:‖fderiv ℝ (fderiv ℝ ψ) q‖≤D/r j^2:=(hCut j hj q hqj).2
      have hCut0':‖fderiv ℝ ψ q‖≤D/r j^2:=hCut0.trans
        (div_le_div_of_nonneg_left hD (pow_pos hp _) hr2)
      have hM0:(A.chambers s q)^2≤B^2:=by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hMult j hj s q hqj hq).1 2
      have hM1:=pow_le_pow_left₀ (norm_nonneg _) (hMult j hj s q hqj hq).2 2
      obtain ⟨hW0,hW1⟩:=projectorVariable_cutoffGradient_jet hψ hq1
      have hW0a:‖radialTangentField W q‖^2≤(2*D/r j)^2:=pow_le_pow_left₀ (norm_nonneg _)
        (hW0.trans ((mul_le_mul_of_nonneg_left hCut0 (by norm_num)).trans_eq (by ring))) 2
      have hW0b:‖radialTangentField W q‖^2≤(2*D/r j^2)^2:=pow_le_pow_left₀ (norm_nonneg _)
        (hW0.trans ((mul_le_mul_of_nonneg_left hCut0' (by norm_num)).trans_eq (by ring))) 2
      have hW1a:covariantEnergy W q≤(n+2:ℝ)^2*(16*D/r j^2)^2:=by
        refine hW1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_nonneg _))
        exact (mul_le_mul_of_nonneg_left (add_le_add hCut1 hCut0') (by norm_num)).trans_eq (by ring)
      rw [oneFormJetRep_norm_sq]
      calc
        _≤4*(B^2*((2*D/r j^2)^2+(n+2:ℝ)^2*(16*D/r j^2)^2)+(B/r j)^2*(2*D/r j)^2):=by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply add_le_add
          · exact mul_le_mul hM0 (add_le_add hW0b hW1a)
              (add_nonneg (sq_nonneg _) (tensorNormSquared_nonneg _)) (sq_nonneg _)
          · exact mul_le_mul hM1 hW0a (sq_nonneg _) (sq_nonneg _)
        _=w j:=by dsimp [w,C]; field_simp; ring
        _≤g q:=by
          have hx:(S j).indicator (fun _ :V=>w j) q=w j:=indicator_of_mem hqj _
          rw [←hx]
          exact Finset.single_le_sum (fun k _=>hw k q) hj
    · have hnψ:q∉tsupport ψ:=fun h=>hU (hSupport h)
      have hnW:q∉tsupport W:=fun h=>hnψ (projectorVariable_cutoffGradient_support h)
      have hz:=projectorVariable_jet_zero_off_support hq1 hnW
      have hz':radialTangentField W q=0:=congrArg WithLp.fst hz
      have hg0:0≤g q:=Finset.sum_nonneg fun j _=>hw j q
      rw [hz,hz']
      simpa using hg0
  have hMajorInt : (∫ q,g q∂sphereVolume n)≤L*C*∑ j∈I,(r j)^n/(r j)^3 := by
    rw [show (∫ q,g q∂sphereVolume n)=∑ j∈I,(sphereVolume n).real (S j)*w j from by
      unfold g; rw [integral_finsetSum I hgI]; apply Finset.sum_congr rfl; intro j hj
      rw [integral_indicator (hS j hj),setIntegral_const,smul_eq_mul]]
    calc
      _≤∑ j∈I,L*(r j)^(n+1)*w j:=Finset.sum_le_sum fun j hj=>
         mul_le_mul_of_nonneg_right (hVol j hj) (div_nonneg hC (by positivity))
      _=_:=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [w]
        rw [pow_succ (r j) n,pow_succ (r j) 3]
        field_simp [(hr j hj).1.ne'] <;> ring
  have hPair:=projectorVariable_dual_harmonic_product hM hc A hW μ hμ hg hδ hDual hMajor
  have heq:(∫ q,f q*⟪surfaceGradient M f q,surfaceGradient M ψ q⟫_ℝ∂μ)=
      ∫ q,f q*⟪surfaceGradient M f q,radialTangentField W q⟫_ℝ∂μ:=by
    apply integral_congr_ae
    filter_upwards [hμ] with q hq
    have he:=normal_chain_surface_round_test hM f ψ hq
    change ⟪surfaceGradient M f q,surfaceGradient M ψ q⟫_ℝ=⟪surfaceGradient M f q,roundGradient ψ q⟫_ℝ at he
    rw [he,show radialTangentField W q=roundGradient ψ q from projectorVariable_radialGradient_eq (hM.2.2.1 q hq)]
  rw [heq]
  exact hPair.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hMajorInt) hδ)

end YauGap.Rotation
