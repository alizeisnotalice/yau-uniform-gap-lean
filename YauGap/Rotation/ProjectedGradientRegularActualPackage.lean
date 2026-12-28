module
public import YauGap.Rotation.ProjectedGradientRegularActualEnergy

@[expose] public noncomputable section
open Filter Function MeasureTheory MeasureTheory.Measure Set Metric Finset
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation YauGap.Spectral YauGap.Normal YauGap.Frequency YauGap.Resolvent
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {M:ℕ→Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}(T:ActualSpatialContactFamily G a C Lc ε)
set_option maxHeartbeats 2500000

/-- Uniform physical trace energy of all four genuine regular fields on
the union of the broad cutoff supports. No global energy of w or V is
asserted on their untruncated large-value regions. -/
theorem actualRegularField_trace_energy (ha:0<a)(hC:0<C)(hK:0<K)(hδ:0<δ)(hcap:0<cap)(hε:0<ε)(hB:0≤B):
    ∃ W:ℝ,0<W∧∀i (hi:G.N ≤ i)(l:Fin 5),
      let Q:=P.filtered hn
      let F:=actualRegularField G i hi l
      (∫q in actualRegularFieldSupport T i,‖surfaceGradient (Q.M i) F.a.value q‖^2∂Q.area i)≤W:=by
  let Q:=P.filtered hn
  let M₀:ℝ:=(4:ℝ)^(n+8)*(2:ℝ)^(n+10)
  let c:=1/(4*M₀)
  have hc:0<c:=by dsimp[c,M₀];positivity
  obtain ⟨FV,hFV,hVB⟩:=selectedF_intrinsic_bands P hn
  obtain ⟨FW,hFW,hWB⟩:=actualRegularW_trace_band (P:=P) (hn:=hn)
  obtain ⟨FH,hFH,hHB⟩:=selectedH_intrinsic_band_bound P hn hc (le_max_left c (4*K))
  let W:=1+FV+FW+FH+B
  refine ⟨W,by dsimp[W];linarith,?_⟩
  intro i hi l Q' F
  let S:=actualRegularFieldSupport T i
  let μ:=Q.area i
  let hiBand:=actualRegularFieldSupport_bands T ha hC hK hδ hcap hε i hi
  have hInt (f:V→ℝ)(hf:ContDiff ℝ ∞ f):Integrable (fun q=>‖surfaceGradient (Q.M i) f q‖^2) μ:=
    ((memLp_surfaceGradient (Q.hM i) (hf.of_le (by simp))).smul_measure ENNReal.ofReal_ne_top).integrable_norm_pow (by decide)
  have hVS:S⊆{q|Q.f i q∈Icc (1/4:ℝ) 4}:=fun q hq=>(hiBand q hq).1
  have hHS:S⊆{q|c≤|(selectedPositiveH P hn i).value q|∧|(selectedPositiveH P hn i).value q|≤max c (4*K)}:=by
    intro q hq
    have h:= (hiBand q hq).2.1
    rw [(G.H i).trace_eq hq.1] at h
    have h0:0≤(selectedPositiveH P hn i).value q:=hc.le.trans h.1
    exact ⟨by rw[abs_of_nonneg h0];exact h.1,by rw[abs_of_nonneg h0];exact h.2.trans (le_max_right _ _)⟩
  have hV:(∫q in S,‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂μ)≤FV:=
    (setIntegral_mono_set (hInt _ (Q.hf i)).integrableOn (Eventually.of_forall fun _=>sq_nonneg _)
      (Eventually.of_forall hVS)).trans (hVB i).2
  have hW:(∫q in S,‖surfaceGradient (Q.M i) (Q.a i) q‖^2∂μ)≤FW:=
    (setIntegral_mono_set (hInt _ (Q.ha i)).integrableOn (Eventually.of_forall fun _=>sq_nonneg _)
      (Eventually.of_forall hVS)).trans (hWB i)
  have hH:(∫q in S,‖surfaceGradient (Q.M i) (G.H i).h.value q‖^2∂μ)≤FH:=by
    have hEq:(∫q in S,‖surfaceGradient (Q.M i) (G.H i).h.value q‖^2∂μ)=
      ∫q in S,‖surfaceGradient (Q.M i) (selectedPositiveH P hn i).value q‖^2∂μ:=by
      apply integral_congr_ae
      have hμ:∀ᵐ q∂μ,q∈Q.M i:=Measure.ae_smul_measure
        (ae_restrict_mem (μ:=μHE[n]) (Q.hM i).1.measurableSet) _
      filter_upwards[ae_mono Measure.restrict_le_self hμ] with q hq
      rw[surfaceGradient_congr (Q.hM i).2.2.2.1 ((G.H i).h.smooth.differentiable (by simp))
        ((selectedPositiveH P hn i).smooth.differentiable (by simp)) (G.H i).trace_eq hq]
    rw[hEq]
    exact (setIntegral_mono_set (hInt _ (selectedPositiveH P hn i).smooth).integrableOn
      (Eventually.of_forall fun _=>sq_nonneg _) (Eventually.of_forall hHS)).trans (hHB i)
  have hZ:(∫q in S,‖surfaceGradient (Q.M i) (G.D i hi).z q‖^2∂μ)≤B:=by
    have hZ' :(∫q,‖surfaceGradient (Q.M i) (G.D i hi).z q‖^2∂μ)≤B:=by
      change (∫q,‖surfaceGradient (Q.M i) (G.D i hi).z q‖^2∂(ENNReal.ofReal (P.κ i)•surfaceMeasure (Q.M i)))≤B
      rw [integral_smul_measure,ENNReal.toReal_ofReal (P.hκ i).le,smul_eq_mul,←dirichletEnergy,
        ←surfaceGradientL2_norm_sq (Q.hM i) ((G.D i hi).hz.of_le (by simp))]
      exact (G.D i hi).grad_z
    refine (show (∫q in S,‖surfaceGradient (Q.M i) (G.D i hi).z q‖^2∂μ)≤
      ∫q,‖surfaceGradient (Q.M i) (G.D i hi).z q‖^2∂μ from by
      simpa only [setIntegral_univ] using setIntegral_mono_set (s:=S) (t:=Set.univ)
        (hInt _ (G.D i hi).hz).integrableOn (Eventually.of_forall fun _=>sq_nonneg _) (Eventually.of_forall fun _ _=>mem_univ _)).trans hZ'
  have hVW:FV≤W:=by dsimp[W];linarith
  have hWW:FW≤W:=by dsimp[W];linarith
  have hHW:FH≤W:=by dsimp[W];linarith
  have hZW:B≤W:=by dsimp[W];linarith
  fin_cases l
  · exact hV.trans hVW
  · exact hH.trans hHW
  · exact hZ.trans hZW
  · exact hW.trans hWW
  · exact hW.trans hWW

/-- Local raw charge bounds, using exactly the density compensation of
each selected patch. All four normalized charges are genuine smooth
normal-pair charges. No false unweighted bound is imposed on H. -/
theorem actualRegularField_patch_charge (ha:0<a)(hC:0<C)(hK:0<K)(hδ:0<δ)(hcap:0<cap)(hε:0<ε):
    ∃ W:ℝ,0<W∧∀i (hi:G.N ≤ i) {ρ τ C₁:ℝ}(F:ActualProductWedgePatches T i hi ρ τ C₁),
      ∀j∈T.F.I i,∀x∈F.centers j,∀y∈closedBall x (3*ρ*T.F.r i j)∩(P.filtered hn).M i,
      ∀l:Fin 5,F.density j x*|(actualRegularField G i hi l).rawCharge.value y|≤C₁*W*(P.κ i/P.σ i):=by
  let Q:=P.filtered hn
  let M₀:ℝ:=(4:ℝ)^(n+8)*(2:ℝ)^(n+10)
  have hM₀:0<M₀:=by dsimp[M₀];positivity
  let W:=5+M₀*(4*K)
  have hW:0<W:=by dsimp[W];positivity
  refine ⟨W,hW,?_⟩
  intro i hi ρ τ C₁ F j hj x hx y hy l
  have hyS:y∈unitSphere n:=(Q.hM i).2.2.1 y hy.2
  have hOne:=F.wide_one j hj x hx y ⟨hy.1,hyS⟩
  have hA:T.F.Aroot i j y≠0:=by
    intro hz
    rw [ActualSpatialCutoffFamily.A,hz,zero_pow (by norm_num : (2:ℕ)≠0)] at hOne
    norm_num at hOne
  have hyA:y∈actualRegularFieldSupport T i:=⟨hy.2,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hA⟩⟩⟩
  have hBand:=actualRegularFieldSupport_bands T ha hC hK hδ hcap hε i hi y hyA
  have hΔ:=F.density_range j hj x hx
  have hC₁:0≤C₁:=hΔ.1.trans hΔ.2
  have hS:0≤P.κ i/P.σ i:=div_nonneg (P.hκ i).le (P.hσ i).le
  have hV:F.density j x*|(actualRegularV P hn i).q.value y|≤C₁*W:=
    mul_le_mul hΔ.2 (hBand.2.2.trans (by dsimp[W];linarith)) (abs_nonneg _) hC₁
  have hH:F.density j x*|(actualRegularH G i).q.value y|≤C₁*W:=
    (F.charge j hj x hx y hy).2.trans (by
      have hW':1≤W:=by dsimp[W];nlinarith only [mul_nonneg hM₀.le (show 0≤4*K by positivity)]
      exact (mul_le_mul_of_nonneg_left hW' hC₁).trans_eq' (mul_one _))
  have hZ0: (G.D i hi).z y∈Icc (0:ℝ) 1:=by
    have h:= (G.D i hi).range_Z y hyS
    rwa [(G.D i hi).Z.eqOn_value hy.2] at h
  have hZ':|(actualRegularZ G i hi).q.value y|≤1:=by
    change |(1/1024:ℝ)*((G.D i hi).g y-(G.D i hi).z y)|≤1
    rw[(F.charge j hj x hx y hy).1]
    rw[abs_le]
    constructor <;> linarith [hZ0.1,hZ0.2]
  have hZ:F.density j x*|(actualRegularZ G i hi).q.value y|≤C₁*W:=
    mul_le_mul hΔ.2 (hZ'.trans (by dsimp[W];nlinarith only [mul_nonneg hM₀.le (show 0≤4*K by positivity)])) (abs_nonneg _) hC₁
  have hW':|(actualRegularW P hn i).q.value y|≤4:=by
    change |Q.f i y|≤4
    rw[abs_of_nonneg (by linarith [hBand.1.1])]
    exact hBand.1.2
  have hww:F.density j x*|(actualRegularW P hn i).q.value y|≤C₁*W:=
    mul_le_mul hΔ.2 (hW'.trans (by dsimp[W];nlinarith only [mul_nonneg hM₀.le (show 0≤4*K by positivity)])) (abs_nonneg _) hC₁
  have hAll:F.density j x*|(actualRegularField G i hi l).q.value y|≤C₁*W:=by
    fin_cases l
    · exact hV
    · exact hH
    · exact hZ
    · exact hww
    · exact hww
  change F.density j x*|(P.κ i/P.σ i)*(actualRegularField G i hi l).q.value y|≤_
  rw[abs_mul,abs_of_nonneg hS,show F.density j x*(P.κ i/P.σ i*|(actualRegularField G i hi l).q.value y|)=
    (F.density j x*|(actualRegularField G i hi l).q.value y|)*(P.κ i/P.σ i) by ring]
  exact mul_le_mul_of_nonneg_right hAll hS

/-- Complete field package with uniform constants chosen before i,
for the true case-(a) receiver and its original compensated patches. -/
theorem actualRegularField_package (ha:0<a)(hC:0<C)(hK:0<K)(hδ:0<δ)(hcap:0<cap)(hε:0<ε)(hB:0≤B):
    ∃ W:ℝ,0<W∧
      (∀i (hi:G.N ≤ i)(l:Fin 5),
        let Q:=P.filtered hn
        let F:=actualRegularField G i hi l
        P.σ i*(∫q,F.A.hessianEnergyDensity q∂sphereVolume n)≤W∧
        (∫q in actualRegularFieldSupport T i,‖surfaceGradient (Q.M i) F.a.value q‖^2∂Q.area i)≤W)∧
      (∀i (hi:G.N ≤ i){ρ τ C₁:ℝ}(F:ActualProductWedgePatches T i hi ρ τ C₁),
        ∀j∈T.F.I i,∀x∈F.centers j,∀y∈closedBall x (3*ρ*T.F.r i j)∩(P.filtered hn).M i,
        ∀l:Fin 5,F.density j x*|(actualRegularField G i hi l).rawCharge.value y|≤C₁*W*(P.κ i/P.σ i)):=by
  obtain ⟨A,hA,hess⟩:=actualRegularField_hessian (G:=G) hB
  obtain ⟨B,hB',hTrace⟩:=actualRegularField_trace_energy T ha hC hK hδ hcap hε hB
  obtain ⟨C,hC',hCharge⟩:=actualRegularField_patch_charge T ha hC hK hδ hcap hε
  let W:=A+B+C
  refine ⟨W,by positivity,fun i hi l=>⟨(hess i hi l).trans (by dsimp[W];linarith),
    (hTrace i hi l).trans (by dsimp[W];linarith)⟩,?_⟩
  intro i hi ρ τ C₁ F j hj x hx y hy l
  have hC₁:0≤C₁:=(F.density_range j hj x hx).1.trans (F.density_range j hj x hx).2
  exact (hCharge i hi F j hj x hx y hy l).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by dsimp[W];linarith) hC₁) (div_nonneg (P.hκ i).le (P.hσ i).le))
end YauGap.Rotation
