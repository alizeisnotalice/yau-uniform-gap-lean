module
public import YauGap.Limit.ActualPoissonLipProduct

@[expose] public noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal NNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent

namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

theorem actualL2_bounded_test_tendsto {X H F:Type*}[MeasurableSpace X]
    [NormedAddCommGroup H][InnerProductSpace ℝ H][NormedAddCommGroup F][InnerProductSpace ℝ F]
    {μ:Measure X}[IsFiniteMeasure μ](A:H→L[ℝ]F)(U:Lp H 2 μ)
    {g:ℕ→X→F}{v:X→F}{C:ℝ}
    (hg:∀j,AEStronglyMeasurable (g j) μ)
    (hBound:∀j,∀ᵐ x∂μ,‖g j x‖≤C)
    (hLim:∀ᵐ x∂μ,Tendsto (fun j=>g j x) atTop (𝓝 (v x))):
    Tendsto (fun j=>∫x,⟪A (U x),g j x⟫_ℝ∂μ) atTop (𝓝 (∫x,⟪A (U x),v x⟫_ℝ∂μ)):=by
  have hA:MemLp (fun x=>A (U x)) 2 μ:=(memLp_congr_ae (A.coeFn_compLpL U)).mp (Lp.memLp (A.compLpL 2 μ U))
  apply tendsto_integral_of_dominated_convergence (fun x=>C*‖A (U x)‖)
  · intro j; exact hA.aestronglyMeasurable.inner (hg j)
  · exact (hA.integrable (by norm_num : (1:ℝ≥0∞)≤2)).norm.const_mul _
  · intro j
    filter_upwards [hBound j] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (mul_comm _ _))
  · filter_upwards [hLim] with x hx
    exact tendsto_const_nhds.inner hx

theorem actual_normalized_ae_transfer {P:V→Prop}(h:∀ᵐ x∂sphereVolume n,P x):
    ∀ᵐ x:S ∂ρ,P x:=
  (show MeasurePreserving (Subtype.val:S→V) ρ (((roundVolume n) univ)⁻¹•sphereVolume n) from
    ⟨measurable_subtypeVal,sphericalProbability_map_ambient⟩).quasiMeasurePreserving.ae (ae_smul_measure h _)

set_option maxHeartbeats 1000000 in
/-- Test data for the physical product ξφ on the round sphere. The
derivative uses the actual radially extended Lipschitz multiplier. -/
theorem actualProductScalarData_gradient_test (hM:Hypersurface M)
    {ξ φ:V→ℝ}(P:ActualProductScalarData M ξ)(hφ:ContDiff ℝ ∞ φ):
    ∃ C:ℝ,0≤C ∧
      (∀(j:ℕ)(x:S),‖roundGradient (fun q=>P.u j q*φ q) x‖≤C) ∧
      ∀ᵐ x:S ∂ρ,Tendsto (fun j=>roundGradient (fun q=>P.u j q*φ q) x) atTop
        (𝓝 (ξ x • roundGradient φ x+φ x • gradient (radialExtension ξ) x)):=by
  obtain ⟨B,hB⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨D,hD⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn
    (continuous_roundGradient (hφ.of_le (by simp))).continuousOn
  let C:=P.B*(max B 0+max D 0)
  have he(j:ℕ)(x:S):roundGradient (P.u j) x=gradient (radialExtension (P.u j)) x:=by
    rw [gradient_radialExtension_eq_sphereProjectedGradient (mem_sphere_zero_iff_norm.mp x.property) ((P.smooth j).differentiable (by simp) _)]
    rfl
  have hProd(j:ℕ)(x:S):roundGradient (fun q=>P.u j q*φ q) x=
      P.u j x • roundGradient φ x+φ x • gradient (radialExtension (P.u j)) x:=by
    rw [Sampling.local_roundGradient_mul ((P.smooth j).differentiable (by simp)) (hφ.differentiable (by simp))]
    dsimp only
    rw [he]
  refine ⟨C,mul_nonneg P.nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)),?_,?_⟩
  · intro j x
    rw [hProd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul]
    have hx:x.val∈unitSphere n:=mem_sphere_zero_iff_norm.mp x.property
    have h1:=mul_le_mul (P.value_bound j x hx) ((hD x hx).trans (le_max_left D 0)) (norm_nonneg _) P.nonneg
    have h2:=mul_le_mul ((hB x hx).trans (le_max_left B 0)) (P.radial_bound j x hx) (norm_nonneg _) (le_max_right _ _)
    exact (add_le_add h1 h2).trans_eq (by dsimp [C]; ring)
  · filter_upwards [actual_normalized_ae_transfer P.radial_limit] with x hx
    have h:=((P.value_limit x (mem_sphere_zero_iff_norm.mp x.property)).smul (tendsto_const_nhds (x:=roundGradient φ x))).add (hx.const_smul (φ x))
    exact h.congr (fun j=>(hProd j x).symm)

theorem actualPoissonH1_column_weak_product_test
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    (B:graphClosure hM){ξ φ:V→ℝ}{K:ℝ≥0}(hξ:LipschitzOnWith K ξ (unitSphere n))
    (hφ:ContDiff ℝ ∞ φ)(e:V):
    let T:=actualPoissonH1TN hM hc hn B
    let p:=actualPoissonH1PN hM B
    let J:=actualPoissonH1JN hM B;
    (∫x:S,⟪actualTensorColumnCLM e (T x),ξ x • roundGradient φ x+φ x • gradient (radialExtension ξ) x⟫_ℝ∂ρ)=
      (∫x:S,ξ x*φ x*⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (T x)∂ρ)-
      (n:ℝ)*(∫x:S,ξ x*φ x*⟪p x,e⟫_ℝ∂ρ)+
      ∫x:S,ξ x*φ x*⟪J x,e⟫_ℝ∂sphericalSurfaceMeasure M:=by
  letI:IsFiniteMeasure (sphericalSurfaceMeasure M):=sphericalSurfaceMeasure_finite hM
  obtain ⟨P⟩:=actualProduct_scalar_data_sphere hM hc ξ hξ
  obtain ⟨C,hC,hBound,hLimit⟩:=actualProductScalarData_gradient_test hM P hφ
  let T:=actualPoissonH1TN hM hc hn B
  let p:=actualPoissonH1PN hM B
  let J:=actualPoissonH1JN hM B
  let ψ(j:ℕ)(q:V):ℝ:=P.u j q*φ q
  have hψ(j:ℕ):ContDiff ℝ ∞ (ψ j):=(P.smooth j).mul hφ
  let g(j:ℕ)(x:S):V:=roundGradient (ψ j) x
  let v(x:S):V:=ξ x • roundGradient φ x+φ x • gradient (radialExtension ξ) x
  let w(j:ℕ)(x:S):ℝ:=ψ j x*⟪(x:V),e⟫_ℝ
  let w0(x:S):ℝ:=ξ x*φ x*⟪(x:V),e⟫_ℝ
  let u(j:ℕ)(x:S):ℝ:=ψ j x
  let u0(x:S):ℝ:=ξ x*φ x
  have hg(j:ℕ):Continuous (g j):=(continuous_roundGradient ((hψ j).of_le (by simp))).comp continuous_subtypeVal
  have hu(j:ℕ):Continuous (u j):=(hψ j).continuous.comp continuous_subtypeVal
  have hw(j:ℕ):Continuous (w j):=(hu j).mul (continuous_subtypeVal.inner continuous_const)
  obtain ⟨D,hD⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hφ.continuous.continuousOn
  have huBound(j:ℕ)(x:S):‖u j x‖≤P.B*max D 0:=by
    change ‖P.u j x*φ x‖≤_
    rw [norm_mul]
    exact mul_le_mul (P.value_bound j x (mem_sphere_zero_iff_norm.mp x.property)) ((hD x (mem_sphere_zero_iff_norm.mp x.property)).trans (le_max_left _ _)) (norm_nonneg _) P.nonneg
  have hwBound(j:ℕ)(x:S):‖w j x‖≤(P.B*max D 0)*‖e‖:=by
    change ‖u j x*⟪(x:V),e⟫_ℝ‖≤_
    rw [norm_mul,Real.norm_eq_abs]
    have hi:|⟪(x:V),e⟫_ℝ|≤‖e‖:=by simpa only [mem_sphere_zero_iff_norm.mp x.property,one_mul] using abs_real_inner_le_norm (x:V) e
    exact mul_le_mul (huBound j x) hi (abs_nonneg _) (mul_nonneg P.nonneg (le_max_right _ _))
  have huLim(x:S):Tendsto (fun j=>u j x) atTop (𝓝 (u0 x)):=
    (P.value_limit x (mem_sphere_zero_iff_norm.mp x.property)).mul_const _
  have hwLim(x:S):Tendsto (fun j=>w j x) atTop (𝓝 (w0 x)):=(huLim x).mul_const _
  have hA:=actualL2_bounded_test_tendsto (actualTensorColumnCLM e) T (fun j=>(hg j).aestronglyMeasurable)
    (fun j=>ae_of_all _ (hBound j)) hLimit
  have hK:=actualL2_bounded_test_tendsto (actualTensorTraceCLM n) T (fun j=>(hw j).aestronglyMeasurable)
    (fun j=>ae_of_all _ (hwBound j)) (ae_of_all _ hwLim)
  have hP:=actualL2_bounded_test_tendsto (innerSL ℝ e) p (fun j=>(hu j).aestronglyMeasurable)
    (fun j=>ae_of_all _ (huBound j)) (ae_of_all _ huLim)
  have hZ:=actualL2_bounded_test_tendsto (innerSL ℝ e) J (fun j=>(hu j).aestronglyMeasurable)
    (fun j=>ae_of_all _ (huBound j)) (ae_of_all _ huLim)
  have hEqK (w:S→ℝ):
      (∫x:S,⟪actualTensorTraceCLM n (T x),w x⟫_ℝ∂ρ)=
      ∫x:S,w x*actualTensorTraceCLM n (T x)∂ρ:=by
    apply integral_congr_ae; exact ae_of_all _ fun _=>by dsimp only;rw [Real.inner_apply,mul_comm]
  have hEqP {μ:Measure S}(U:Lp V 2 μ)(u:S→ℝ):
      (∫x:S,⟪innerSL ℝ e (U x),u x⟫_ℝ∂μ)=∫x:S,u x*⟪U x,e⟫_ℝ∂μ:=by
    apply integral_congr_ae; exact ae_of_all _ fun x=>by
      dsimp only;rw [Real.inner_apply];change ⟪e,U x⟫_ℝ*u x=_;rw [real_inner_comm e _,mul_comm]
  have hTest(j:ℕ):(∫x:S,⟪actualTensorColumnCLM e (T x),g j x⟫_ℝ∂ρ)=
      (∫x:S,⟪actualTensorTraceCLM n (T x),w j x⟫_ℝ∂ρ)-
      (n:ℝ)*(∫x:S,⟪innerSL ℝ e (p x),u j x⟫_ℝ∂ρ)+
      ∫x:S,⟪innerSL ℝ e (J x),u j x⟫_ℝ∂sphericalSurfaceMeasure M:=by
    rw [hEqK,hEqP,hEqP]
    exact actualPoissonH1_column_weak_split hM hc hn B (hψ j) e
  have hCombined:=(hK.sub (hP.const_mul (n:ℝ))).add hZ
  have hh:=tendsto_nhds_unique hA (hCombined.congr' (Eventually.of_forall fun j=>(hTest j).symm))
  change (∫x:S,⟪actualTensorColumnCLM e (T x),v x⟫_ℝ∂ρ)=
      (∫x:S,⟪actualTensorTraceCLM n (T x),w0 x⟫_ℝ∂ρ)-
      (n:ℝ)*(∫x:S,⟪innerSL ℝ e (p x),u0 x⟫_ℝ∂ρ)+
      ∫x:S,⟪innerSL ℝ e (J x),u0 x⟫_ℝ∂sphericalSurfaceMeasure M at hh
  rwa [hEqK,hEqP,hEqP] at hh

theorem actualRadialGradientN_memLp (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {ξ:V→ℝ}{K:ℝ≥0}(hξ:LipschitzOnWith K ξ (unitSphere n)):
    MemLp (fun x:S=>gradient (radialExtension ξ) x) 2 ρ:=by
  obtain ⟨P⟩:=actualProduct_scalar_data_sphere hM hc ξ hξ
  let g(j:ℕ)(x:S):V:=roundGradient (P.u j) x
  have hRep(j:ℕ)(x:S):g j x=gradient (radialExtension (P.u j)) x:=by
    rw [gradient_radialExtension_eq_sphereProjectedGradient (mem_sphere_zero_iff_norm.mp x.property) ((P.smooth j).differentiable (by simp) _)]
    rfl
  have hLim:∀ᵐ x:S ∂ρ,Tendsto (fun j=>g j x) atTop (𝓝 (gradient (radialExtension ξ) x)):=by
    filter_upwards [actual_normalized_ae_transfer P.radial_limit] with x hx
    exact hx.congr (fun j=>(hRep j x).symm)
  have hg(j:ℕ):Continuous (g j):=(continuous_roundGradient ((P.smooth j).of_le (by simp))).comp continuous_subtypeVal
  have hMeas:=aestronglyMeasurable_of_tendsto_ae atTop (fun j=>(hg j).aestronglyMeasurable) hLim
  have hBd:∀ᵐ x:S ∂ρ,‖gradient (radialExtension ξ) x‖≤P.B:=by
    filter_upwards [hLim] with x hx
    exact le_of_tendsto hx.norm (Eventually.of_forall fun j=>by rw [hRep];exact P.radial_bound j x (mem_sphere_zero_iff_norm.mp x.property))
  exact MemLp.of_bound hMeas _ hBd

end YauGap.Limit
