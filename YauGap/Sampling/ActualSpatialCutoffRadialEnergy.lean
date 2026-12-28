module

public import YauGap.Sampling.ActualSpatialCutoffTraceCalculus
public import YauGap.Green.Gradient

/-! # Actual intrinsic energy for the complete finite scale family -/

@[expose] public noncomputable section
open Filter Function MeasureTheory Finset Set Metric
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Rotation
variable {n:ℕ} {M:Set (E (n+2))}

theorem actualSpatial_intrinsic_smooth_eq (hM:Hypersurface M) {f:E (n+2)→ℝ}
    (hf:ContDiff ℝ ∞ f) {x:E (n+2)} (hx:x∈M) :
    intrinsicTraceGradient M f x=surfaceGradient M f x := by
  obtain ⟨O,X,hX,a,ha,rfl⟩:=hM.2.2.2.1 x hx
  rw [intrinsicTraceGradient_eq_chart hX ha]
  exact YauGap.Green.push_gradCoeffs hX ha (hf.differentiable (by simp) _)

theorem actualSpatial_intrinsic_local_eq (hM:Hypersurface M) {f g:E (n+2)→ℝ}
    {U:Set (E (n+2))} (hU:IsOpen U) (h:EqOn f g (M∩U)) {x:E (n+2)} (hx:x∈M∩U) :
    intrinsicTraceGradient M f x=intrinsicTraceGradient M g x := by
  obtain ⟨O,X,hX,a,ha,rfl⟩:=hM.2.2.2.1 x hx.1
  rw [intrinsicTraceGradient_eq_chart hX ha,intrinsicTraceGradient_eq_chart hX ha]
  have hcont := (hX.2.1.continuousOn.continuousWithinAt ha).continuousAt (hX.1.mem_nhds ha)
  have hNear : ∀ᶠ b in 𝓝 a,X b∈U:=hcont (hU.mem_nhds hx.2)
  have he:(f∘X)=ᶠ[𝓝 a] (g∘X):=by
    filter_upwards [hNear,hX.1.mem_nhds ha] with b hb hbO
    exact h ⟨Area.patch_image_subset hX (Subset.rfl:O⊆O) ⟨b,hbO,rfl⟩,hb⟩
  rw [actualSpatialChartGrad_eq,actualSpatialChartGrad_eq,he.fderiv_eq]

theorem actualSpatial_actual_cutoff_chain_ae (hM:Hypersurface M)
    (G t:E (n+2)→ℝ) (hG:ContDiff ℝ ∞ G) {L:ℝ≥0} (ht:LipschitzWith L t)
    (ρ:ℝ→ℝ) (hρ:ContDiff ℝ ∞ ρ) :
    let F:=fun x=>G x*ρ (t x)
    ∀ᵐ x∂surfaceMeasure M,
      intrinsicTraceGradient M F x=
        ρ (t x)•intrinsicTraceGradient M G x+
        (G x*deriv ρ (t x))•intrinsicTraceGradient M t x ∧
      intrinsicTraceGradient M (fun y=>F y^2) x=(2*F x)•intrinsicTraceGradient M F x := by
  let F:=fun x=>G x*ρ (t x)
  let P:=fun x=>intrinsicTraceGradient M F x=
        ρ (t x)•intrinsicTraceGradient M G x+
        (G x*deriv ρ (t x))•intrinsicTraceGradient M t x ∧
      intrinsicTraceGradient M (fun y=>F y^2) x=(2*F x)•intrinsicTraceGradient M F x
  have hFm:Measurable F:=hG.continuous.measurable.mul (hρ.continuous.measurable.comp ht.continuous.measurable)
  have hm1:Measurable (fun x=>ρ (t x)•intrinsicTraceGradient M G x+
        (G x*deriv ρ (t x))•intrinsicTraceGradient M t x) :=
      ((hρ.continuous.measurable.comp ht.continuous.measurable).smul (intrinsicTraceGradient_measurable hM G)).add
        ((hG.continuous.measurable.mul ((measurable_deriv ρ).comp ht.continuous.measurable)).smul
          (intrinsicTraceGradient_measurable hM t))
  have hm2:Measurable (fun x=>(2*F x)•intrinsicTraceGradient M F x) :=
    (measurable_const.mul hFm).smul (intrinsicTraceGradient_measurable hM F)
  have hP:MeasurableSet {x|P x}:=(measurableSet_eq_fun (intrinsicTraceGradient_measurable hM F) hm1).inter
      (measurableSet_eq_fun (intrinsicTraceGradient_measurable hM (fun y=>F y^2)) hm2)
  apply actualSpatial_chart_ae hM hP
  intro O X hX
  filter_upwards [chartTrace_ae_diff hX ht,ae_restrict_mem (μ:=volume) hX.1.measurableSet] with a ha haO
  have hGa : DifferentiableAt ℝ (G∘X) a:=
    (hG.differentiable (by simp) _).comp a ((hX.2.1.contDiffAt (hX.1.mem_nhds haO)).differentiableAt (by simp))
  have hρa : DifferentiableAt ℝ (ρ∘(t∘X)) a:=(hρ.differentiable (by simp) _).comp a ha
  have hFa : DifferentiableAt ℝ (F∘X) a:=hGa.mul hρa
  dsimp only [P]
  constructor
  · rw [intrinsicTraceGradient_eq_chart hX haO,intrinsicTraceGradient_eq_chart hX haO,
      intrinsicTraceGradient_eq_chart hX haO]
    change chartGradAlong X (fun z=>(G∘X) z*(ρ∘(t∘X)) z) a=_
    rw [actualSpatialChartGrad_mul X hGa hρa,actualSpatialChartGrad_comp X ha (hρ.differentiable (by simp) _)]
    dsimp only [Function.comp_apply]
    rw [smul_smul]
    exact add_comm _ _
  · rw [intrinsicTraceGradient_eq_chart hX haO,intrinsicTraceGradient_eq_chart hX haO]
    change chartGradAlong X ((fun s:ℝ=>s^2)∘(F∘X)) a=_
    rw [actualSpatialChartGrad_comp X hFa (by fun_prop)]
    rw [show deriv (fun s:ℝ=>s^2) ((F∘X) a)=2*F (X a) by simp [deriv_pow]]

theorem actualSpatial_norm_sum_sq {V:Type*} [NormedAddCommGroup V] (u v:V):
    ‖u+v‖^2≤2*‖u‖^2+2*‖v‖^2:=by
  have h:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖-‖v‖)]

/-- The two families have integrated intrinsic energy with the actual
Caccioppoli weight G. The finite-sum bound is uniform across arbitrarily
many density scales. -/
theorem actualSpatial_radial_family_energy_ae :
    ∃ C:ℝ,0<C ∧ ∀ {n:ℕ} {M:Set (E (n+2))} (hM:Hypersurface M) (I:Finset ℤ) (G t:E (n+2)→ℝ) (hG:ContDiff ℝ ∞ G)
      (hRange:∀x,0≤G x∧G x≤1) {L:ℝ≥0} (ht:LipschitzWith L t),
      let F:=fun j x=>G x*actualDyadicRho j (t x)
      let W:=fun j x=>G x*actualDyadicWide j (t x)
      ∀ᵐ x∂surfaceMeasure M,
        (∑ j∈I,‖intrinsicTraceGradient M (F j) x‖^2)≤
          C*(‖intrinsicTraceGradient M G x‖^2+G x^2*‖intrinsicTraceGradient M t x‖^2) ∧
        (∑ j∈I,‖intrinsicTraceGradient M (W j) x‖^2)≤
          C*(‖intrinsicTraceGradient M G x‖^2+G x^2*‖intrinsicTraceGradient M t x‖^2) ∧
        ∀j∈I,‖intrinsicTraceGradient M (fun y=>W j y^2) x‖=
          2*Real.sqrt (W j x^2)*‖intrinsicTraceGradient M (W j) x‖ := by
  obtain ⟨D,hD,hDer⟩:=actualDyadic_deriv_square_sums
  let C:=8+2*D
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro n M hM I G t hG hRange L ht
  dsimp only
  have hF := (eventually_all_finset I).mpr (fun j _=>actualSpatial_actual_cutoff_chain_ae hM G t hG ht _ (actualDyadicRho_smooth j))
  have hW := (eventually_all_finset I).mpr (fun j _=>actualSpatial_actual_cutoff_chain_ae hM G t hG ht _ (actualDyadicWide_smooth j))
  filter_upwards [hF,hW] with x hF hW
  let v:=intrinsicTraceGradient M G x
  let w:=intrinsicTraceGradient M t x
  have hgrad (ρ:ℝ→ℝ) (j:ℤ)
      (h:intrinsicTraceGradient M (fun y=>G y*ρ (t y)) x=ρ (t x)•v+(G x*deriv ρ (t x))•w) :
      ‖intrinsicTraceGradient M (fun y=>G y*ρ (t y)) x‖^2≤
        2*(ρ (t x))^2*‖v‖^2+2*(deriv ρ (t x))^2*(G x^2*‖w‖^2):=by
    rw [h]
    refine (actualSpatial_norm_sum_sq _ _).trans_eq ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
    ring
  have hWideSum : ∑j∈I,actualDyadicWide j (t x)^2≤4:=by
    classical
    let J:=I.filter (fun j=>actualDyadicWide j (t x)≠0)
    have hJ:J.card≤4:=actualDyadicWide_overlap I (t x)
    have hzero (j:ℤ) (hj:j∈I) (hn:j∉J):actualDyadicWide j (t x)^2=0:=by
      have he:actualDyadicWide j (t x)=0:=by by_contra he;exact hn (mem_filter.mpr ⟨hj,he⟩)
      simp [he]
    rw [←sum_subset (show J⊆I from filter_subset _ _) hzero]
    refine (sum_le_sum (g:=fun _=>(1:ℝ)) (fun j _=>by
      exact (pow_le_pow_left₀ (actualDyadicWide_range j (t x)).1 (actualDyadicWide_range j (t x)).2 2).trans_eq (one_pow _))).trans ?_
    simpa using (show (J.card:ℝ)≤4 by exact_mod_cast hJ)
  refine ⟨?_,?_,?_⟩
  · have h0:=sum_le_sum (fun j hj=>hgrad (actualDyadicRho j) j (hF j hj).1)
    refine h0.trans ?_
    have he : (∑j∈I,(2*(actualDyadicRho j (t x))^2*‖v‖^2+
        2*(deriv (actualDyadicRho j) (t x))^2*(G x^2*‖w‖^2))) =
        2*(∑j∈I,(actualDyadicRho j (t x))^2)*‖v‖^2+
        2*(∑j∈I,(deriv (actualDyadicRho j) (t x))^2)*(G x^2*‖w‖^2) := by
      rw [sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum]
    rw [he]
    have h1:=actualDyadicRho_square_sum I (t x)
    have h2: (∑j∈I,deriv (actualDyadicRho j) (t x)^2)≤D:=(hDer I (t x)).1
    have h1' := mul_le_mul_of_nonneg_right h1 (show 0≤2*‖v‖^2 by positivity)
    have h2' := mul_le_mul_of_nonneg_right h2 (show 0≤2*(G x^2*‖w‖^2) by positivity)
    dsimp [C]
    nlinarith [h1',h2',sq_nonneg ‖v‖,mul_nonneg (sq_nonneg (G x)) (sq_nonneg ‖w‖)]
  · have h0:=sum_le_sum (fun j hj=>hgrad (actualDyadicWide j) j (hW j hj).1)
    refine h0.trans ?_
    have he : (∑j∈I,(2*(actualDyadicWide j (t x))^2*‖v‖^2+
        2*(deriv (actualDyadicWide j) (t x))^2*(G x^2*‖w‖^2))) =
        2*(∑j∈I,(actualDyadicWide j (t x))^2)*‖v‖^2+
        2*(∑j∈I,(deriv (actualDyadicWide j) (t x))^2)*(G x^2*‖w‖^2) := by
      rw [sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum]
    rw [he]
    have h2: (∑j∈I,deriv (actualDyadicWide j) (t x)^2)≤D:=(hDer I (t x)).2
    have h1' := mul_le_mul_of_nonneg_right hWideSum (show 0≤2*‖v‖^2 by positivity)
    have h2' := mul_le_mul_of_nonneg_right h2 (show 0≤2*(G x^2*‖w‖^2) by positivity)
    dsimp [C]
    nlinarith [h1',h2',sq_nonneg ‖v‖,mul_nonneg (sq_nonneg (G x)) (sq_nonneg ‖w‖)]
  · intro j hj
    rw [(hW j hj).2,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
    rw [Real.sqrt_sq_eq_abs]

end YauGap.Sampling
