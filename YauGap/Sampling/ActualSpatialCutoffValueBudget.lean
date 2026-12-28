module

public import YauGap.Sampling.ActualSpatialCutoffValueEnergy
public import YauGap.Limit.SelectedWiderContactRegion

/-! # Actual value-gate energy on the same selected physical sequence -/

@[expose] public noncomputable section
open Filter Function MeasureTheory Finset Set
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Rotation YauGap.Normalization YauGap.Spectral YauGap.Limit YauGap.Frequency
variable {n:ℕ}
set_option maxHeartbeats 1000000

theorem actualSpatial_surfaceGradient_zero {M:Set (E (n+2))} {G:E (n+2)→ℝ} {x:E (n+2)}
    (h:∀y,0≤G y) (hx:G x=0) : surfaceGradient M G x=0 := by
  have hL:IsLocalMin G x:=Eventually.of_forall (fun y=>by rw [hx];exact h y)
  unfold surfaceGradient gradient
  rw [hL.fderiv_eq_zero,map_zero,map_zero]

theorem actualSpatialValueGate_budget {K δ α β:ℝ} (hK:0<K) (hδ:0<δ) (hαβ:α<β) (hβ:β<1):
    ∃ C:ℝ,0<C ∧ ∀{M:Set (E (n+2))} (hM:Hypersurface M) (a:ℝ≥0∞) (ha:a≠⊤)
      (f h z:E (n+2)→ℝ) (hf:ContDiff ℝ ∞ f) (hh:ContDiff ℝ ∞ h) (hz:ContDiff ℝ ∞ z)
      {c:ℝ} (hc:0<c) (hMajor:∀x∈M,|f x|≤(1/(4*c))*h x),
      let μ:=a•surfaceMeasure M
      let G:=fun x=>actualSpatialValueGate K δ α β (f x) (h x) (z x)
      let Sf:={x|f x∈Icc (1/4:ℝ) 4}
      let Sh:={x|c≤|h x|∧|h x|≤max (4*K) c}
      (∀x∈M,G x≠0→x∈Sf∩Sh) ∧
      (∫ x,‖surfaceGradient M G x‖^2∂μ)≤C*((∫x in Sf,‖surfaceGradient M f x‖^2∂μ)+
        (∫x in Sh,‖surfaceGradient M h x‖^2∂μ)+(∫x,‖surfaceGradient M z x‖^2∂μ)) := by
  obtain ⟨C,hC,H⟩:=actualSpatialValueGate_grad_bound (n:=n) hK hδ hαβ
  refine ⟨C,hC,?_⟩
  intro M hM a ha f h z hf hh hz c hc hMajor
  dsimp only
  let μ:=a•surfaceMeasure M
  let G:=fun x=>actualSpatialValueGate K δ α β (f x) (h x) (z x)
  let Sf:={x|f x∈Icc (1/4:ℝ) 4}
  let Sh:={x|c≤|h x|∧|h x|≤max (4*K) c}
  have hSf:MeasurableSet Sf:=isClosed_Icc.measurableSet.preimage hf.continuous.measurable
  have hhm:Measurable (fun x=>|h x|):=by simpa only [Real.norm_eq_abs] using hh.continuous.measurable.norm
  have hSh:MeasurableSet Sh:=(measurableSet_le measurable_const hhm).inter
    (measurableSet_le hhm measurable_const)
  have hS (x:E (n+2)) (hx:x∈M) (hG:G x≠0):x∈Sf∩Sh:=by
    have hB:=actualSpatialValueGate_nonzero hαβ hG
    have hOut:∀j,actualSpatialScores K δ (f x) (h x) (z x) j<1:=fun j=>(hB j).trans hβ
    obtain ⟨h₁,h₂,h₃,h₄⟩:=(actualSpatialScores_outer hK hδ).mp hOut
    have hmaj:=hMajor x hx
    rw [abs_of_pos (by linarith :0<f x)] at hmaj
    have hL:c≤h x:=by
      have he:=mul_le_mul_of_nonneg_left hmaj (show 0≤4*c by positivity)
      have hcan:4*c*(1/(4*c)*h x)=h x:=by field_simp
      rw [hcan] at he
      nlinarith [mul_nonneg hc.le (sub_nonneg.mpr h₁.le)]
    refine ⟨⟨h₁.le,h₂.le⟩,?_⟩
    change c≤|h x|∧|h x|≤max (4*K) c
    rw [abs_of_nonneg (hc.le.trans hL)]
    exact ⟨hL,h₃.le.trans (le_max_left _ _)⟩
  refine ⟨hS,?_⟩
  have hGs:=actualSpatialValueGate_smooth K δ α β f h z hf hh hz
  have hiF:Integrable (fun x=>‖surfaceGradient M f x‖^2) μ:=
    (integrable_surfaceGradient_sq hM (hf.of_le (by simp))).smul_measure ha
  have hiH:Integrable (fun x=>‖surfaceGradient M h x‖^2) μ:=
    (integrable_surfaceGradient_sq hM (hh.of_le (by simp))).smul_measure ha
  have hiZ:Integrable (fun x=>‖surfaceGradient M z x‖^2) μ:=
    (integrable_surfaceGradient_sq hM (hz.of_le (by simp))).smul_measure ha
  have hiG:Integrable (fun x=>‖surfaceGradient M G x‖^2) μ:=
    (integrable_surfaceGradient_sq hM (hGs.of_le (by simp))).smul_measure ha
  have hDom : ∀ᵐ x∂μ,‖surfaceGradient M G x‖^2≤
      C*(Sf.indicator (fun y=>‖surfaceGradient M f y‖^2) x+
        Sh.indicator (fun y=>‖surfaceGradient M h y‖^2) x+‖surfaceGradient M z x‖^2):=by
    have hOn:∀ᵐ x∂μ,x∈M:=Measure.ae_smul_measure (ae_restrict_mem hM.1.measurableSet) a
    filter_upwards [hOn] with x hx
    by_cases hG:G x=0
    · rw [actualSpatial_surfaceGradient_zero (fun y=>(actualSpatialValueGate_range K δ α β (f y) (h y) (z y)).1) hG,
        norm_zero,zero_pow (by norm_num : 2≠0)]
      apply mul_nonneg hC.le
      exact add_nonneg (add_nonneg (indicator_nonneg (fun _ _=>sq_nonneg _) x) (indicator_nonneg (fun _ _=>sq_nonneg _) x)) (sq_nonneg _)
    · have hs:=hS x hx hG
      rw [indicator_of_mem hs.1,indicator_of_mem hs.2]
      exact H M f h z hf hh hz x
  let F:=Sf.indicator (fun y=>‖surfaceGradient M f y‖^2)
  let H₁:=Sh.indicator (fun y=>‖surfaceGradient M h y‖^2)
  have hI := integral_mono_ae hiG ((((hiF.indicator hSf).add (hiH.indicator hSh)).add hiZ).const_mul C) hDom
  rw [integral_const_mul,integral_add' ((hiF.indicator hSf).add (hiH.indicator hSh)) hiZ,
    integral_add' (hiF.indicator hSf) (hiH.indicator hSh),integral_indicator hSf,integral_indicator hSh] at hI
  exact hI

end YauGap.Sampling
