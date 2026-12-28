module

public import YauGap.Sampling.ActualSpatialCutoffValueBudget

/-! # Uniform actual selected value-gate mass and intrinsic energy -/

@[expose] public noncomputable section
open Filter Function MeasureTheory Finset Set
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Rotation YauGap.Normalization YauGap.Spectral YauGap.Limit YauGap.Frequency
variable {n:ℕ}
set_option maxHeartbeats 1000000

theorem actualSpatial_band_mass_of_tail {X:Type*} [MeasurableSpace X]
    (μ:Measure X) [IsFiniteMeasure μ] (f:X→ℝ) (hf:Measurable f)
    (hI:Integrable (fun x=>|f x|^(3/2:ℝ)) μ) {c:ℝ} (hc:0<c) :
    μ.real {x|c≤|f x|}≤(∫ x in {x|c≤|f x|},|f x|^(3/2:ℝ)∂μ)/(c^(3/2:ℝ)) := by
  let S:={x|c≤|f x|}
  have hS:MeasurableSet S:=by
    have hfm : Measurable (fun x=>|f x|):=by simpa only [Real.norm_eq_abs] using hf.norm
    exact measurableSet_le measurable_const hfm
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hc _)).2
  have he:(∫ x in S,c^(3/2:ℝ)∂μ)=μ.real S*c^(3/2:ℝ):=by simp [measureReal_def,Measure.restrict_apply,smul_eq_mul]
  rw [←he]
  apply setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hI.integrableOn hS
  intro x hx
  exact Real.rpow_le_rpow hc.le hx (by norm_num)

/-- The gate uses the exact selected smooth traces f,H,z, with H the
actual positive resolvent sum. Uniform constants are no longer
postulated as an independent physical input. -/
theorem actualSpatial_selectedGate_budget {M:ℕ→Set (E (n+2))} {hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM) (hn:0<n) {K δ α β:ℝ}
    (hK:0<K) (hδ:0<δ) (hαβ:α<β) (hβ:β<1):
    ∃ W:ℝ,0<W∧∀ {Λ c₀ B:ℝ} (hB:0≤B) (i:ℕ)
      (D:ActualSelectedCenter P hn K Λ c₀ δ B i),
      let Q:=P.filtered hn
      let G:=fun x=>actualSpatialValueGate K δ α β (Q.f i x) ((selectedPositiveH P hn i).value x) (D.z x)
      ContDiff ℝ ∞ G ∧ (∀x,0≤G x∧G x≤1)∧
      (Q.area i).real (Q.M i∩support G)≤W∧
      (∫x,‖intrinsicTraceGradient (Q.M i) G x‖^2∂Q.area i)≤W*(1+B) := by
  let Q:=P.filtered hn
  let C₀:ℝ:=(4:ℝ)^(n+8)*(2:ℝ)^(n+10)
  have hC₀:0<C₀:=by dsimp [C₀];positivity
  let c:ℝ:=1/(4*C₀)
  have hc:0<c:=by dsimp [c];positivity
  obtain ⟨A,hA,HA⟩:=actualSpatialValueGate_budget (n:=n) hK hδ hαβ hβ
  obtain ⟨Bf,hBf,HBf⟩:=selectedF_intrinsic_bands P hn
  obtain ⟨Bh,hBh,HBh⟩:=selectedH_intrinsic_band_bound P hn hc (le_max_right (4*K) c)
  obtain ⟨T,hT,HT⟩:=selectedFilter_tail P hn (n+8) (n+8) (n+8) (1/4) (by norm_num)
  let L:=T/((1/4:ℝ)^(3/2:ℝ))
  have hL:0≤L:=by dsimp [L];positivity
  let W:=1+L+A*(Bf+Bh+1)
  have hW:0<W:=by dsimp [W];positivity
  refine ⟨W,hW,?_⟩
  intro Λ c₀ B hB i D
  dsimp only
  let h:=(selectedPositiveH P hn i).value
  let z:=D.z
  let f:=Q.f i
  let μ:=Q.area i
  let G:=fun x=>actualSpatialValueGate K δ α β (f x) (h x) (z x)
  letI : IsFiniteMeasure μ:=Q.area_finite i
  have hf:ContDiff ℝ ∞ f:=Q.hf i
  have hh:ContDiff ℝ ∞ h:=(selectedPositiveH P hn i).smooth
  have hz:ContDiff ℝ ∞ z:=D.hz
  have hMajor:∀x∈Q.M i,|f x|≤(1/(4*c))*h x:=by
    intro x hx
    have H:=five_physicalFilters_trace_majorant (Q.hM i) hn (div_pos (P.hσ i) (P.hκ i))
      (P.u i) (P.H i) (fun y _=>P.majorant i y) x hx
    have he:1/(4*c)=C₀:=by dsimp [c];field_simp [hC₀.ne']
    rw [he]
    exact H.2.2.2.1
  have hG:=actualSpatialValueGate_smooth K δ α β f h z hf hh hz
  have hRange (x:E (n+2)):0≤G x∧G x≤1:=actualSpatialValueGate_range _ _ _ _ _ _ _
  have hA' := HA (Q.hM i) (ENNReal.ofReal (Q.κ i)) ENNReal.ofReal_ne_top f h z hf hh hz hc hMajor
  have hμ : μ=ENNReal.ofReal (Q.κ i)•surfaceMeasure (Q.M i):=rfl
  have hSupport : Q.M i∩support G⊆{x|(1/4:ℝ)≤|f x|}:=by
    intro x hx
    have hs:=hA'.1 x hx.1 hx.2
    exact (show (1/4:ℝ)≤f x from hs.1.1).trans (le_abs_self _)
  have hInt : Integrable (fun x=>|f x|^(3/2:ℝ)) μ :=
    (surface_integrable_of_continuousOn (Q.hM i)
      (((Real.continuous_rpow_const (q:=(3/2:ℝ)) (by norm_num)).comp hf.continuous.abs).continuousOn)).smul_measure ENNReal.ofReal_ne_top
  have hMass : μ.real (Q.M i∩support G)≤L:=by
    refine (measureReal_mono hSupport (measure_ne_top _ _)).trans
      ((actualSpatial_band_mass_of_tail μ f hf.continuous.measurable hInt (by norm_num : (0:ℝ)<1/4)).trans ?_)
    exact div_le_div_of_nonneg_right (HT i) (by positivity)
  have hZ : (∫x,‖surfaceGradient (Q.M i) z x‖^2∂μ)≤B:=by
    change (∫x,‖surfaceGradient (Q.M i) z x‖^2∂(ENNReal.ofReal (P.κ i)•surfaceMeasure (Q.M i)))≤B
    rw [integral_smul_measure,ENNReal.toReal_ofReal (P.hκ i).le,smul_eq_mul,←dirichletEnergy,
      ←surfaceGradientL2_norm_sq (Q.hM i) (hz.of_le (by simp))]
    exact D.grad_z
  have hEnergy:(∫x,‖surfaceGradient (Q.M i) G x‖^2∂μ)≤A*(Bf+Bh+B):=
    hA'.2.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (HBf i).2 (HBh i)) hZ) hA.le)
  have hOn:∀ᵐ x∂μ,x∈Q.M i:=Measure.ae_smul_measure (ae_restrict_mem (Q.hM i).1.measurableSet) _
  have hGrad : (∫x,‖intrinsicTraceGradient (Q.M i) G x‖^2∂μ) =
      ∫x,‖surfaceGradient (Q.M i) G x‖^2∂μ:=by
    apply integral_congr_ae
    filter_upwards [hOn] with x hx
    rw [actualSpatial_intrinsic_smooth_eq (Q.hM i) hG hx]
  refine ⟨hG,hRange,hMass.trans (by dsimp [W];linarith [mul_pos hA (show 0<Bf+Bh+1 by linarith)]),?_⟩
  rw [hGrad]
  have hAB : 0≤A*(Bf+Bh):=by positivity
  exact hEnergy.trans (by dsimp [W];nlinarith [mul_nonneg hA.le hB,mul_nonneg hAB hB,mul_nonneg hL hB])

end YauGap.Sampling
