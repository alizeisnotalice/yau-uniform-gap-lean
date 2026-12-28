module

public import YauGap.Limit.SelectedCenterInput
public import YauGap.Limit.ActualMajorantSumEnergy
public import YauGap.Normalization.BandFromTail
public import YauGap.Limit.BulkBandEnergy

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Normalization
open YauGap.Frequency YauGap.Intrinsic YauGap.Sampling

namespace YauGap.Spectral

variable {n:ℕ} {M:Set (E (n+2))}

/-- Exact agreement of the area probability selection normalization
with the actual physical scaled surface area. -/
theorem selectedMeasure_sqrt_area_eq (hM:Hypersurface M) {κ:ℝ} (hκ:0<κ) :
    selectedMeasure (areaProbability M) (Real.sqrt (κ*area M)) 1 =
      ENNReal.ofReal κ • surfaceMeasure M := by
  rw [selectedMeasure_eq_scaled_area hM (q:=1) zero_lt_one]
  unfold selectedAreaFactor
  rw [Real.sq_sqrt (mul_nonneg hκ.le (area_pos hM).le),div_one,mul_div_cancel_right₀ _ (area_pos hM).ne']

/-- Actual mean constant norm of any full surface polynomial filter.
Positive residual powers kill constants; the zero-residual case
preserves the mean up to its scalar polynomial factor. -/
theorem physicalFilter_meanMass_le (hM:Hypersurface M) (hn:0<n)
    {t κ:ℝ} (ht:0<t) (hκ:0<κ) (p a b:ℕ) (u:SmoothPhysicalTrace n) :
    let μ := ENNReal.ofReal κ • surfaceMeasure M
    meanConstantMass μ (physicalFilter hM hn ht p a b u).value ≤
      ((4:ℝ)^p)^2 * meanConstantMass μ u.value := by
  let F := physicalFilter hM hn ht p a b u
  let μ := ENNReal.ofReal κ • surfaceMeasure M
  dsimp only
  by_cases hb:b=0
  · subst b
    have hE : (∫ q,(physicalFilter hM hn ht p a 0 u).value q∂surfaceMeasure M) =
        (4:ℝ)^p * ∫ q,u.value q∂surfaceMeasure M := by
      change (∫ q,(4:ℝ)^p*((SmoothPhysicalTrace.resolvent hM hn ht)^[a] u).value q ∂surfaceMeasure M)=_
      rw [integral_const_mul]
      exact congrArg ((4:ℝ)^p*·) (positivePowerTrace_mean hM hn ht u a)
    unfold meanConstantMass
    rw [integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal hκ.le,smul_eq_mul,smul_eq_mul,hE]
    ring_nf <;> exact le_rfl
  · have he : (∫ q,F.value q∂surfaceMeasure M)=0 := by
      rw [←inner_surfaceL2_one hM F.smooth.continuous]
      exact (centered_iff hM _).mp (physicalFilter_centered hM hn ht p a (Nat.pos_of_ne_zero hb) u)
    change meanConstantMass μ F.value≤_
    unfold meanConstantMass
    rw [show μ=ENNReal.ofReal κ • surfaceMeasure M from rfl,integral_smul_measure,ENNReal.toReal_ofReal hκ.le,
      smul_eq_mul,he,mul_zero,zero_pow (by norm_num:2≠0),zero_div]
    positivity

/-- Uniform boundedness from an actual convergent nonnegative or signed
real sequence; the finite initial prefix is not discarded. -/
theorem selected_real_seq_upper {u:ℕ→ℝ} (h:Tendsto u atTop (𝓝 0)) :
    ∃ A:ℝ,0≤A ∧ ∀i,u i≤A := by
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ h)
  refine ⟨max 0 B,le_max_left _ _,fun i=>?_⟩
  exact (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hB _ (mem_range_self i):|u i|≤B).trans (le_max_right _ _))

/-- Transfer the closed-threshold normalized trace tail to the open
threshold in the actual band estimate. -/
theorem actual_closed_tail_to_open (hM:Hypersurface M) {κ:ℝ}
    (u:SmoothPhysicalTrace n) (c:ℝ) :
    let μ := ENNReal.ofReal κ • surfaceMeasure M
    (∫ q in {q|c < |u.value q|}, |u.value q|^(3/2:ℝ) ∂μ)≤
      ∫ q in {q|c≤ |u.value q|}, |u.value q|^(3/2:ℝ) ∂μ := by
  let μ := ENNReal.ofReal κ • surfaceMeasure M
  have hI : Integrable (fun q=>|u.value q|^(3/2:ℝ)) μ :=
    (surface_integrable_of_continuousOn hM
      (((Real.continuous_rpow_const (q:=(3/2:ℝ)) (by norm_num)).comp u.smooth.continuous.abs).continuousOn)).smul_measure ENNReal.ofReal_ne_top
  exact setIntegral_mono_set hI.integrableOn (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _)
    (Eventually.of_forall fun q hq=>(show c < |u.value q| from hq).le)

/-- The printed intrinsic band energy, for a family of the actual
same-area normalized traces and arbitrary fixed nonzero amplitude
band. The constant is independent of the selected index and total
area, even in the masked branch. -/
theorem actual_scaled_trace_band_uniform (hn:0<n)
    (M:ℕ→Set (E (n+2))) (hM:∀i,Hypersurface (M i))
    (κ:ℕ→ℝ) (hκ:∀i,0<κ i) (F:ℕ→SmoothPhysicalTrace n)
    {c C:ℝ} (hc:0<c) (hC:c≤C)
    {D Q H:ℝ} (hD:0≤D) (hQ:0≤Q) (hH:0≤H)
    (hDef:∀i,centeredIntrinsicDefect (M i) (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) ((n:ℝ)/2) (F i).value≤D)
    (hMean:∀i,meanConstantMass (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) (F i).value≤Q)
    (hTail:∀i,(∫ q in {q|c/2≤ |(F i).value q|}, |(F i).value q|^(3/2:ℝ)
      ∂(ENNReal.ofReal (κ i)•surfaceMeasure (M i)))≤H) :
    ∃ W:ℝ,0≤W ∧ ∀i,(∫ q in {q|c≤ |(F i).value q| ∧ |(F i).value q|≤C},
      ‖surfaceGradient (M i) (F i).value q‖^2 ∂(ENNReal.ofReal (κ i)•surfaceMeasure (M i)))≤W := by
  obtain ⟨W,hW,hBand⟩ := exists_actual_valueBand_bound hn hc hC hD hQ hH
  refine ⟨W,hW,fun i=>?_⟩
  have ha : 0<Real.sqrt (κ i*area (M i)) := Real.sqrt_pos.2 (mul_pos (hκ i) (area_pos (hM i)))
  have hE := hBand (M i) (hM i) (F i).value (F i).smooth _ 1 ha zero_lt_one
  dsimp only at hE
  rw [selectedMeasure_sqrt_area_eq (hM i) (hκ i)] at hE
  exact hE (hDef i) (hMean i) ((actual_closed_tail_to_open (hM i) (κ:=κ i) (F i) (c/2)).trans (hTail i))

variable {S:ℕ→Set (E (n+2))} {hS:∀i,Hypersurface (S i)}

/-- The original five adjacent full traces, including any fixed
positive-residual transition and general fixed P/R polynomial powers,
have their actual intrinsic band estimates on the SAME selected
surface measure. -/
theorem selectedFilter_intrinsic_band_bound (P:SelectedPhysicalData S hS) (hn:0<n)
    (p a b:ℕ) {c C:ℝ} (hc:0<c) (hC:c≤C) :
    ∃ W:ℝ,0≤W ∧ ∀i,
      let F := physicalFilter (hS (P.k i)) hn (div_pos (P.hσ i) (P.hκ i)) p a b (P.u i)
      (∫ q in {q|c≤ |F.value q| ∧ |F.value q|≤C},
        ‖surfaceGradient (S (P.k i)) F.value q‖^2 ∂(ENNReal.ofReal (P.κ i)•surfaceMeasure (S (P.k i))))≤W := by
  obtain ⟨D,hD,hDB⟩ := selected_real_seq_upper P.defect_zero
  obtain ⟨Q,hQ,hQB⟩ := selected_real_seq_upper P.mean_zero
  obtain ⟨H,hH,hHB⟩ := selectedFilter_tail P hn p a b (c/2) (by positivity)
  let R := ((4:ℝ)^p)^2
  exact actual_scaled_trace_band_uniform hn (fun i=>S (P.k i)) (fun i=>hS (P.k i)) P.κ P.hκ
    (fun i=>physicalFilter (hS (P.k i)) hn (div_pos (P.hσ i) (P.hκ i)) p a b (P.u i))
    hc hC (D:=R*D) (Q:=R*Q) (H:=H) (by positivity) (by positivity) hH.le
    (fun i=>(physicalFilter_scaled_defect_contract (hS (P.k i)) hn (div_pos (P.hσ i) (P.hκ i)) (P.hκ i) p a b (P.u i)).trans
      (mul_le_mul_of_nonneg_left (hDB i) (sq_nonneg _)))
    (fun i=>(physicalFilter_meanMass_le (hS (P.k i)) hn (div_pos (P.hσ i) (P.hκ i)) (P.hκ i) p a b (P.u i)).trans
      (mul_le_mul_of_nonneg_left (hQB i) (sq_nonneg _))) hHB

/-- The genuine positive sum H has the same fixed-band intrinsic
bound, with the original bounded majorant defect and mean costs. -/
theorem selectedH_intrinsic_band_bound (P:SelectedPhysicalData S hS) (hn:0<n)
    {c C:ℝ} (hc:0<c) (hC:c≤C) :
    ∃ W:ℝ,0≤W ∧ ∀i,
      let F := selectedPositiveH P hn i
      (∫ q in {q|c≤ |F.value q| ∧ |F.value q|≤C},
        ‖surfaceGradient (S (P.k i)) F.value q‖^2 ∂(ENNReal.ofReal (P.κ i)•surfaceMeasure (S (P.k i))))≤W := by
  obtain ⟨D,hD,hDB⟩ := P.majorant_bounded
  obtain ⟨H,hH,hHB⟩ := selectedPositiveH_tail P hn (c/2) (by positivity)
  let R := ((Finset.Icc (n+6) (2*(n+8))).card:ℝ)^2
  exact actual_scaled_trace_band_uniform hn (fun i=>S (P.k i)) (fun i=>hS (P.k i)) P.κ P.hκ
    (selectedPositiveH P hn) hc hC (D:=R*D) (Q:=R*D) (H:=H) (by positivity) (by positivity) hH.le
    (fun i=>(positivePowerSum_defect (hS (P.k i)) hn (div_pos (P.hσ i) (P.hκ i)) (P.hκ i) (P.H i) (n+6) (2*(n+8))).trans
      (mul_le_mul_of_nonneg_left (hDB i).1 (sq_nonneg _)))
    (fun i=>by
      change meanConstantMass _ (positivePowerSum (hS (P.k i)) hn (div_pos (P.hσ i) (P.hκ i)) (P.H i) (n+6) (2*(n+8))).value ≤ R*D
      rw [positivePowerSum_meanMass _ _ _ (P.hκ i).le]
      exact mul_le_mul_of_nonneg_left (hDB i).2 (sq_nonneg _)) hHB

end YauGap.Spectral
