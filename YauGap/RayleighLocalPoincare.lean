module

public import YauGap.RayleighChartMeasure
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public noncomputable section

open scoped ContDiff ENNReal InnerProductSpace MeasureTheory NNReal Topology
open Filter MeasureTheory Set

namespace YauGap

variable {n : ℕ} {M : Set (E (n + 2))} {U : Set (E n)} {X : E n → E (n + 2)}

/-- The Euclidean local inequality needed to transfer control of pairwise oscillation
to the surface. -/
def BallOscillationBound (n : ℕ) : Prop :=
  ∀ {u : E n} {r : ℝ} {U : Set (E n)}, 0 < r → IsOpen U → Metric.closedBall u r ⊆ U →
    ∀ g : E n → ℝ, ContDiffOn ℝ 1 g U →
      (∫ y in Metric.ball u r, ∫ z in Metric.ball u r, (g y - g z) ^ 2 ∂volume ∂volume) ≤
        (4 * (2 : ℝ) ^ n * r ^ 2 * (volume : Measure (E n)).real (Metric.ball u r)) *
          ∫ y in Metric.ball u r, ‖fderiv ℝ g y‖ ^ 2 ∂volume

theorem norm_chart_fderiv_le (hpatch : Patch M U X) {u : E n} (hu : u ∈ U)
    {f : E (n + 2) → ℝ} (hf : DifferentiableAt ℝ f (X u)) :
    ‖fderiv ℝ (f ∘ X) u‖ ≤ ‖fderiv ℝ X u‖ * ‖surfaceGradient M f (X u)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  rw [← inner_surfaceGradient_chartDiff hpatch hu hf v, Real.norm_eq_abs]
  calc
    |⟪surfaceGradient M f (X u), fderiv ℝ X u v⟫_ℝ| ≤
        ‖surfaceGradient M f (X u)‖ * ‖fderiv ℝ X u v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖surfaceGradient M f (X u)‖ * (‖fderiv ℝ X u‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((fderiv ℝ X u).le_opNorm v) (norm_nonneg _)
    _ = _ := by ring

private theorem prod_smul_self {F : Type*} [MeasurableSpace F] {μ : Measure F} [IsFiniteMeasure μ]
    {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    (a • μ).prod (a • μ) = a ^ 2 • μ.prod μ := by
  let : IsFiniteMeasure (a • μ) := μ.smul_finite ha
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, pow_two]

private theorem integrable_double_diff_surface (hM : Hypersurface M) {f : E (n + 2) → ℝ}
    (hf : Continuous f) :
    Integrable (fun p : E (n + 2) × E (n + 2) => (f p.1 - f p.2) ^ 2)
      ((surfaceMeasure M).prod (surfaceMeasure M)) := by
  let σ := surfaceMeasure M
  let : IsFiniteMeasure σ := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hσ : σ.restrict M = σ :=
    Measure.restrict_restrict_of_subset (Subset.rfl : M ⊆ M)
  have hK : Continuous (fun p : E (n + 2) × E (n + 2) => (f p.1 - f p.2) ^ 2) :=
    ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).pow 2
  have hi := hK.continuousOn.integrableOn_compact (μ := σ.prod σ) (hM.1.prod hM.1)
  change Integrable _ ((σ.prod σ).restrict (M ×ˢ M)) at hi
  rwa [← Measure.prod_restrict, hσ] at hi

set_option maxHeartbeats 600000 in
private theorem chart_double_integral_le (hM : Hypersurface M)
    {f : E (n + 2) → ℝ} (hf : Continuous f) {B : Set (E n)} {O : Set (E (n + 2))}
    {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    [IsFiniteMeasure ((volume : Measure (E n)).restrict B)]
    (hXae : AEMeasurable X ((volume : Measure (E n)).restrict B))
    (hle : (surfaceMeasure M).restrict O ≤ a • Measure.map X ((volume : Measure (E n)).restrict B))
    (hge : Measure.map X ((volume : Measure (E n)).restrict B) ≤ b • (surfaceMeasure M).restrict O) :
    (∫ y in O, ∫ z in O, (f y - f z) ^ 2 ∂surfaceMeasure M ∂surfaceMeasure M) ≤
      a.toReal ^ 2 * ∫ y in B, ∫ z in B, (f (X y) - f (X z)) ^ 2 ∂volume ∂volume := by
  let σ := surfaceMeasure M
  let μ := σ.restrict O
  let β := (volume : Measure (E n)).restrict B
  let ν := Measure.map X β
  let K (p : E (n + 2) × E (n + 2)) := (f p.1 - f p.2) ^ 2
  let : IsFiniteMeasure σ := surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure (a • ν) := ν.smul_finite ha
  let : IsFiniteMeasure (b • μ) := μ.smul_finite hb
  have hμ : Integrable K (μ.prod μ) :=
    (integrable_double_diff_surface hM hf).mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  have hle' : μ.prod μ ≤ a ^ 2 • ν.prod ν := by
    rw [← prod_smul_self ha]
    exact Measure.prod_mono hle hle
  have hge' : ν.prod ν ≤ b ^ 2 • μ.prod μ := by
    rw [← prod_smul_self hb]
    exact Measure.prod_mono hge hge
  have hν : Integrable K (ν.prod ν) :=
    (hμ.smul_measure (by rw [pow_two]; exact ENNReal.mul_ne_top hb hb)).mono_measure hge'
  have hrel := integral_mono_measure hle' (Eventually.of_forall fun p => sq_nonneg _)
    (hν.smul_measure (by rw [pow_two]; exact ENNReal.mul_ne_top ha ha))
  rw [integral_smul_measure, ENNReal.toReal_pow, smul_eq_mul] at hrel
  have hmap : ν.prod ν = Measure.map (Prod.map X X) (β.prod β) :=
    Measure.map_prod_map_of_aemeasurable β β hXae hXae
  have hXX : AEMeasurable (Prod.map X X) (β.prod β) := hXae.prodMap hXae
  have hνmap : Integrable K (Measure.map (Prod.map X X) (β.prod β)) := hmap ▸ hν
  have hpair :
      (∫ p, K p ∂ν.prod ν) = ∫ y in B, ∫ z in B, (f (X y) - f (X z)) ^ 2 ∂volume ∂volume := by
    rw [hmap, integral_map hXX hνmap.aestronglyMeasurable]
    exact integral_prod (K ∘ Prod.map X X) (hνmap.comp_aemeasurable hXX)
  rw [hpair] at hrel
  exact (le_of_eq (integral_prod K hμ).symm).trans hrel

set_option maxHeartbeats 600000 in
private theorem chart_energy_le (hM : Hypersurface M) (hpatch : Patch M U X)
    {f : E (n + 2) → ℝ} (hf : ContDiff ℝ 1 f) {B : Set (E n)} {O : Set (E (n + 2))}
    {b : ℝ≥0∞} (hb : b ≠ ⊤) (hB : MeasurableSet B) (hBU : B ⊆ U)
    (hXae : AEMeasurable X ((volume : Measure (E n)).restrict B))
    (hge : Measure.map X ((volume : Measure (E n)).restrict B) ≤ b • (surfaceMeasure M).restrict O)
    {L : ℝ} (hbound : ∀ u ∈ B, ‖fderiv ℝ X u‖ ≤ L)
    (hint : Integrable (fun u => ‖fderiv ℝ (f ∘ X) u‖ ^ 2) ((volume : Measure (E n)).restrict B)) :
    (∫ u in B, ‖fderiv ℝ (f ∘ X) u‖ ^ 2 ∂volume) ≤
      L ^ 2 * b.toReal * dirichletEnergy M f := by
  let σ := surfaceMeasure M
  let μ := σ.restrict O
  let β := (volume : Measure (E n)).restrict B
  let ν := Measure.map X β
  let H (y : E (n + 2)) := ‖surfaceGradient M f y‖ ^ 2
  have hσ : Integrable H σ := integrable_surfaceGradient_sq hM hf
  have hμ : Integrable H μ := hσ.mono_measure Measure.restrict_le_self
  have hν : Integrable H ν := (hμ.smul_measure hb).mono_measure hge
  have hcomp : Integrable (H ∘ X) β := hν.comp_aemeasurable hXae
  have hdiffsq : ∀ᵐ u ∂β, ‖fderiv ℝ (f ∘ X) u‖ ^ 2 ≤ L ^ 2 * H (X u) := by
    filter_upwards [ae_restrict_mem hB] with u hu
    have h := norm_chart_fderiv_le hpatch (hBU hu) (hf.differentiable_one (X u))
    have hn : ‖fderiv ℝ (f ∘ X) u‖ ≤ L * ‖surfaceGradient M f (X u)‖ :=
      h.trans (mul_le_mul_of_nonneg_right (hbound u hu) (norm_nonneg _))
    have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
    simpa only [mul_pow, H] using hp
  have hνmono := integral_mono_measure hge (Eventually.of_forall fun y => sq_nonneg ‖surfaceGradient M f y‖)
    (hμ.smul_measure hb)
  rw [integral_smul_measure, smul_eq_mul] at hνmono
  have hμmono : (∫ y, H y ∂μ) ≤ ∫ y, H y ∂σ :=
    integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => sq_nonneg _) hσ
  calc
    _ ≤ ∫ u, L ^ 2 * H (X u) ∂β := integral_mono_ae hint (hcomp.const_mul _) hdiffsq
    _ = L ^ 2 * (∫ y, H y ∂ν) := by
      rw [integral_const_mul]
      congr 1
      exact (integral_map hXae hν.aestronglyMeasurable).symm
    _ ≤ L ^ 2 * (b.toReal * ∫ y, H y ∂μ) := mul_le_mul_of_nonneg_left hνmono (sq_nonneg _)
    _ ≤ L ^ 2 * (b.toReal * ∫ y, H y ∂σ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμmono ENNReal.toReal_nonneg) (sq_nonneg _)
    _ = _ := by rw [mul_assoc]; rfl

set_option maxHeartbeats 900000 in
/-- A Euclidean ball oscillation inequality transfers to an ambient open neighborhood of every
point of a compact regularly charted hypersurface. The coefficient is independent of the test. -/
theorem exists_surface_local_poincare (hM : Hypersurface M) (hEuclidean : BallOscillationBound n) :
    ∀ x ∈ M, ∃ O : Set (E (n + 2)), IsOpen O ∧ x ∈ O ∧ ∃ C > 0,
      ∀ f : E (n + 2) → ℝ, ContDiff ℝ ∞ f →
        (∫ y in O, ∫ z in O, (f y - f z) ^ 2 ∂surfaceMeasure M ∂surfaceMeasure M) ≤
          C * dirichletEnergy M f := by
  intro x hx
  obtain ⟨U, X, hpatch, u, hu, rfl⟩ := hM.2.2.2.1 x hx
  obtain ⟨s, hs, hSU, A, D, hcompare⟩ := exists_chart_area_comparison hM.1.measurableSet hpatch hu
  let r : ℝ := s / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hclosed : Metric.closedBall u r ⊆ Metric.ball u s :=
    Metric.closedBall_subset_ball (by dsimp [r]; linarith)
  let B := Metric.ball u r
  have hBs : B ⊆ Metric.ball u s := Metric.ball_subset_closedBall.trans hclosed
  have hBU : B ⊆ U := hBs.trans hSU
  have hclosedU : Metric.closedBall u r ⊆ U := hclosed.trans hSU
  obtain ⟨O, hO, huO, himage⟩ := exists_open_of_patch_ball hpatch hr hBU
  have himageM : X '' B ⊆ M := himage ▸ inter_subset_left
  have hrestrict : (surfaceMeasure M).restrict O = (surfaceMeasure M).restrict (X '' B) := by
    rw [surfaceMeasure, Measure.restrict_restrict hO.measurableSet,
      Measure.restrict_restrict_of_subset himageM, inter_comm O M, ← himage]
  let β := (volume : Measure (E n)).restrict B
  let ν := Measure.map X β
  let μ := (surfaceMeasure M).restrict O
  let a : ℝ≥0∞ := (A : ℝ≥0∞) ^ n
  let b : ℝ≥0∞ := (D : ℝ≥0∞) ^ n
  have ha : a ≠ ⊤ := by dsimp [a]; rw [← ENNReal.coe_pow]; exact ENNReal.coe_ne_top
  have hb : b ≠ ⊤ := by dsimp [b]; rw [← ENNReal.coe_pow]; exact ENNReal.coe_ne_top
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hXcont : ContinuousOn X B := hpatch.2.1.continuousOn.mono hBU
  have hXae : AEMeasurable X β := hXcont.aemeasurable hB
  have hc : μ ≤ a • ν ∧ ν ≤ b • μ := by
    dsimp only [μ]
    rw [hrestrict]
    exact chart_measure_comparison hB hXcont (fun _ hsub => hcompare _ (hsub.trans hBs))
  let : IsFiniteMeasure β :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have hDX := hpatch.2.1.continuousOn_fderiv_of_isOpen hpatch.1 (by simp)
  obtain ⟨q, _, hqmax⟩ := (isCompact_closedBall (x := u) (r := r)).exists_isMaxOn
    ⟨u, Metric.mem_closedBall_self hr.le⟩ (hDX.norm.mono hclosedU)
  let L := ‖fderiv ℝ X q‖
  have hbound (v : E n) (hv : v ∈ B) : ‖fderiv ℝ X v‖ ≤ L :=
    hqmax (Metric.ball_subset_closedBall hv)
  let K := 4 * (2 : ℝ) ^ n * r ^ 2 * (volume : Measure (E n)).real B
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 0 ≤ a.toReal ^ 2 * K * (L ^ 2 * b.toReal) := by positivity
  refine ⟨O, hO, huO, 1 + a.toReal ^ 2 * K * (L ^ 2 * b.toReal), by linarith, ?_⟩
  intro f hf
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hpull : ContDiffOn ℝ 1 (f ∘ X) U := hf1.comp_contDiffOn (hpatch.2.1.of_le (by simp))
  have hgrad : ContinuousOn (fun v => ‖fderiv ℝ (f ∘ X) v‖ ^ 2) U :=
    (hpull.continuousOn_fderiv_of_isOpen hpatch.1 le_rfl).norm.pow 2
  have hint : Integrable (fun v => ‖fderiv ℝ (f ∘ X) v‖ ^ 2) β :=
    ((hgrad.mono hclosedU).integrableOn_compact (isCompact_closedBall u r)).mono_set
      Metric.ball_subset_closedBall
  have hlocal := hEuclidean hr hpatch.1 hclosedU (f ∘ X) hpull
  calc
    _ ≤ a.toReal ^ 2 * ∫ y in B, ∫ z in B, (f (X y) - f (X z)) ^ 2 ∂volume ∂volume :=
      chart_double_integral_le hM hf.continuous ha hb hXae hc.1 hc.2
    _ ≤ a.toReal ^ 2 * (K * ∫ v in B, ‖fderiv ℝ (f ∘ X) v‖ ^ 2 ∂volume) :=
      mul_le_mul_of_nonneg_left hlocal (sq_nonneg _)
    _ ≤ a.toReal ^ 2 * (K * (L ^ 2 * b.toReal * dirichletEnergy M f)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (chart_energy_le hM hpatch hf1 hb hB hBU hXae hc.2 hbound hint) hK) (sq_nonneg _)
    _ = (a.toReal ^ 2 * K * (L ^ 2 * b.toReal)) * dirichletEnergy M f := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (dirichletEnergy_nonneg M f)

end YauGap
