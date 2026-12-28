module

public import YauGap.Limit.CoordinateCover
public import YauGap.Limit.Blowup

/-! # The Euclidean local contradiction from the real Laplacian trace -/

@[expose] public noncomputable section

namespace YauGap.Limit

open MeasureTheory Set Filter Function Metric
open scoped ENNReal Laplacian MeasureTheory ContDiff Topology

variable {n : ℕ}
local notation "Eucl[" n "]" => EuclideanSpace ℝ (Fin (n + 1))

theorem euclideanClosedCube_isCompact (z : Eucl[n]) (r : ℝ) :
    IsCompact (euclideanClosedCube z r) := by
  let f (p : Fin (n + 1) → ℝ) : Eucl[n] := z + WithLp.toLp 2 p
  have hf : Continuous f := continuous_const.add (PiLp.continuous_toLp 2 _)
  have heq : f '' Icc (fun _ => -r) (fun _ => r) = euclideanClosedCube z r := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩ i
      simpa [f, add_sub_cancel_left, PiLp.toLp_apply] using
        (show p i ∈ Icc (-r) r from ⟨hp.1 i, hp.2 i⟩)
    · intro hx
      refine ⟨WithLp.ofLp (x - z), ⟨fun i => (hx i).1, fun i => (hx i).2⟩, ?_⟩
      simp [f, sub_eq_add_neg]
  rw [← heq]
  exact isCompact_Icc.image hf

private theorem cube_weighted_mass_ne_top {D : Set Eucl[n]} {z : Eucl[n]} {r R : ℝ}
    (hR : r < R) (hD : euclideanClosedCube z R ⊆ D)
    (μ : Measure Eucl[n]) [IsLocallyFiniteMeasure μ] {V : Eucl[n] → ℝ} (hv : ContinuousOn V D) :
    μ.withDensity (fun x => ENNReal.ofReal (V x)) (euclideanOpenCube z r) ≠ ⊤ := by
  have hcpt := euclideanClosedCube_isCompact z R
  have hsub : euclideanOpenCube z r ⊆ euclideanClosedCube z R := by
    intro x hx i
    exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  obtain ⟨M, hM⟩ := hcpt.bddAbove_image (hv.mono hD)
  have hU := (euclideanOpenCube_isOpen z r).measurableSet
  rw [withDensity_apply _ hU]
  have hle : (∫⁻ x in euclideanOpenCube z r, ENNReal.ofReal (V x) ∂μ) ≤
      ∫⁻ _ in euclideanOpenCube z r, ENNReal.ofReal M ∂μ :=
    setLIntegral_mono' hU fun x hx =>
      ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem _ (hsub hx)))
  rw [setLIntegral_const] at hle
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hcpt.measure_ne_top
      (measure_mono hsub))) hle

/-- The final Euclidean contradiction with the real distributional Laplacian trace.
The countable cube cover, the transverse measures, and the line kernels are
constructed from the open region and are independent of the tests. -/
theorem no_local_euclidean_blowup
    {U D K : Set Eucl[n]} (hU : IsOpen U) (hD : IsOpen D) (hUD : U ⊆ D)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (μ : Measure Eucl[n]) [Measure.Regular μ] (μi : ℕ → Measure Eucl[n])
    (hweak : LocalWeak D μi μ) (m : ℝ≥0∞) (hm : 0 < m)
    (hmass : ∀ᶠ i in atTop, m ≤ μi i K)
    (w : Eucl[n] → ℝ) (hc : ConcaveOn ℝ D w) (hwm : Measurable w)
    (wi : ℕ → Eucl[n] → ℝ) (hw : TendstoUniformlyOn wi w atTop D)
    (r e : ℕ → ℝ) (hr : ∀ k, 0 < r k) (he : ∀ k, 0 < e k)
    (hr0 : Tendsto r atTop (𝓝 0)) (he0 : Tendsto e atTop (𝓝 0))
    (A : ℕ → ℕ → Set Eucl[n])
    (hbad : ∀ k, ∀ᶠ i in atTop, Exc U D (wi i) (r k) (e k * r k) ≤ᵐ[μi i] A i k)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (C : ℝ≥0∞) (hCfin : C ≠ ⊤)
    (hC : ∀ᶠ i in atTop, (∑ k ∈ Finset.range (N i), μi i (A i k)) ≤ C)
    (V : Eucl[n] → ℝ) (hVm : Measurable V) (hVc : ContinuousOn V D)
    (hV : ∀ x ∈ U, 1 / 2 ≤ V x)
    (htrace : ∀ φ : Eucl[n] → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → (∀ x, φ x ∈ Icc 0 1) →
      (∫ x, V x * φ x ∂μ) = -(∫ x, w x * (Δ φ) x)) : False := by
  have hpos : 0 < μ U := hm.trans_le (hweak.mass_lower hK hU hKU hUD hmass)
  obtain ⟨z, ρ, hρ, hcover⟩ :=
    exists_countable_euclidean_cube_cover hU (nonempty_of_measure_ne_zero hpos.ne')
  let W j := euclideanOpenCube (z j) (ρ j)
  have hrho (j : ℕ) : ρ j < 2 * ρ j := by linarith [(hρ j).1]
  have hWsubset (j : ℕ) : W j ⊆ U := by
    intro x hx
    apply (hρ j).2
    intro i
    exact ⟨by linarith [(hx i).1, (hρ j).1], by linarith [(hx i).2, (hρ j).1]⟩
  have hwide (j : ℕ) : euclideanClosedCube (z j) (2 * ρ j) ⊆ interior D := by
    rw [hD.interior_eq]
    exact (hρ j).2.trans hUD
  let B j := euclideanUnitCubeLineBox (hρ j).1 (hrho j) (hwide j)
  let τ (j : ℕ) (_ : Fin (n + 1)) := euclideanUnitTransverseVolume n (hρ j).1
  have hfin (j : ℕ) : μ.withDensity (fun x => ENNReal.ofReal (V x)) (W j) ≠ ⊤ :=
    cube_weighted_mass_ne_top (hrho j) ((hρ j).2.trans hUD) μ hVc
  have hV' (x : Eucl[n]) (hx : x ∈ U) : (1 / 2 : ℝ≥0∞) ≤ ENNReal.ofReal (V x) := by
    calc
      _ = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hV x hx)
  refine no_local_blowup hU hD hUD hK hKU μ μi hweak m hm hmass w hc hwm wi hw
    r e hr he hr0 he0 A hbad N hN C hCfin hC (fun x => ENNReal.ofReal (V x)) hV'
    W (fun j => euclideanOpenCube_isOpen _ _) hWsubset hcover hfin B τ ?_
  intro j φ hd hcs hs hφ
  exact euclideanUnitCube_trace_of_laplacian (hρ j).1 (hrho j) (hwide j) μ V hVm
    (fun x hx => (by norm_num : 0 ≤ (1 / 2 : ℝ)).trans (hV x (hWsubset j hx)))
    (hfin j) hc hwm hd hcs hs hφ (htrace φ hd hcs (hs.trans (hWsubset j)) hφ)

end YauGap.Limit
