module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Metric Real Set

namespace YauGap.Rotation

noncomputable section

/-- The number of independent entries above the diagonal in the stabilizer of a unit vector. -/
def fiberDim (n : ℕ) : ℕ := (n + 1).choose 2

/-- The number of independent entries above the diagonal for the full rotation group. -/
def rotationDim (n : ℕ) : ℕ := (n + 2).choose 2

theorem rotationDim_eq (n : ℕ) : rotationDim n = fiberDim n + (n + 1) := by
  simp [rotationDim, fiberDim, Nat.choose_succ_succ, add_comm]

theorem fiberDim_half (n : ℕ) : (fiberDim n : ℝ) / 2 = (n : ℝ) * (n + 1) / 4 := by
  have h : fiberDim n * 2 = (n + 1) * n := by
    rw [fiberDim, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1) n,
      Nat.div_two_mul_two_of_even (Nat.even_mul_succ_self n)]
  have h' : (fiberDim n : ℝ) * 2 = ((n : ℝ) + 1) * n := by exact_mod_cast h
  linarith

/-- The compact edge weight in the scalar part of Lemma 5.1. -/
def edgeWeight (n : ℕ) (v : ℝ) : ℝ := (max (1 - v) 0) ^ ((n : ℝ) * (n + 1) / 4)

/-- Conversion of the radius of the stabilizer section to the boundary weight. -/
theorem fiber_volume_ratio (n : ℕ) {t l : ℝ} (hl : 0 ≤ l) (hlt : l < t) :
    let R := √(t ^ 2 - l ^ 2)
    let a := (n : ℝ) * (n + 1) / 4
    edgeWeight n (l / t) / t ^ (n + 1) ≤ R ^ fiberDim n / t ^ rotationDim n ∧
      R ^ fiberDim n / t ^ rotationDim n ≤
        2 ^ a * (edgeWeight n (l / t) / t ^ (n + 1)) := by
  dsimp only
  have ht : 0 < t := hl.trans_lt hlt
  have hv : 0 ≤ l / t := div_nonneg hl ht.le
  have hv' : l / t < 1 := (div_lt_one ht).2 hlt
  have hq : 0 ≤ 1 - l / t := by linarith
  have ha : 0 ≤ (n : ℝ) * (n + 1) / 4 := by positivity
  have hrad : 0 ≤ t ^ 2 - l ^ 2 := by nlinarith
  have hrad_eq : t ^ 2 - l ^ 2 = t ^ 2 * ((1 - l / t) * (1 + l / t)) := by
    field_simp
    ring
  have hroot : (√(t ^ 2 - l ^ 2)) ^ fiberDim n =
      (t ^ 2 - l ^ 2) ^ ((fiberDim n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    simpa only [Real.rpow_natCast, one_div_mul_eq_div] using
      (Real.rpow_mul hrad (1 / 2) (fiberDim n : ℝ)).symm
  have hratio : (√(t ^ 2 - l ^ 2)) ^ fiberDim n / t ^ rotationDim n =
      edgeWeight n (l / t) / t ^ (n + 1) *
        ((1 + l / t) ^ ((n : ℝ) * (n + 1) / 4)) := by
    rw [edgeWeight, max_eq_left hq, rotationDim_eq, pow_add, hroot, fiberDim_half, hrad_eq,
      Real.mul_rpow (sq_nonneg t) (mul_nonneg hq (by positivity)),
      Real.mul_rpow hq (by positivity), ← Real.rpow_natCast_mul ht.le,
      show (↑(2 : ℕ) : ℝ) * ((n : ℝ) * (n + 1) / 4) = (fiberDim n : ℝ) by
        change (2 : ℝ) * _ = _
        rw [← fiberDim_half]
        ring,
      Real.rpow_natCast]
    field_simp
  rw [hratio]
  have hweight : 0 ≤ edgeWeight n (l / t) / t ^ (n + 1) := by
    exact div_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (by positivity)
  constructor
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.one_le_rpow (by linarith : 1 ≤ 1 + l / t) ha) hweight
  · rw [mul_comm (2 ^ ((n : ℝ) * (n + 1) / 4))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith) ha) hweight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Real volume of a closed ball, with the unit-ball constant left unexpanded. -/
theorem closedBall_realVolume (z : E) {r : ℝ} (hr : 0 ≤ r) :
    (volume (closedBall z r)).toReal =
      r ^ Module.finrank ℝ E * (volume (closedBall (0 : E) 1)).toReal := by
  rw [InnerProductSpace.volume_closedBall, InnerProductSpace.volume_closedBall,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
  simp

/-- Integrate a coordinate density on a local section lying between two concentric balls. -/
theorem section_mass_bounds {s : Set E} {ρ : E → ℝ} {r₁ r₂ a b : ℝ}
    (hs : MeasurableSet s) (hρ : IntegrableOn ρ s)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (ha : 0 ≤ a)
    (h₁ : closedBall (0 : E) r₁ ⊆ s) (h₂ : s ⊆ closedBall (0 : E) r₂)
    (hbds : ∀ x ∈ s, a ≤ ρ x ∧ ρ x ≤ b) :
    let v := (volume (closedBall (0 : E) 1)).toReal
    a * (r₁ ^ Module.finrank ℝ E * v) ≤ ∫ x in s, ρ x ∧
      ∫ x in s, ρ x ≤ b * (r₂ ^ Module.finrank ℝ E * v) := by
  dsimp only
  have hfinite : volume s ≠ ⊤ :=
    ne_top_of_le_ne_top ((isCompact_closedBall _ _).measure_ne_top) (measure_mono h₂)
  have hb : 0 ≤ b := (ha.trans (hbds 0 (h₁ (mem_closedBall_self hr₁))).1).trans
    (hbds 0 (h₁ (mem_closedBall_self hr₁))).2
  constructor
  · calc
      _ = ∫ _ in closedBall (0 : E) r₁, a := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, closedBall_realVolume _ hr₁, mul_comm]
      _ ≤ ∫ x in closedBall (0 : E) r₁, ρ x :=
        setIntegral_mono_on (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
          (hρ.mono_set h₁) measurableSet_closedBall (fun x hx ↦ (hbds x (h₁ hx)).1)
      _ ≤ ∫ x in s, ρ x := setIntegral_mono_set hρ
        (ae_restrict_of_forall_mem hs fun x hx ↦ ha.trans (hbds x hx).1)
        (Filter.Eventually.of_forall h₁)
  · calc
      _ ≤ ∫ _ in s, b := setIntegral_mono_on hρ (integrableOn_const hfinite) hs
        (fun x hx ↦ (hbds x hx).2)
      _ ≤ ∫ _ in closedBall (0 : E) r₂, b := setIntegral_mono_set
        (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
        (Filter.Eventually.of_forall fun _ ↦ hb) (Filter.Eventually.of_forall h₂)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, measureReal_def, closedBall_realVolume _ hr₂, mul_comm]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [Nontrivial E] in
/-- The Taylor bounds in stabilizer coordinates place the section between balls. -/
theorem section_inclusions {q : E → ℝ} {t l c C : ℝ} (hl : 0 ≤ l) (hlt : l < t)
    (hc : 0 < c) (hC : 0 < C)
    {u : Set E} (hu : closedBall (0 : E) (√(t ^ 2 - l ^ 2) / √C) ⊆ u)
    (hq : ∀ x ∈ u, l ^ 2 + c * ‖x‖ ^ 2 ≤ q x ∧ q x ≤ l ^ 2 + C * ‖x‖ ^ 2) :
    closedBall (0 : E) (√(t ^ 2 - l ^ 2) / √C) ⊆ {x ∈ u | q x ≤ t ^ 2} ∧
      {x ∈ u | q x ≤ t ^ 2} ⊆ closedBall (0 : E) (√(t ^ 2 - l ^ 2) / √c) := by
  have hrad : 0 ≤ t ^ 2 - l ^ 2 := by nlinarith
  have hSq (k : ℝ) (hk : 0 < k) :
      k * (√(t ^ 2 - l ^ 2) / √k) ^ 2 = t ^ 2 - l ^ 2 := by
    rw [div_pow, Real.sq_sqrt hk.le, Real.sq_sqrt hrad, mul_div_cancel₀ _ hk.ne']
  constructor
  · intro x hx
    have hxU := hu hx
    rw [mem_closedBall, dist_zero_right] at hx
    refine ⟨hxU, ?_⟩
    have hp := pow_le_pow_left₀ (norm_nonneg _) hx 2
    have hm := mul_le_mul_of_nonneg_left hp hC.le
    rw [hSq _ hC] at hm
    linarith [(hq x hxU).2]
  · intro x hx
    rw [mem_closedBall, dist_zero_right]
    have hx' : x ∈ u ∧ q x ≤ t ^ 2 := hx
    have hm : c * ‖x‖ ^ 2 ≤ c * (√(t ^ 2 - l ^ 2) / √c) ^ 2 := by
      rw [hSq _ hc]
      linarith [(hq x hx'.1).1, hx'.2]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      ((mul_le_mul_iff_of_pos_left hc).mp hm)

/-- The local coordinate formula for the scalar rotation kernel, including the outer edge.

Here `q` is squared group distance in stabilizer coordinates, `ρ` is the fiber
density in those coordinates, and `W` is the total short rotation ball mass.
The hypotheses specify the quadratic and density estimates used in the proof
of Lemma 5.1. -/
theorem scalar_kernel_comparison (n : ℕ) (hdim : Module.finrank ℝ E = fiberDim n)
    {t l c C a b m M W : ℝ} (hl : 0 ≤ l) (hlt : l < t)
    (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hm : 0 < m)
    {u : Set E} {q ρ : E → ℝ}
    (hu : closedBall (0 : E) (√(t ^ 2 - l ^ 2) / √C) ⊆ u)
    (hq : ∀ x ∈ u, l ^ 2 + c * ‖x‖ ^ 2 ≤ q x ∧ q x ≤ l ^ 2 + C * ‖x‖ ^ 2)
    (hs : MeasurableSet {x ∈ u | q x ≤ t ^ 2})
    (hρ : IntegrableOn ρ {x ∈ u | q x ≤ t ^ 2})
    (hbds : ∀ x ∈ {x ∈ u | q x ≤ t ^ 2}, a ≤ ρ x ∧ ρ x ≤ b)
    (hW₁ : m * t ^ rotationDim n ≤ W) (hW₂ : W ≤ M * t ^ rotationDim n) :
    let v := (volume (closedBall (0 : E) 1)).toReal
    let k := (∫ x in {x ∈ u | q x ≤ t ^ 2}, ρ x) / W
    let w := edgeWeight n (l / t) / t ^ (n + 1)
    (a * v / ((√C) ^ fiberDim n * M)) * w ≤ k ∧
      k ≤ (b * v * (2 : ℝ) ^ ((n : ℝ) * (n + 1) / 4) /
        ((√c) ^ fiberDim n * m)) * w := by
  dsimp only
  let R := √(t ^ 2 - l ^ 2)
  let v := (volume (closedBall (0 : E) 1)).toReal
  let I := ∫ x in {x ∈ u | q x ≤ t ^ 2}, ρ x
  have ht : 0 < t := hl.trans_lt hlt
  have hT : 0 < t ^ rotationDim n := pow_pos ht _
  have hW : 0 < W := (mul_pos hm hT).trans_le hW₁
  have hM : 0 < M := pos_of_mul_pos_left (hW.trans_le hW₂) hT.le
  have hC' : 0 < √C := Real.sqrt_pos_of_pos hC
  have hc' : 0 < √c := Real.sqrt_pos_of_pos hc
  have hvol := section_inclusions hl hlt hc hC hu hq
  have hmass := section_mass_bounds hs hρ (by positivity) (by positivity) ha.le
    hvol.1 hvol.2 hbds
  change a * ((R / √C) ^ Module.finrank ℝ E * v) ≤ I ∧
    I ≤ b * ((R / √c) ^ Module.finrank ℝ E * v) at hmass
  rw [hdim] at hmass
  have hI : 0 ≤ I := le_trans (by positivity) hmass.1
  have hb : 0 ≤ b := by
    have hzero : (0 : E) ∈ {x ∈ u | q x ≤ t ^ 2} :=
      hvol.1 (mem_closedBall_self (by positivity))
    exact ha.le.trans ((hbds 0 hzero).1.trans (hbds 0 hzero).2)
  have hratio := fiber_volume_ratio n hl hlt
  constructor
  · calc
      _ ≤ (a * v / ((√C) ^ fiberDim n * M)) * (R ^ fiberDim n / t ^ rotationDim n) :=
        mul_le_mul_of_nonneg_left hratio.1 (by positivity)
      _ = (a * ((R / √C) ^ fiberDim n * v)) / (M * t ^ rotationDim n) := by
        rw [div_pow]
        field_simp
      _ ≤ I / (M * t ^ rotationDim n) :=
        div_le_div_of_nonneg_right hmass.1 (mul_pos hM hT).le
      _ ≤ I / W := div_le_div_of_nonneg_left hI hW hW₂
  · calc
      I / W ≤ I / (m * t ^ rotationDim n) :=
        div_le_div_of_nonneg_left hI (mul_pos hm hT) hW₁
      _ ≤ (b * ((R / √c) ^ fiberDim n * v)) / (m * t ^ rotationDim n) :=
        div_le_div_of_nonneg_right hmass.2 (mul_pos hm hT).le
      _ = (b * v / ((√c) ^ fiberDim n * m)) * (R ^ fiberDim n / t ^ rotationDim n) := by
        rw [div_pow]
        field_simp
      _ ≤ (b * v / ((√c) ^ fiberDim n * m)) *
          ((2 : ℝ) ^ ((n : ℝ) * (n + 1) / 4) * (edgeWeight n (l / t) / t ^ (n + 1))) :=
        mul_le_mul_of_nonneg_left hratio.2 (by positivity)
      _ = _ := by ring

/-- At and beyond the outer edge, the coordinate section has zero volume. -/
theorem section_mass_outer_edge {u : Set E} {q ρ : E → ℝ} {l t c : ℝ}
    (ht : 0 ≤ t) (hlt : t ≤ l) (hc : 0 < c)
    (hq : ∀ x ∈ u, l ^ 2 + c * ‖x‖ ^ 2 ≤ q x) :
    (∫ x in {x ∈ u | q x ≤ t ^ 2}, ρ x) = 0 := by
  have hsub : {x ∈ u | q x ≤ t ^ 2} ⊆ ({0} : Set E) := by
    intro x hx
    have hx' : x ∈ u ∧ q x ≤ t ^ 2 := hx
    have hp := pow_le_pow_left₀ ht hlt 2
    have hm : c * ‖x‖ ^ 2 ≤ c * 0 := by linarith [hq x hx'.1, hx'.2]
    have hnorm := (mul_le_mul_iff_of_pos_left hc).mp hm
    exact mem_singleton_iff.mpr (norm_eq_zero.mp (by nlinarith [norm_nonneg x]))
  have hzero : volume {x ∈ u | q x ≤ t ^ 2} = 0 :=
    le_antisymm ((measure_mono hsub).trans_eq (measure_singleton _)) bot_le
  rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]

/-- Uniform interior lower bound for the outer-edge weight. -/
theorem edgeWeight_inner_lower (n : ℕ) {t l : ℝ} (ht : 0 < t)
    (hl : l ≤ 3 * t / 4) :
    (1 / 4 : ℝ) ^ ((n : ℝ) * (n + 1) / 4) ≤ edgeWeight n (l / t) := by
  have h : l / t ≤ 3 / 4 := (div_le_iff₀ ht).2 (by linarith)
  exact Real.rpow_le_rpow (by norm_num)
    ((by linarith : (1 / 4 : ℝ) ≤ 1 - l / t).trans (le_max_left _ _))
    (by positivity)

end

end YauGap.Rotation
