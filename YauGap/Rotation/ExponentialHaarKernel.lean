module

public import YauGap.Rotation.ExponentialFiberSection
public import YauGap.Rotation.ExponentialKernel
public import YauGap.Rotation.ExponentialStabilizerDensity

@[expose] public section

open MeasureTheory Metric NormedSpace Set
open scoped ENNReal InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [FiniteDimensional ℝ F]

/-- The scalar density obtained by dividing the actual stabilizer-section mass by
the full rotation-ball mass. -/
def shortHaarKernel (μ : Measure (orthogonalStabilizer (0 : F))) {y : F}
    (ν : Measure (orthogonalStabilizer y)) (w : F) (t l : ℝ) : ℝ :=
  (ν (shortFiberSection y w t l)).toReal / (μ (shortRotationBall F t)).toReal

/-- Angular average on the actual Haar fiber, with the target vector transported
back by the central planar rotation. -/
def shortHaarAngularAverage {y : F} (ν : Measure (orthogonalStabilizer y))
    (w : F) (t l : ℝ) (u z : F) : ℝ :=
  (∫ U in shortFiberSection y w t l, (1 - ⟪u, stabilizerValue y U z⟫_ℝ ^ 2) ∂ν) /
    (ν (shortFiberSection y w t l)).toReal

/-- Scalar and angular comparison for the actual short rotation Haar fiber in a fixed
planar direction, with exact dependence on its distance to the edge. The two Haar
measures are probability-normalized, as required for the scalar kernel. -/
theorem shortHaarKernel_comparison (n : ℕ) (hn : 2 ≤ n)
    (b : OrthonormalBasis (Fin (n + 2)) ℝ F)
    {w : F} (hw : ‖w‖ = 1) (hyw : ⟪b 0, w⟫_ℝ = 0)
    {μ : Measure (orthogonalStabilizer (0 : F))} [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    {ν : Measure (orthogonalStabilizer (b 0))} [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν] :
    ∃ δ cK CK cA CA : ℝ, 0 < δ ∧ 0 < cK ∧ 0 < CK ∧ 0 < cA ∧ 0 < CA ∧
      ∀ t l : ℝ, 0 < t → t < δ → 0 ≤ l → l < t →
        let W := edgeWeight n (l / t) / t ^ (n + 1)
        let K := shortHaarKernel μ ν w t l
        cK * W ≤ K ∧ K ≤ CK * W ∧
        ∀ (u z : F), ‖u‖ = 1 → ‖z‖ = 1 → ⟪z, b 0⟫_ℝ = 0 →
          let V := (1 - ⟪u, z⟫_ℝ ^ 2) + t ^ 2 * (1 - l / t)
          let M := shortHaarAngularAverage ν w t l u z
          cA * V ≤ M ∧ M ≤ CA * V := by
  let y := b 0
  let E := stabilizerCoordinates b y
  have hy : ‖y‖ = 1 := b.orthonormal.1 0
  have hdim : Module.finrank ℝ E = fiberDim n := finrank_stabilizerCoordinates_first_axis n b
  have hdimpos : 0 < fiberDim n := Nat.choose_pos (by omega)
  let : Nontrivial E := Module.finrank_pos_iff.mp (hdim.symm ▸ hdimpos)
  have hF : 3 < Module.finrank ℝ F := by
    rw [Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]
    omega
  obtain ⟨δG, m, M, hδG, hm, hM, hmass⟩ := shortRotationBall_haar_mass n b (μ := μ)
  obtain ⟨U, hU, _, a, B, ρ, ha, _, hρi, hρb, hρeq⟩ :=
    exists_stabilizer_haar_density b y (μ := ν)
  obtain ⟨η, δs, hη, hδs, hηU, hsEq⟩ := exists_shortFiberSection_coordinates b hy hw hyw hU
  let ε := (1 / 4 : ℝ) ^ fiberDim n
  have hε : 0 < ε := by positivity
  let α := √((3 / 2 : ℝ) * ε / 64)
  have hα : 0 < α := Real.sqrt_pos_of_pos (by positivity)
  let δ := min δG (min δs (min α (1 / 4 : ℝ)))
  have hδ : 0 < δ := lt_min hδG (lt_min hδs (lt_min hα (by norm_num)))
  let C : ℝ := 3 / 2
  let c : ℝ := 1 / 2
  let V := (volume (closedBall (0 : E) 1)).toReal
  have hV : 0 < V := ENNReal.toReal_pos
    ((isOpen_ball.measure_pos volume (show (ball (0 : E) 1).Nonempty from
      ⟨0, mem_ball_self zero_lt_one⟩)).trans_le (measure_mono ball_subset_closedBall)).ne'
    (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have hB : 0 < B := ha.trans_le ((hρb 0).1.trans (hρb 0).2)
  let cK := a * V / ((√C) ^ fiberDim n * M)
  let CK := B * V * (2 : ℝ) ^ ((n : ℝ) * (n + 1) / 4) / ((√c) ^ fiberDim n * m)
  let cA := a / (B * (√C / √c) ^ fiberDim n) * min (1 / 2 : ℝ) (ε / (16 * C))
  let CA := max 2 (16 / c)
  have hc : 0 < c := by norm_num [c]
  have hC : 0 < C := by norm_num [C]
  have hcC : c ≤ C := by norm_num [c, C]
  refine ⟨δ, cK, CK, cA, CA, hδ, by dsimp [cK]; positivity, by dsimp [CK]; positivity,
    by dsimp only [cA]; exact mul_pos (by positivity) (lt_min (by norm_num) (by positivity)),
    (by dsimp only [CA]; exact zero_lt_two.trans_le (le_max_left _ _)), ?_⟩
  intro t l ht htd hl hlt
  have htG : t < δG := htd.trans_le (min_le_left _ _)
  have hts : t < δs := htd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htα : t < α := htd.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htq : t < 1 / 4 := htd.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsmall : 64 * t ^ 2 ≤ C * ε := by
    have h := pow_le_pow_left₀ ht.le htα.le 2
    change t ^ 2 ≤ (√((3 / 2 : ℝ) * ε / 64)) ^ 2 at h
    rw [Real.sq_sqrt (by positivity)] at h
    change _ ≤ (3 / 2 : ℝ) * ε
    linarith
  have hlarge : 4 * t ^ 2 ≤ c := by
    have h := pow_le_pow_left₀ ht.le htq.le 2
    change _ ≤ (1 / 2 : ℝ)
    linarith
  let q (x : E) := planeFiberSquaredDistance b y w (l, x)
  let S : Set E := {x ∈ ball (0 : E) η | q x ≤ t ^ 2}
  obtain ⟨hS, hActual, hQ, hdom⟩ := hsEq t l ht hts hl hlt.le
  have hSU : S ⊆ U := fun x hx ↦ hηU hx.1
  have hρS := hρi.mono_set hSU
  have hvol := hmass t ht htG
  have hrewrite := (hρeq S hS hSU).2
  have hmassEq : (ν (shortFiberSection y w t l)).toReal = ∫ x in S, ρ x := by
    rw [hActual]
    have he := hrewrite (fun _ ↦ (1 : ℝ))
    simpa only [mul_one, setIntegral_const, smul_eq_mul, mul_one, measureReal_def] using he.symm
  have hscalar := scalar_kernel_comparison n hdim hl hlt hc hC ha hm hdom hQ
    hS hρS (fun x _ ↦ hρb x) hvol.2.1 hvol.2.2
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [shortHaarKernel, hmassEq]
    exact hscalar.1
  · rw [shortHaarKernel, hmassEq]
    exact hscalar.2
  · intro u z hu hz hyz
    have he := hrewrite (fun U ↦ 1 - ⟪u, stabilizerValue y U z⟫_ℝ ^ 2)
    have haEq : (∫ U in shortFiberSection y w t l,
        (1 - ⟪u, stabilizerValue y U z⟫_ℝ ^ 2) ∂ν) =
        ∫ x in S, ρ x * (1 - ⟪u, exp (stabilizerOperator b y x) z⟫_ℝ ^ 2) := by
      rw [hActual]
      exact he.symm
    rw [shortHaarAngularAverage, haEq, hmassEq]
    exact angular_kernel_of_stabilizer_coordinates n b hF hu hz hyz hl hlt hc hcC ha
      hsmall hlarge hdom hQ hS hρS (fun x _ ↦ hρb x)

end

end YauGap.Rotation
