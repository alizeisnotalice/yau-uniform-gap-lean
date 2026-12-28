module

public import YauGap.Rotation.ExponentialHaarConjugacy
public import YauGap.Rotation.ExponentialOuterEdge

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped InnerProductSpace

namespace YauGap.Rotation

noncomputable section

universe u

/-- Haar probability on a compact group, with the whole group as the normalizing set. -/
def compactHaarProbability (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] : Measure G :=
  haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts G)

instance (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] :
    IsHaarMeasure (compactHaarProbability G) := by
  unfold compactHaarProbability
  infer_instance

instance (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] :
    IsProbabilityMeasure (compactHaarProbability G) where
  measure_univ := haarMeasure_self

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace F] [CompleteSpace H] in
/-- Two orthonormal ordered pairs can be matched by an ambient linear isometry,
given a linear isometry of their ambient spaces. -/
theorem exists_isometry_map_orthonormal_pair (E : F ≃ₗᵢ[ℝ] H)
    {y w : F} {y' w' : H} (hy : ‖y‖ = 1) (hw : ‖w‖ = 1) (hyw : ⟪y, w⟫_ℝ = 0)
    (hy' : ‖y'‖ = 1) (hw' : ‖w'‖ = 1) (hyw' : ⟪y', w'⟫_ℝ = 0) :
    ∃ e : F ≃ₗᵢ[ℝ] H, e y = y' ∧ e w = w' := by
  let L := (ℝ ∙ (E y - y'))ᗮ
  let P := E.trans L.reflection
  have hP : P y = y' := Submodule.reflection_sub (by rw [E.norm_map, hy, hy'])
  have hP' : ⟪y', P w⟫_ℝ = 0 := by rw [← hP, P.inner_map_map, hyw]
  have hNorm : ‖P w‖ = ‖w'‖ := by rw [P.norm_map, hw, hw']
  obtain ⟨Q, hQ, hQ'⟩ := exists_isometry_fix_base_map_tangent hNorm hP' hyw'
  refine ⟨P.trans Q, ?_, hQ'⟩
  change Q (P y) = y'
  rw [hP, hQ]

/-- Uniform scalar and angular estimates on the actual Haar fiber. All five constants
can be chosen in one Euclidean model of the dimension. The scalar estimate includes
the exact outer edge. -/
theorem shortHaarKernel_uniform (n : ℕ) (hn : 2 ≤ n) :
    ∃ δ cK CK cA CA : ℝ, 0 < δ ∧ 0 < cK ∧ 0 < CK ∧ 0 < cA ∧ 0 < CA ∧
      ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        [CompleteSpace F] [FiniteDimensional ℝ F] (_b : OrthonormalBasis (Fin (n + 2)) ℝ F)
        {y w : F}, ‖y‖ = 1 → ‖w‖ = 1 → ⟪y, w⟫_ℝ = 0 →
        ∀ {μ : Measure (orthogonalStabilizer (0 : F))}
          [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
          {ν : Measure (orthogonalStabilizer y)}
          [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν]
          {t l : ℝ}, 0 < t → t < δ → 0 ≤ l → l ≤ Real.pi →
          let W := edgeWeight n (l / t) / t ^ (n + 1)
          let K := shortHaarKernel μ ν w t l
          cK * W ≤ K ∧ K ≤ CK * W ∧
          (l < t → ∀ (u z : F), ‖u‖ = 1 → ‖z‖ = 1 → ⟪z, y⟫_ℝ = 0 →
            let V := 1 - ⟪u, z⟫_ℝ ^ 2 + t ^ 2 * (1 - l / t)
            let M := shortHaarAngularAverage ν w t l u z
            cA * V ≤ M ∧ M ≤ CA * V) := by
  let H := EuclideanSpace ℝ (Fin (n + 2))
  let b₀ := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  let y₀ : H := b₀ 0
  let w₀ : H := b₀ 1
  have hy₀ : ‖y₀‖ = 1 := b₀.orthonormal.1 0
  have hw₀ : ‖w₀‖ = 1 := b₀.orthonormal.1 1
  have h₀₁ : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
  have hyw₀ : ⟪y₀, w₀⟫_ℝ = 0 := b₀.orthonormal.2 h₀₁
  let μ₀ := compactHaarProbability (orthogonalStabilizer (0 : H))
  let ν₀ := compactHaarProbability (orthogonalStabilizer y₀)
  obtain ⟨δK, cK, CK, cA, CA, hδK, hcK, hCK, hcA, hCA, hK⟩ :=
    shortHaarKernel_comparison n hn b₀ hw₀ hyw₀ (μ := μ₀) (ν := ν₀)
  obtain ⟨δE, hδE, hEdge⟩ := shortHaarKernel_zero_outer_edge n hn b₀ hw₀ hyw₀ μ₀ (ν := ν₀)
  obtain ⟨δB, _, _, hδB, _, _, hBall⟩ := shortRotationBall_haar_mass n b₀ (μ := μ₀)
  let δ := min δK (min δE δB)
  refine ⟨δ, cK, CK, cA, CA, lt_min hδK (lt_min hδE hδB), hcK, hCK, hcA, hCA, ?_⟩
  intro F _ _ _ _ b y w hy hw hyw μ _ _ ν _ _ t l ht htd hl hlπ
  obtain ⟨e, he, he'⟩ := exists_isometry_map_orthonormal_pair b.repr hy hw hyw hy₀ hw₀ hyw₀
  have htB : t < δB := htd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have htE : t < δE := htd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hB : MeasurableSet (shortRotationBall H t) := (hBall t ht htB).1
  have hS : MeasurableSet (shortFiberSection y₀ w₀ t l) := measurableSet_shortFiberSection hB
  obtain ⟨hKc, hAc⟩ := shortHaar_conjugacy e he he' (μ := μ) (μ' := μ₀) (ν := ν) (ν' := ν₀) hB hS
  by_cases hlt : l < t
  · have h := hK t l ht (htd.trans_le (min_le_left _ _)) hl hlt
    dsimp only
    rw [hKc]
    refine ⟨h.1, h.2.1, fun _ u z hu hz hyz ↦ ?_⟩
    have hyz' : ⟪e z, y₀⟫_ℝ = 0 := by rw [← he, e.inner_map_map, hyz]
    have h' := h.2.2 (e u) (e z) ((e.norm_map u).trans hu) ((e.norm_map z).trans hz) hyz'
    rw [e.inner_map_map] at h'
    rw [hAc u z]
    exact h'
  · have htl : t ≤ l := le_of_not_gt hlt
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hp : 0 < (n : ℝ) * (n + 1) / 4 := by positivity
    have hwz : edgeWeight n (l / t) = 0 := by
      rw [edgeWeight, max_eq_right (sub_nonpos.mpr ((one_le_div ht).mpr htl)), Real.zero_rpow hp.ne']
    dsimp only
    rw [hKc, hEdge t l ht htE htl hlπ, hwz, zero_div, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl, fun h ↦ (hlt h).elim⟩

end

end YauGap.Rotation
