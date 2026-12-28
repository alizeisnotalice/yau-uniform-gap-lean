module

public import YauGap.Rotation.ExponentialHaarKernel
public import YauGap.Rotation.ExponentialHaarDisintegration

@[expose] public section

open MeasureTheory Metric NormedSpace Set
open scoped InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [FiniteDimensional ℝ F]

theorem measurableSet_shortFiberSection {y w : F} {t l : ℝ}
    (hB : MeasurableSet (shortRotationBall F t)) : MeasurableSet (shortFiberSection y w t l) :=
  hB.preimage (measurable_const.mul (measurable_stabilizerInclusion y))

/-- A group ball cannot reach a point at spherical distance greater than its radius. -/
theorem shortFiberSection_eq_empty_of_lt {y w : F} (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
    (hyw : ⟪y, w⟫_ℝ = 0) {t l : ℝ} (ht : 0 ≤ t) (hlt : t < l) (hπ : l ≤ Real.pi) :
    shortFiberSection y w t l = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro U hU
  let R := stabilizerValue 0 (planeRotation y w l * stabilizerInclusion y U)
  have hdist : rotationOperatorDistance R ≤ t := hU.2
  obtain ⟨p, h₀, h₁⟩ := hU.1
  have hnonempty : {r : ℝ | ∃ q : SmoothRotationPath F,
      q.value 0 = 1 ∧ q.value 1 = R ∧ q.length = r}.Nonempty :=
    ⟨p.length, p, h₀, h₁, rfl⟩
  have hR : R y = planarArc y w l := by
    change exp (l • planarGenerator y w) (stabilizerValue y U y) = _
    rw [show stabilizerValue y U y = y from U.property, exp_planarGenerator_apply_base hy hw hyw]
  have hAngle : Real.arccos ⟪y, R y⟫_ℝ = l := by
    rw [hR, planarArc, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hy, one_pow, mul_one, hyw, mul_zero, add_zero]
    exact Real.arccos_cos (ht.trans hlt.le) hπ
  have hBound : l ≤ rotationOperatorDistance R := by
    apply le_csInf hnonempty
    rintro r ⟨q, hq₀, hq₁, hqL⟩
    have h := spherical_angle_le_orthogonalCurve_length q.hasDerivAt_value q.continuous_velocity
      q.unitary_value hy (show (0 : ℝ) ≤ 1 by norm_num)
    change Real.arccos ⟪q.value 0 y, q.value 1 y⟫_ℝ ≤ q.length at h
    rw [hq₀, hq₁] at h
    change Real.arccos ⟪y, R y⟫_ℝ ≤ q.length at h
    rwa [hAngle, hqL] at h
  exact (not_le_of_gt hlt) (hBound.trans hdist)

/-- Zero scalar density at, as well as beyond, the outer edge. -/
theorem shortHaarKernel_zero_outer_edge (n : ℕ) (hn : 2 ≤ n)
    (b : OrthonormalBasis (Fin (n + 2)) ℝ F)
    {w : F} (hw : ‖w‖ = 1) (hyw : ⟪b 0, w⟫_ℝ = 0)
    (μ : Measure (orthogonalStabilizer (0 : F)))
    {ν : Measure (orthogonalStabilizer (b 0))} [Measure.IsHaarMeasure ν] :
    ∃ δ > 0, ∀ t l : ℝ, 0 < t → t < δ → t ≤ l → l ≤ Real.pi →
      shortHaarKernel μ ν w t l = 0 := by
  let y := b 0
  let E := stabilizerCoordinates b y
  have hy : ‖y‖ = 1 := b.orthonormal.1 0
  have hdim : Module.finrank ℝ E = fiberDim n := finrank_stabilizerCoordinates_first_axis n b
  have hdimpos : 0 < fiberDim n := Nat.choose_pos (by omega)
  let : Nontrivial E := Module.finrank_pos_iff.mp (hdim.symm ▸ hdimpos)
  obtain ⟨U, hU, _, _, _, ρ, _, _, _, _, hρeq⟩ :=
    exists_stabilizer_haar_density b y (μ := ν)
  obtain ⟨η, δ, _, hδ, hηU, hsEq⟩ := exists_shortFiberSection_coordinates b hy hw hyw hU
  refine ⟨δ, hδ, fun t l ht htd htl hπ ↦ ?_⟩
  rcases htl.eq_or_lt with he | hlt
  · subst l
    let q (x : E) := planeFiberSquaredDistance b y w (t, x)
    let S : Set E := {x ∈ ball (0 : E) η | q x ≤ t ^ 2}
    obtain ⟨hS, hActual, hQ, _⟩ := hsEq t t ht htd ht.le le_rfl
    have hSU : S ⊆ U := fun x hx ↦ hηU hx.1
    have hzero := section_mass_outer_edge (u := ball (0 : E) η) (q := q) (ρ := ρ)
      ht.le le_rfl (by norm_num : (0 : ℝ) < 1 / 2) (fun x hx ↦ (hQ x hx).1)
    have hmass : (ν (shortFiberSection y w t t)).toReal = ∫ x in S, ρ x := by
      rw [hActual]
      have h := (hρeq S hS hSU).2 (fun _ ↦ (1 : ℝ))
      simpa only [mul_one, setIntegral_const, smul_eq_mul, measureReal_def] using h.symm
    rw [shortHaarKernel, hmass, hzero, zero_div]
  · rw [shortHaarKernel, shortFiberSection_eq_empty_of_lt hy hw hyw ht.le hlt hπ,
      measure_empty, ENNReal.toReal_zero, zero_div]

end

end YauGap.Rotation
