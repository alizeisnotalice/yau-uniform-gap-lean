module

public import YauGap.Normal.Selection
public import YauGap.Spectral.NormalChainActual

@[expose] public section

open Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Spectral

open YauGap.Normal YauGap.Geometry YauGap.Resolvent YauGap.Intrinsic

variable {n : ℕ}

private theorem normal_chain_probability_seed {M : Set (E (n+2))} (hM : Hypersurface M)
    (u : E (n+2) → ℝ) (hu : ContDiff ℝ ∞ u) {s : ℝ} (hs : 0 < s)
    (hm : (∫ x, u x ∂areaProbability M) = 0)
    (hNorm : (∫ x, (u x)^2 ∂areaProbability M) = 1) :
    ∃ x : testSpace hM, ‖embed hM x‖ = 1 ∧
      B hM x x = (dirichletEnergy M u - (n : ℝ)/2 * surfaceMass M u) / area M ∧
      ‖(2 : ℝ) • (inverseNormal hM).P s (embed hM x) - embed hM x‖^2 =
        ‖reflection hM s (surfaceL2 hM u hu.continuous)‖^2 / area M := by
  have hA := area_pos hM
  have hMean : (∫ x, u x ∂surfaceMeasure M) = 0 := by
    rw [integral_areaProbability hM, div_eq_zero_iff] at hm
    exact hm.resolve_right hA.ne'
  have hMass : surfaceMass M u = area M := by
    rw [integral_areaProbability hM, div_eq_iff hA.ne', one_mul] at hNorm
    exact hNorm
  let c := (Real.sqrt (area M))⁻¹
  have hc : c^2 = (area M)⁻¹ := by rw [show c = (Real.sqrt (area M))⁻¹ from rfl,
    inv_pow, Real.sq_sqrt hA.le]
  let f (y : E (n+2)) := c * u y
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul hu
  have hfMean : (∫ y, f y ∂surfaceMeasure M) = 0 := by
    dsimp only [f]
    rw [integral_const_mul, hMean, mul_zero]
  let x := ofMeanZero hM hf hfMean
  have hx : x.val = smoothPair hM f hf := rfl
  have hxVal : (embed hM x).val = surfaceL2 hM f hf.continuous := by
    change x.val.fst = _
    rw [hx, smoothPair_fst]
  refine ⟨x, ?_, ?_, ?_⟩
  · have hn : ‖embed hM x‖^2 = 1 := by
      change ‖(embed hM x).val‖^2 = _
      rw [hxVal, surfaceL2_norm_sq hM hf.continuous]
      change surfaceMass M (fun y => c * u y) = _
      rw [surfaceMass_mul hM hu.continuous, hc, hMass, inv_mul_cancel₀ hA.ne']
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hn.trans (one_pow 2).symm)
  · rw [B_eq hM hx hx, thresholdForm, dirichletForm_self, surfaceInner_self]
    change dirichletEnergy M (fun y => c * u y) -
      (n : ℝ)/2 * surfaceMass M (fun y => c * u y) = _
    rw [dirichletEnergy_mul hM (hu.of_le (by simp)), surfaceMass_mul hM hu.continuous, hc]
    ring
  · change ‖((2 : ℝ) • (inverseNormal hM).P s (embed hM x) - embed hM x).val‖^2 = _
    rw [← reflection_centered hM hs, hxVal]
    change ‖reflection hM s (surfaceL2 hM (fun y => c * u y) hf.continuous)‖^2 = _
    rw [surfaceL2_mul hM hu.continuous, map_smul, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, hc, div_eq_mul_inv, mul_comm]

/-- The actual low-band sequence of the spectral-selection lemma
generates a chain of length (2(n+4)+1) with uniformly bounded
boundary norms and vanishing original intrinsic defect. -/
theorem normal_chain_from_selected_tail (hn : 0 < n) {M : ℕ → Set (E (n+2))}
    (hM : ∀ i, Hypersurface (M i))
    (hlim : Tendsto (fun i => firstRayleighValue (M i)) atTop (𝓝 ((n:ℝ)/2))) :
    ∃ (N : ℕ) (r : ℕ → ℝ) (u : ∀ i, testSpace (hM (i+N)))
      (a : ∀ i, ℤ → testSpace (hM (i+N))),
      (∀ i, 0 < r i ∧ ‖embed (hM (i+N)) (u i)‖ = 1) ∧
      (∀ i j, -((n+4 : ℕ) : ℤ) ≤ j → j < ((n+4 : ℕ) : ℤ) →
        IsNormalPair (hM (i+N)) (embed (hM (i+N)) (a i j)).val
          (r i • (embed (hM (i+N)) (a i (j+1))).val)) ∧
      (∀ i j, ‖embed (hM (i+N)) (a i j)‖ ≤ (4 : ℝ)^(n+4)) ∧
      (∀ j, Tendsto (fun i => B (hM (i+N)) (a i j) (a i j)) atTop (𝓝 0)) ∧
      Tendsto (fun i => ‖embed (hM (i+N)) (a i 0) - embed (hM (i+N)) (u i)‖) atTop (𝓝 0) := by
  obtain ⟨N, s, f, v, hf, hv, hs, hMean, hBand, hLap, hB, hRef, hRes⟩ :=
    normal_frequency_selection_tail hM hn hlim
  let t (i : ℕ) := s i * area (M (i+N))
  have ht (i : ℕ) : 0 < t i := mul_pos (hs i) (area_pos (hM (i+N)))
  let r (i : ℕ) := (t i)⁻¹
  have hr (i : ℕ) : 0 < r i := inv_pos.mpr (ht i)
  choose x hx hxB hxS using fun i => normal_chain_probability_seed (hM (i+N)) (f i) (hf i)
    (ht i) (hMean i).1 (hMean i).2
  have hvB : Tendsto (fun i => B (hM (i+N)) (x i) (x i)) atTop (𝓝 0) :=
    hB.congr fun i => (hxB i).symm
  let D (i : ℕ) := ‖(2 : ℝ) • (inverseNormal (hM (i+N))).P (r i)⁻¹
    (embed (hM (i+N)) (x i)) - embed (hM (i+N)) (x i)‖
  have hSq : Tendsto (fun i => (D i)^2) atTop (𝓝 0) := hRef.congr fun i => by
    simpa only [D, r, inv_inv, t] using (hxS i).symm
  have hD : Tendsto D atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hSq
    have hRoot (i : ℕ) : Real.sqrt ((D i)^2) = D i := Real.sqrt_sq (norm_nonneg _)
    simpa only [Function.comp_def, hRoot, Real.sqrt_zero] using h
  let p := n+4
  let a (i : ℕ) (j : ℤ) := scaleFilter (hM (i+N)) hn p j (x i) (r i)
  have hA (i : ℕ) := normal_chain_actual_scale_filters (hM (i+N)) hn (hr i) p (x i)
  refine ⟨N, r, x, a, fun i => ⟨hr i, hx i⟩, fun i => (hA i).1, ?_, ?_, ?_⟩
  · intro i j
    simpa only [a, hx i, mul_one] using (hA i).2.1 j
  · intro j
    refine squeeze_zero (fun i => B_nonneg (hM (i+N)) hn (a i j))
      (fun i => (hA i).2.2.1 j) ?_
    simpa only [mul_zero] using hvB.const_mul ((16 : ℝ)^p)
  · refine squeeze_zero (fun _ => norm_nonneg _) (fun i => (hA i).2.2.2) ?_
    simpa only [mul_zero] using hD.const_mul ((4 : ℝ)^(p+1)-1)

end YauGap.Spectral
