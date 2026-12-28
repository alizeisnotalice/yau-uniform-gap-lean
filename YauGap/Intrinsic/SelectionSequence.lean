module

public import YauGap.Intrinsic.NormalizeCutoff

/-! # Completing the projected sequence in normal frequency selection -/

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter MeasureTheory Set

namespace YauGap.Intrinsic

open Resolvent

variable {n : ℕ} {M : ℕ → Set (E (n+2))}

/-- Normalize the true finite positive spectral projection after discarding finitely many
terms. The input mass is one in area probability, written as raw mass equal to area. -/
theorem exists_normalized_cutoff_sequence (hM : ∀ i, Hypersurface (M i)) (hn : 0 < n)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (T : ∀ i, ScalarL2 (M i) →L[ℝ] ScalarL2 (M i)) (hT : ∀ i x, ‖T i x‖ ≤ ‖x‖)
    (f : ℕ → E (n+2) → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hmean : ∀ i, (∫ x, f i x ∂surfaceMeasure (M i)) = 0)
    (hmass : ∀ i, surfaceMass (M i) (f i) = area (M i))
    (hdef : Tendsto (fun i => (dirichletEnergy (M i) (f i) - (n:ℝ)/2 * surfaceMass (M i) (f i)) /
      area (M i)) atTop (𝓝 0))
    (hlocal : Tendsto (fun i => ‖T i (surfaceL2 (hM i) (f i) (hf i).continuous)‖^2 / area (M i))
      atTop (𝓝 0)) :
    ∃ N : ℕ, ∃ s : ℕ → ℝ, ∃ u v : ℕ → E (n+2) → ℝ,
      ∃ hu : ∀ i, ContDiff ℝ ∞ (u i),
      (∀ i, ContDiff ℝ ∞ (v i)) ∧
      (∀ i, 0 < s i ∧ s i * area (M (i+N)) * r (i+N) = 1) ∧
      (∀ i, (∫ x, u i x ∂areaProbability (M (i+N))) = 0 ∧
        (∫ x, (u i x)^2 ∂areaProbability (M (i+N))) = 1) ∧
      (∀ i j, j ∉ bandIndices (hM (i+N)) (3*(n:ℝ)/4) →
        graphCoefficient (hM (i+N)) (smoothGraphVector (hM (i+N)) (u i) (hu i)) j = 0) ∧
      (∀ i, Green.IsLaplacian (M (i+N)) (u i) (fun x => -(v i x + (n:ℝ)/2 * u i x))) ∧
      Tendsto (fun i => (dirichletEnergy (M (i+N)) (u i) -
        (n:ℝ)/2 * surfaceMass (M (i+N)) (u i)) / area (M (i+N))) atTop (𝓝 0) ∧
      Tendsto (fun i => ‖T (i+N) (surfaceL2 (hM (i+N)) (u i) (hu i).continuous)‖^2 /
        area (M (i+N))) atTop (𝓝 0) ∧
      Tendsto (fun i => ∫ x, (v i x)^2 ∂areaProbability (M (i+N))) atTop (𝓝 0) := by
  classical
  let A (i : ℕ) := area (M i)
  let B := 3*(n:ℝ)/4
  let ℓ := (n:ℝ)/2
  let C := ((n:ℝ)/4)/(1+B)
  let p (i : ℕ) := smoothGraphVector (hM i) (f i) (hf i)
  let a (i : ℕ) := bandFunction (hM i) hn B (p i)
  let b (i : ℕ) := bandResidual (hM i) hn B ℓ (p i)
  let m (i : ℕ) := surfaceMass (M i) (a i)
  let δ (i : ℕ) := dirichletEnergy (M i) (f i) - ℓ * surfaceMass (M i) (f i)
  let L (i : ℕ) := surfaceMass (M i) (fun x => f i x-a i x)
  have hA (i : ℕ) : 0 < A i := area_pos (hM i)
  have hC : 0 < C := by
    dsimp [C,B]
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
    positivity
  have ha (i : ℕ) : ContDiff ℝ ∞ (a i) := bandFunction_smooth (hM i) hn B (p i)
  have hb (i : ℕ) : ContDiff ℝ ∞ (b i) := bandResidual_smooth (hM i) hn B ℓ (p i)
  have ham (i : ℕ) : (∫ x, a i x ∂surfaceMeasure (M i)) = 0 :=
    (smooth_cutoff_estimates (hM i) hn (hf i) (hmean i)).2.2.1
  have hδ (i : ℕ) : 0 ≤ δ i := centered_defect_nonneg (hM i) hn (hf i) (hmean i)
  have hmass_split (i : ℕ) : A i = m i + L i := (hmass i).symm.trans
    (smooth_band_mass_split (hM i) hn (hf i) B)
  have hL0 (i : ℕ) : 0 ≤ L i := integral_nonneg fun _ => sq_nonneg _
  have hL (i : ℕ) : C * L i ≤ δ i := by
    have h := (smooth_cutoff_estimates (hM i) hn (hf i) (hmean i)).2.2.2.2.1
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (dirichletEnergy_nonneg _ _))
      hC.le).trans h
  have hLA (i : ℕ) : L i / A i ≤ (δ i / A i) / C := by
    rw [div_div, le_div_iff₀ (mul_pos (hA i) hC)]
    calc
      L i / A i * (A i * C) = C * L i := by field_simp [(hA i).ne']
      _ ≤ δ i := hL i
  have hLlim : Tendsto (fun i => L i / A i) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_div] using hdef.div_const C)
      (fun i => div_nonneg (hL0 i) (hA i).le) hLA
  let t (i : ℕ) := m i / A i
  have ht0 (i : ℕ) : t i = 1-L i/A i := by
    rw [show t i = m i/A i from rfl, ← div_self (hA i).ne', ← sub_div,
      show A i-L i = m i from sub_eq_of_eq_add (hmass_split i)]
  have ht : Tendsto t atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub hLlim
    simpa only [sub_zero, ← ht0] using h
  let c (i : ℕ) := (Real.sqrt (t i))⁻¹
  have hc : Tendsto c atTop (𝓝 1) := by
    simpa only [Real.sqrt_one, inv_one] using (ht.sqrt.inv₀ (by norm_num : Real.sqrt 1 ≠ 0))
  let u (i : ℕ) := bandFunction (hM i) hn B (c i • p i)
  let v (i : ℕ) := bandResidual (hM i) hn B ℓ (c i • p i)
  have hu (i : ℕ) : ContDiff ℝ ∞ (u i) := bandFunction_smooth (hM i) hn B _
  have hv (i : ℕ) : ContDiff ℝ ∞ (v i) := bandResidual_smooth (hM i) hn B ℓ _
  have hu_eq (i : ℕ) : u i = fun x => c i * a i x := bandFunction_smul (hM i) hn B (p i) (c i)
  have hv_eq (i : ℕ) : v i = fun x => c i * b i x := bandResidual_smul (hM i) hn B ℓ (p i) (c i)
  have hum (i : ℕ) : (∫ x, u i x ∂surfaceMeasure (M i)) = 0 := by
    rw [hu_eq, integral_const_mul, ham, mul_zero]
  have hu_mass (i : ℕ) (hi : 0 < t i) : surfaceMass (M i) (u i) / A i = 1 := by
    rw [hu_eq, surfaceMass_mul (hM i) (ha i).continuous, mul_div_assoc]
    change (Real.sqrt (t i))⁻¹ ^ 2 * t i = 1
    rw [inv_pow, Real.sq_sqrt hi.le, inv_mul_cancel₀ hi.ne']
  have hUdef (i : ℕ) : 0 ≤ dirichletEnergy (M i) (u i) - ℓ * surfaceMass (M i) (u i) :=
    centered_defect_nonneg (hM i) hn (hu i) (hum i)
  have hlimδ : Tendsto (fun i => (dirichletEnergy (M i) (u i) - ℓ * surfaceMass (M i) (u i))/A i)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [one_pow, mul_zero] using (hc.pow 2).mul hdef)
      (fun i => div_nonneg (hUdef i) (hA i).le) ?_
    intro i
    have haδ := (smooth_cutoff_estimates (hM i) hn (hf i) (hmean i)).2.2.2.2.2.1
    change (dirichletEnergy _ (u i) - ℓ * surfaceMass _ (u i)) / A i ≤ (c i)^2 * (δ i/A i)
    rw [hu_eq, dirichletEnergy_mul (hM i) ((ha i).of_le (by simp)), surfaceMass_mul (hM i) (ha i).continuous]
    rw [mul_left_comm, ← mul_sub, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right haδ (hA i).le) (sq_nonneg _)
  have hlimv : Tendsto (fun i => surfaceMass (M i) (v i)/A i) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [one_pow, mul_zero] using (hc.pow 2).mul ((hdef.const_mul ((n:ℝ)/4))))
      (fun i => div_nonneg (integral_nonneg fun _ => sq_nonneg _) (hA i).le) ?_
    intro i
    have hbδ := (smooth_cutoff_estimates (hM i) hn (hf i) (hmean i)).2.2.2.2.2.2
    change surfaceMass _ (v i)/A i ≤ (c i)^2 * ((n:ℝ)/4 * (δ i/A i))
    rw [hv_eq, surfaceMass_mul (hM i) (hb i).continuous, mul_div_assoc, ← mul_div_assoc ((n:ℝ)/4)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbδ (hA i).le) (sq_nonneg _)
  have hlimT : Tendsto (fun i => ‖T i (surfaceL2 (hM i) (u i) (hu i).continuous)‖^2 / A i)
      atTop (𝓝 0) := by
    have hsum := (hlocal.add hLlim).const_mul (2:ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [one_pow, add_zero, mul_zero] using (hc.pow 2).mul hsum)
      (fun i => div_nonneg (sq_nonneg _) (hA i).le) ?_
    intro i
    have hL2 := (surfaceL2_congr (hM i) (hu i).continuous
      (continuous_const.mul (ha i).continuous) (Eventually.of_forall fun x => congrFun (hu_eq i) x)).trans
      (surfaceL2_mul (hM i) (ha i).continuous (c i))
    change ‖T i (surfaceL2 (hM i) (u i) (hu i).continuous)‖^2 / A i ≤
      (c i)^2 * (2 * (‖T i (surfaceL2 (hM i) (f i) (hf i).continuous)‖^2 / A i + L i/A i))
    rw [hL2, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [mul_div_assoc]
    have he := div_le_div_of_nonneg_right
      (band_reflection_norm_sq (hM i) hn (T i) (hT i) (hf i) B) (hA i).le
    rw [mul_div_assoc, add_div] at he
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (lt_mem_nhds (zero_lt_one : 0 < (1:ℝ))))
  let s (i : ℕ) := (A (i+N)*r (i+N))⁻¹
  refine ⟨N,s,fun i => u (i+N),fun i => v (i+N),fun i => hu (i+N),fun i => hv (i+N),
    ?_,?_,?_,?_,hlimδ.comp (tendsto_add_atTop_nat N),hlimT.comp (tendsto_add_atTop_nat N),?_⟩
  · intro i
    refine ⟨inv_pos.mpr (mul_pos (hA _) (hr _)), ?_⟩
    change (A (i+N)*r (i+N))⁻¹ * A (i+N) * r (i+N) = 1
    rw [mul_assoc, inv_mul_cancel₀ (mul_pos (hA _) (hr _)).ne']
  · intro i
    rw [integral_areaProbability (hM _), integral_areaProbability (hM _), hum, zero_div]
    exact ⟨rfl, hu_mass (i+N) (hN _ (Nat.le_add_left N i))⟩
  · intro i j hj
    change graphCoefficient (hM (i+N)) (bandGraph (hM (i+N)) hn B (c (i+N) • p (i+N))) j = 0
    rw [coefficient_bandGraph, if_neg hj]
  · intro i
    exact bandFunction_laplacian (hM (i+N)) hn B ℓ (c (i+N) • p (i+N))
  · simp_rw [integral_areaProbability (hM _)]
    exact hlimv.comp (tendsto_add_atTop_nat N)

end YauGap.Intrinsic
