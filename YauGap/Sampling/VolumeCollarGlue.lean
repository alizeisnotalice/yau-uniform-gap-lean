module

public import YauGap.Sampling.VolumeSphereSmooth
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal Gradient InnerProductSpace Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι]

/-- The tangential gradient of a finite smooth sum is the corresponding
sum of tangential gradients. -/
theorem sphereVolumeGradient_finset_sum {s : Finset ι} (Z : ι → F → ℝ) (x : F)
    (hZ : ∀ i ∈ s, DifferentiableAt ℝ (Z i) x) :
    sphereVolumeGradient (fun y => ∑ i ∈ s, Z i y) x = ∑ i ∈ s, sphereVolumeGradient (Z i) x := by
  classical
  have h_sum : gradient (fun y => ∑ i ∈ s, Z i y) x = ∑ i ∈ s, gradient (Z i) x := by
    simp only [gradient, fderiv_fun_sum hZ, map_sum]
  rw [sphereVolumeGradient, h_sum, sum_inner, Finset.sum_smul, ← Finset.sum_sub_distrib]
  rfl

variable [MeasurableSpace F] [BorelSpace F]

/-- Finite gluing of the local approximants after multiplication by their
chart cutoffs. Exact common trace, eventual equality off the interface,
and uniform tangential derivative bounds carry to the global sum and
its quadratic volume energy. -/
theorem exists_sphereSmoothApprox_of_finite_local_blends
    (ν μ : Measure (sphere (0 : F) 1)) [IsFiniteMeasure ν]
    (z : ι → F → ℝ) (U : ι → ℕ → F → ℝ) (hU : ∀ i j, ContDiff ℝ 1 (U i j))
    (L : ι → ℝ) (hL : ∀ i, 0 ≤ L i)
    (h_trace : ∀ i j, (fun x : sphere (0 : F) 1 => U i j x.1) =ᵐ[μ] fun x => z i x.1)
    (h_away : ∀ i, ∀ᵐ x : sphere (0 : F) 1 ∂ν, ∀ᶠ j in atTop, U i j =ᶠ[𝓝 x.1] z i)
    (h_grad : ∀ i j (x : sphere (0 : F) 1), ‖sphereVolumeGradient (U i j) x.1‖ ≤ L i) :
    ∃ Z : ℕ → F → ℝ,
      (∀ j, ContDiff ℝ 1 (Z j)) ∧
      (∀ j, (fun x : sphere (0 : F) 1 => Z j x.1) =ᵐ[μ] fun x => ∑ i, z i x.1) ∧
      (∀ᵐ x ∂ν, Tendsto (fun j => Z j x.1) atTop (𝓝 (∑ i, z i x.1))) ∧
      (∀ᵐ x ∂ν, DifferentiableAt ℝ (fun y => ∑ i, z i y) x.1) ∧
      Integrable (fun x => ‖sphereVolumeGradient (fun y => ∑ i, z i y) x.1‖ ^ 2) ν ∧
      Tendsto (fun j => ∫⁻ x, (ENNReal.ofReal ‖sphereVolumeGradient (Z j) x.1‖) ^ (2 : ℕ) ∂ν)
        atTop (𝓝 (∫⁻ x, (ENNReal.ofReal ‖sphereVolumeGradient (fun y => ∑ i, z i y) x.1‖) ^ (2 : ℕ) ∂ν)) := by
  classical
  let Z (j : ℕ) (y : F) := ∑ i, U i j y
  let Z₀ (y : F) := ∑ i, z i y
  have h_smooth (j : ℕ) : ContDiff ℝ 1 (Z j) := ContDiff.sum (fun i _ => hU i j)
  have h_trace_sum (j : ℕ) : (fun x : sphere (0 : F) 1 => Z j x.1) =ᵐ[μ] fun x => Z₀ x.1 := by
    filter_upwards [ae_all_iff.2 (fun i => h_trace i j)] with x hx
    exact Finset.sum_congr rfl (fun i _ => hx i)
  have h_near : ∀ᵐ x : sphere (0 : F) 1 ∂ν, ∀ᶠ j in atTop, Z j =ᶠ[𝓝 x.1] Z₀ := by
    filter_upwards [ae_all_iff.2 h_away] with x hx
    filter_upwards [eventually_all.2 hx] with j hj
    filter_upwards [eventually_all.2 hj] with y hy
    exact Finset.sum_congr rfl (fun i _ => hy i)
  have h_val : ∀ᵐ x : sphere (0 : F) 1 ∂ν, Tendsto (fun j => Z j x.1) atTop (𝓝 (Z₀ x.1)) := by
    filter_upwards [h_near] with x hx
    exact tendsto_const_nhds.congr' (hx.mono (fun _ hj => hj.self_of_nhds.symm))
  have h_diff : ∀ᵐ x : sphere (0 : F) 1 ∂ν, DifferentiableAt ℝ Z₀ x.1 := by
    filter_upwards [h_near] with x hx
    obtain ⟨j, hj⟩ := hx.exists
    exact ((h_smooth j).differentiable (by norm_num) x.1).congr_of_eventuallyEq hj.symm
  have h_grad_sum (j : ℕ) (x : sphere (0 : F) 1) : ‖sphereVolumeGradient (Z j) x.1‖ ≤ ∑ i, L i := by
    change ‖sphereVolumeGradient (fun y => ∑ i, U i j y) x.1‖ ≤ _
    rw [sphereVolumeGradient_finset_sum _ _ (fun i _ => (hU i j).differentiable (by norm_num) x.1)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => h_grad i j x))
  let Lall := ∑ i, L i
  have h_geq : ∀ᵐ x : sphere (0 : F) 1 ∂ν,
      ∀ᶠ j in atTop, sphereVolumeGradient (Z j) x.1 = sphereVolumeGradient Z₀ x.1 := by
    filter_upwards [h_near] with x hx
    filter_upwards [hx] with j hj
    simp only [sphereVolumeGradient, gradient, hj.fderiv_eq]
  have h_real_lim : ∀ᵐ x : sphere (0 : F) 1 ∂ν,
      Tendsto (fun j => ‖sphereVolumeGradient (Z j) x.1‖ ^ 2) atTop
        (𝓝 (‖sphereVolumeGradient Z₀ x.1‖ ^ 2)) := by
    filter_upwards [h_geq] with x hx
    exact tendsto_const_nhds.congr' (hx.mono (fun _ hj => congrArg (fun v : F => ‖v‖ ^ 2) hj.symm))
  have h_int : Integrable (fun x : sphere (0 : F) 1 => ‖sphereVolumeGradient Z₀ x.1‖ ^ 2) ν := by
    apply Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
      (fun j => (((continuous_sphereVolumeGradient _ (h_smooth j)).norm.comp
        continuous_subtypeVal).pow 2).aestronglyMeasurable) h_real_lim) (Lall ^ 2)
    filter_upwards [h_geq] with x hx
    obtain ⟨j, hj⟩ := hx.exists
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← hj]
    exact pow_le_pow_left₀ (norm_nonneg _) (h_grad_sum j x) _
  refine ⟨Z, h_smooth, h_trace_sum, h_val, h_diff, h_int, ?_⟩
  apply tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal (Lall ^ 2))
  · intro j
    exact (((continuous_sphereVolumeGradient _ (h_smooth j)).norm.comp
      continuous_subtypeVal).measurable.ennreal_ofReal).pow_const _
  · intro j
    exact Eventually.of_forall (fun x => by
      change ENNReal.ofReal ‖sphereVolumeGradient (Z j) x.1‖ ^ (2 : ℕ) ≤ ENNReal.ofReal (Lall ^ 2)
      rw [← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (h_grad_sum j x) _))
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)
  · filter_upwards [h_near] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with j hj
    have h_eq : sphereVolumeGradient (Z j) x.1 = sphereVolumeGradient Z₀ x.1 := by
      simp only [sphereVolumeGradient, gradient, hj.fderiv_eq]
    rw [h_eq]

end YauGap.Sampling
