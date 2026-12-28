module

public import YauGap.Spectral.NormalChainACLFibers
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Topology.Sequences

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Interval Topology

namespace YauGap.Spectral

/-- A weakly converging sequence lying in a convex jet class has actual
strong approximants from the same class. In particular this applies to
the real linear jet graph before taking its Sobolev completion. -/
theorem normal_chain_convex_weak_to_strong {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : Set H) (hA : Convex ℝ A) (f : ℕ → H) (u : H) (hf : ∀ i, f i ∈ A)
    (hWeak : Tendsto (fun i => toWeakSpace ℝ H (f i)) atTop (𝓝 (toWeakSpace ℝ H u))) :
    ∃ g : ℕ → H, (∀ i, g i ∈ A) ∧ Tendsto g atTop (𝓝 u) := by
  have hC : toWeakSpace ℝ H u ∈ closure (toWeakSpace ℝ H '' A) :=
    mem_closure_of_tendsto hWeak (.of_forall fun i => mem_image_of_mem _ (hf i))
  rw [← hA.toWeakSpace_closure ℝ] at hC
  obtain ⟨u', hu', heq⟩ := hC
  have hu : u ∈ closure A := (toWeakSpace ℝ H).injective heq ▸ hu'
  exact mem_closure_iff_seq_limit.mp hu

private theorem normal_chain_eLpNorm_two_to_one_limit {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] (v : ℕ → S → ℝ)
    (hv : ∀ i, AEStronglyMeasurable (v i) μ)
    (h : Tendsto (fun i => eLpNorm (v i) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal ‖v i x‖ ∂μ) atTop (𝓝 0) := by
  let C := μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hPow : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal := by norm_num
  have hC : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hPow (measure_ne_top μ _)
  have hLim : Tendsto (fun i => eLpNorm (v i) 2 μ * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const h (Or.inr hC)
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hLim ε hε] with i hi
  simp_rw [ofReal_norm]
  rw [← eLpNorm_one_eq_lintegral_eNorm (hv i)]
  exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (hv i)).trans hi

/-- Strong first-order L² approximation in a finite coordinate box
gives the actual ACL representative and the derivative almost
everywhere on the fibers, including a.e. agreement on the closed interval. -/
theorem normal_chain_acl_fibers_of_L2 {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (a b : ℝ) (hab : a < b)
    (F G : Y × ℝ → ℝ) (f g : ℕ → Y × ℝ → ℝ)
    (hF : ∀ y, ContinuousOn (fun t => F (y,t)) (Icc a b))
    (hFm : Measurable F) (hGm : Measurable G)
    (hfm : ∀ i, Measurable (f i)) (hgm : ∀ i, Measurable (g i))
    (hF2 : MemLp F 2 (μ.prod (volume.restrict (Icc a b))))
    (hG2 : MemLp G 2 (μ.prod (volume.restrict (Icc a b))))
    (hf2 : ∀ i, MemLp (f i) 2 (μ.prod (volume.restrict (Icc a b))))
    (hg2 : ∀ i, MemLp (g i) 2 (μ.prod (volume.restrict (Icc a b))))
    (hLine : ∀ i y t, t ∈ Icc a b → f i (y,t) - f i (y,a) = ∫ s in a..t, g i (y,s))
    (hL2F : Tendsto (fun i => eLpNorm (f i - F) 2 (μ.prod (volume.restrict (Icc a b)))) atTop (𝓝 0))
    (hL2G : Tendsto (fun i => eLpNorm (g i - G) 2 (μ.prod (volume.restrict (Icc a b)))) atTop (𝓝 0)) :
    ∀ᵐ y ∂μ, AbsolutelyContinuousOnInterval (fun t => F (y,t)) a b ∧
      deriv (fun t => F (y,t)) =ᵐ[volume.restrict (Icc a b)] fun t => G (y,t) := by
  let ν := (volume : Measure ℝ).restrict (Icc a b)
  let : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  have h₂ : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  apply normal_chain_acl_fibers_of_L1 μ a b hab F G f g hF hFm hGm hfm hgm
    (hF2.integrable h₂) (hG2.integrable h₂) (fun i => (hf2 i).integrable h₂)
    (fun i => (hg2 i).integrable h₂) hLine
  · exact normal_chain_eLpNorm_two_to_one_limit (μ.prod ν) (fun i => f i - F)
      (fun i => ((hfm i).sub hFm).aestronglyMeasurable) hL2F
  · exact normal_chain_eLpNorm_two_to_one_limit (μ.prod ν) (fun i => g i - G)
      (fun i => ((hgm i).sub hGm).aestronglyMeasurable) hL2G

end YauGap.Spectral
