module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace YauGap.Normalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated mean-value estimate on a ball: if all derivatives below order m
vanish at the center (apart from the function value), then a uniform
m-th derivative bound gives oscillation of order r^m. -/
theorem scalar_flat_oscillation {f : E → ℝ} {x y : E} {r C : ℝ}
    (hr : 0≤r) (hC : 0≤C) (hy : y∈closedBall x r) {m : ℕ} (hm : 0<m)
    (hsmooth : ∀ z∈closedBall x r, ContDiffAt ℝ (m:ℕ∞ω) f z)
    (hflat : ∀ j, 0<j → j<m → iteratedFDeriv ℝ j f x=0)
    (hbound : ∀ z∈closedBall x r, ‖iteratedFDeriv ℝ m f z‖≤C) :
    ‖f y-f x‖≤C*r^m := by
  have hx : x∈closedBall x r := mem_closedBall_self hr
  have hD : ∀ j ≤ m, 0<j → ∀ z∈closedBall x r, ‖iteratedFDeriv ℝ j f z‖≤C*r^(m-j) := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self =>
      intro _ z hz
      simpa using hbound z hz
    | of_succ j hj ih =>
      intro hj₀ z hz
      have hdiff (w : E) (hw : w∈closedBall x r) :
          DifferentiableAt ℝ (iteratedFDeriv ℝ j f) w :=
        (hsmooth w hw).differentiableAt_iteratedFDeriv (by exact_mod_cast (show j<m by omega))
      have hB (w : E) (hw : w∈closedBall x r) :
          ‖fderiv ℝ (iteratedFDeriv ℝ j f) w‖≤C*r^(m-(j+1)) := by
        rw [norm_fderiv_iteratedFDeriv]
        exact ih (by omega) w hw
      have hM := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hB (convex_closedBall x r) hx hz
      rw [hflat j hj₀ (by omega),sub_zero] at hM
      have hzr : ‖z-x‖≤r := by simpa [dist_eq_norm] using hz
      refine hM.trans ?_
      rw [show m-j=m-(j+1)+1 by omega,pow_succ,← mul_assoc]
      exact mul_le_mul_of_nonneg_left hzr (by positivity)
  have hdiff (z : E) (hz : z∈closedBall x r) : DifferentiableAt ℝ f z :=
    (hsmooth z hz).differentiableAt (by exact_mod_cast (show m ≠ 0 from hm.ne'))
  have hB (z : E) (hz : z∈closedBall x r) : ‖fderiv ℝ f z‖≤C*r^(m-1) := by
    rw [← norm_iteratedFDeriv_one]
    exact hD 1 hm (by omega) z hz
  have hM := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hB (convex_closedBall x r) hx hy
  have hyr : ‖y-x‖≤r := by simpa [dist_eq_norm] using hy
  refine hM.trans ?_
  rw [show m=m-1+1 by omega,pow_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hyr (by positivity)

/-- The flat critical stratum has image of Hausdorff dimension strictly
less than one, hence zero Lebesgue measure. -/
theorem scalar_flat_image_zero [FiniteDimensional ℝ E] {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) {m : ℕ} (hsmooth : ContDiffOn ℝ (m:ℕ∞ω) f U)
    (hm : Module.finrank ℝ E<m)
    (s : Set E) (hs : s⊆U)
    (hflat : ∀ x∈s, ∀ j, 0<j → j<m → iteratedFDeriv ℝ j f x=0) :
    volume (f '' s)=0 := by
  have hm₀ : 0<m := by omega
  have hloc (x : E) (hx : x∈s) : ∃ C : ℝ≥0, ∃ t∈𝓝[s] x, HolderOnWith C (m:ℝ≥0) f t := by
    have hcont := (hsmooth x (hs hx)).contDiffAt (hU.mem_nhds (hs hx))
    have hN := (hcont.continuousAt_iteratedFDeriv (k := m) (by simp)).norm
    have hB : ∀ᶠ y in 𝓝 x, ‖iteratedFDeriv ℝ m f y‖ < ‖iteratedFDeriv ℝ m f x‖+1 :=
      hN.eventually (gt_mem_nhds (by linarith))
    have hI : U ∩ {y | ‖iteratedFDeriv ℝ m f y‖ < ‖iteratedFDeriv ℝ m f x‖+1} ∈ 𝓝 x :=
      inter_mem (hU.mem_nhds (hs hx)) hB
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hI
    let C : ℝ≥0 := ⟨‖iteratedFDeriv ℝ m f x‖+1,by positivity⟩
    refine ⟨C,s∩ball x (r/4),inter_mem_nhdsWithin _ (ball_mem_nhds x (by positivity)),?_⟩
    intro a ha b hb
    have hδ : dist a b<r/2 := by
      have := dist_triangle a x b
      rw [dist_comm x b] at this
      have ha' : dist a x<r/4 := ha.2
      have hb' : dist b x<r/4 := hb.2
      exact this.trans_lt (by linarith)
    have hsmall : closedBall a (dist a b)⊆ball x r := by
      intro z hz
      have hza : dist z a≤dist a b := hz
      have hax : dist a x<r/4 := ha.2
      exact (dist_triangle z a x).trans_lt (by linarith)
    have h' := scalar_flat_oscillation (dist_nonneg (x := a) (y := b))
      (show 0≤(C:ℝ) from C.property)
      (show b∈closedBall a (dist a b) from by rw [mem_closedBall,dist_comm])
      hm₀ (fun z hz => (hsmooth z (hball (hsmall hz)).1).contDiffAt
        (hU.mem_nhds (hball (hsmall hz)).1))
      (hflat a ha.1) (fun z hz => le_of_lt (hball (hsmall hz)).2)
    have hreal : dist (f a) (f b)≤(C:ℝ)*dist a b^(m:ℝ) := by
      rw [dist_eq_norm,Real.rpow_natCast,norm_sub_rev]
      exact h'
    rw [eDist_nnDist,eDist_nnDist,← ENNReal.coe_rpow_of_nonneg _ (by positivity),← ENNReal.coe_mul,
      ENNReal.coe_le_coe]
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_mul,NNReal.coe_rpow]
    simpa only [dist_nnDist,NNReal.coe_natCast] using hreal

  have hdim := dimH_image_le_of_locally_holder_on (show 0<(m:ℝ≥0) by exact_mod_cast hm₀) hloc
  have hds : dimH s≤Module.finrank ℝ E := by rw [← Real.dimH_univ_eq_finrank E]; exact dimH_mono (subset_univ s)
  have hlt : dimH (f '' s)<(1:ℝ≥0∞) := hdim.trans_lt (by
    refine (ENNReal.div_le_div_right hds _).trans_lt ?_
    rw [ENNReal.div_lt_iff (Or.inl (by exact_mod_cast hm₀.ne')) (Or.inl (by simp)),one_mul]
    exact_mod_cast hm)
  rw [← hausdorffMeasure_real]
  exact hausdorffMeasure_of_dimH_lt (d := 1) hlt

end YauGap.Normalization
