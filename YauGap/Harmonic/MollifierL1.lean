module

public import YauGap.Harmonic.BoundaryMollifier
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Norm bounds for interior smoothing and affine change of variables -/

@[expose] public noncomputable section

open scoped ContDiff Convolution ENNReal MeasureTheory Topology Pointwise
open Filter MeasureTheory Set Metric

namespace YauGap.Harmonic

variable {n : ℕ}

theorem integrable_mollify {ρ f : E n → ℝ} (hρ : Integrable ρ) (hf : Integrable f) :
    Integrable (mollify ρ f) :=
  hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hρ

theorem mollify_sub {ρ f g : E n → ℝ} (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) :
    mollify ρ (fun x => f x - g x) = mollify ρ f - mollify ρ g := by
  funext x
  change (∫ y, (f y - g y) * ρ (x-y)) =
    (∫ y, f y * ρ (x-y)) - ∫ y, g y * ρ (x-y)
  simp_rw [sub_mul]
  exact integral_sub (hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf hρ x)
    (hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hg hρ x)

theorem integral_norm_mollify_le {ρ f : E n → ℝ} (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) (hn : ∀ x, 0 ≤ ρ x) (hu : ∫ x, ρ x = 1) (hf : Integrable f) :
    (∫ x, ‖mollify ρ f x‖) ≤ ∫ x, ‖f x‖ := by
  have hρI : Integrable ρ := hρ.integrable_of_hasCompactSupport hc
  have h := integral_convolution (μ := (volume : Measure (E n))) (ContinuousLinearMap.mul ℝ ℝ)
    hf.norm hρI
  change (∫ x, mollify ρ (fun y => ‖f y‖) x) = _ at h
  change (∫ x, mollify ρ (fun y => ‖f y‖) x) = (∫ x, ‖f x‖) * ∫ x, ρ x at h
  rw [hu, mul_one] at h
  rw [← h]
  apply integral_mono (integrable_mollify hρI hf).norm (integrable_mollify hρI hf.norm)
  intro x
  change ‖∫ y, f y * ρ (x-y)‖ ≤ ∫ y, ‖f y‖ * ρ (x-y)
  simpa only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hn _)] using
    (norm_integral_le_integral_norm (fun y => f y * ρ (x-y)))

theorem integral_norm_affine_le {K : Set (E n)} {f : E n → ℝ} (hf : Integrable f)
    {a : ℝ} (ha : 1/2 ≤ a) (b : E n) :
    (∫ x in K, ‖f (a • x + b)‖) ≤ (2 : ℝ)^n * ∫ x, ‖f x‖ := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hI : Integrable (fun y => ‖f (y+b)‖) := hf.norm.comp_add_right b
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun y => ‖f (y+b)‖) K ha0, smul_eq_mul,
    finrank_euclideanSpace_fin]
  have hbound := setIntegral_mono_set hI.integrableOn
    (Eventually.of_forall (fun y : E n => norm_nonneg (f (y+b))))
    (Eventually.of_forall (subset_univ (a • K)))
  have heq : (∫ y, ‖f (y+b)‖) = ∫ y, ‖f y‖ :=
    integral_add_right_eq_self (fun y : E n => ‖f y‖) b
  rw [Measure.restrict_univ, heq] at hbound
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans
    (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => norm_nonneg _))
  rw [← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr ha0.le)
    ((inv_le_iff_one_le_mul₀ ha0).mpr (by linarith)) n

private theorem integrable_comp_affine {f : E n → ℝ} (hf : Integrable f)
    {a : ℝ} (ha : a ≠ 0) (b : E n) : Integrable (fun x => f (a • x+b)) :=
  (hf.comp_add_right b).comp_smul ha

/-- The affine-transported mollifications converge in L¹ on a fixed compact set. -/
theorem tendsto_mollify_affine_L1 {K : Set (E n)} (hK : IsCompact K)
    {f : E n → ℝ} (hf : Integrable f)
    (ρ : ℕ → ContDiffBump (0 : E n)) (a : ℕ → ℝ) (b : ℕ → E n)
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 0))
    (ha2 : ∀ j, 1/2 ≤ a j) (hρ : Tendsto (fun j => (ρ j).rOut) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x in K, ‖mollify ((ρ j).normed volume) f (a j • x + b j) - f x‖)
      atTop (𝓝 0) := by
  have hKfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  let C : ℝ := (2:ℝ)^n
  have hC : 0 < C := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (4 * (C+1))
  have hδ : 0 < δ := by positivity
  have hf1 : MemLp f (ENNReal.ofReal 1) volume := by simpa using memLp_one_iff_integrable.mpr hf
  obtain ⟨g, hgK, hfg, hg, _⟩ := hf1.exists_hasCompactSupport_integral_rpow_sub_le one_pos hδ
  simp only [Real.rpow_one] at hfg
  have hgI : Integrable g := hg.integrable_of_hasCompactSupport hgK
  let d : ℝ := ε / (4 * (volume.real K+1))
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuous_iff.mp
    (hgK.uniformContinuous_of_continuous hg) (d/2) (by positivity)
  obtain ⟨R,hR⟩ := (hK.image continuous_norm).bddAbove
  have hparam : Tendsto (fun j => |a j-1| * R + ‖b j‖) atTop (𝓝 0) := by
    simpa using ((ha.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs.mul_const R).add hb.norm
  filter_upwards [hparam.eventually (gt_mem_nhds hη), hρ.eventually (gt_mem_nhds hη)] with j hj hrad
  let B := (ρ j).normed (volume : Measure (E n))
  let S (x : E n) := a j • x + b j
  let M (u : E n → ℝ) := mollify B u
  have hshift (x : E n) (hx : x ∈ K) : dist (S x) x < η := by
    change dist (a j • x + b j) x < η
    rw [dist_eq_norm, show a j • x+b j-x = (a j-1) • x+b j by
      rw [sub_smul, one_smul]; abel]
    exact ((norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_left (hR ⟨x,hx,rfl⟩) (abs_nonneg _)) le_rfl)).trans_lt hj
  have hB : Continuous B := (ρ j).continuous_normed
  have hBc : HasCompactSupport B := (ρ j).hasCompactSupport_normed
  have hBI : Integrable B := hB.integrable_of_hasCompactSupport hBc
  have hB1 : ∫ x, B x = 1 := (ρ j).integral_normed
  have hBn (x : E n) : 0 ≤ B x := (ρ j).nonneg_normed (μ := volume) x
  have hbas : ∀ x ∈ K, ‖M g (S x) - g x‖ ≤ d := by
    intro x hx
    have heq : M g = B ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
      funext z
      change (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] B) z = _
      rw [convolution_mul_swap]
      change (∫ y, g (z-y) * B y) = ∫ y, B y * g (z-y)
      exact integral_congr_ae (Eventually.of_forall fun y => mul_comm (g (z-y)) (B y))
    have hnear : ∀ y ∈ ball (S x) (ρ j).rOut, dist (g y) (g (S x)) ≤ d/2 :=
      fun y hy => (hmod ((mem_ball.mp hy).trans hrad)).le
    have hm := (ρ j).dist_normed_convolution_le (μ := volume) hg.aestronglyMeasurable hnear
    rw [← heq, dist_eq_norm] at hm
    exact (norm_sub_le_norm_sub_add_norm_sub (M g (S x)) (g (S x)) (g x)).trans
      (by rw [← dist_eq_norm (g (S x)) (g x)]; linarith [hmod (hshift x hx)])
  have ha0 : a j ≠ 0 := by linarith [ha2 j]
  have hiF := integrable_comp_affine (integrable_mollify hBI hf) ha0 (b j)
  have hiG := integrable_comp_affine (integrable_mollify hBI hgI) ha0 (b j)
  have hiFG := integrable_comp_affine (integrable_mollify hBI (hf.sub hgI)) ha0 (b j)
  have hmid : (∫ x in K, ‖M g (S x)-g x‖) ≤ volume.real K*d := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (hiG.sub hgI).norm.integrableOn (integrableOn_const hKfin)
      hK.measurableSet hbas
  have hleft : (∫ x in K, ‖M (fun q => f q-g q) (S x)‖) ≤ C*δ :=
    (integral_norm_affine_le (integrable_mollify hBI (hf.sub hgI)) (ha2 j) (b j)).trans
      (mul_le_mul_of_nonneg_left ((integral_norm_mollify_le hB hBc hBn hB1 (hf.sub hgI)).trans hfg) hC.le)
  have hright : (∫ x in K, ‖g x-f x‖) ≤ δ := by
    have hm := integral_mono_measure (μ := (volume : Measure (E n)).restrict K)
      Measure.restrict_le_self (Eventually.of_forall fun x => norm_nonneg (f x-g x)) (hf.sub hgI).norm
    have hm' : (∫ x in K, ‖f x-g x‖) ≤ ∫ x, ‖f x-g x‖ := hm
    exact (by simpa only [norm_sub_rev (f _)] using hm'.trans hfg)
  have hmain : (∫ x in K, ‖M f (S x)-f x‖) ≤ C*δ + volume.real K*d + δ := by
    let A (x : E n) := ‖M (fun q => f q-g q) (S x)‖
    let B₁ (x : E n) := ‖M g (S x)-g x‖
    let C₁ (x : E n) := ‖g x-f x‖
    have hAI : IntegrableOn A K volume := hiFG.norm.integrableOn
    have hBI₁ : IntegrableOn B₁ K volume := (hiG.sub hgI).norm.integrableOn
    have hCI : IntegrableOn C₁ K volume := (hgI.sub hf).norm.integrableOn
    have hFI : IntegrableOn (fun x => ‖M f (S x)-f x‖) K volume := (hiF.sub hf).norm.integrableOn
    have hmono := setIntegral_mono_on hFI ((hAI.add hBI₁).add hCI)
      hK.measurableSet (fun x _ => show ‖M f (S x)-f x‖ ≤ A x+B₁ x+C₁ x by
        have he := congrFun (mollify_sub hB hBc hf.locallyIntegrable hgI.locallyIntegrable) (S x)
        change M (fun q => f q - g q) (S x) = M f (S x) - M g (S x) at he
        change ‖M f (S x)-f x‖ ≤ ‖M (fun q => f q-g q) (S x)‖ + ‖M g (S x)-g x‖ + ‖g x-f x‖
        rw [he]
        exact (norm_sub_le_norm_sub_add_norm_sub (M f (S x)) (g x) (f x)).trans
          (add_le_add (norm_sub_le_norm_sub_add_norm_sub (M f (S x)) (M g (S x)) (g x)) le_rfl))
    refine hmono.trans ?_
    change (∫ x in K, (A x+B₁ x)+C₁ x) ≤ C*δ + volume.real K*d + δ
    rw [← show (∫ x in K, A x+B₁ x) + ∫ x in K, C₁ x =
        (∫ x in K, (A x+B₁ x)+C₁ x) from (integral_add (hAI.add hBI₁) hCI).symm,
      integral_add hAI hBI₁]
    exact add_le_add (add_le_add hleft hmid) hright
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  apply hmain.trans_lt
  have hC' : C*δ + δ = ε/4 := by dsimp [δ]; field_simp
  have hd' : volume.real K*d ≤ ε/4 := by
    dsimp [d]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg hε.le (show 0 ≤ volume.real K from measureReal_nonneg)]
  linarith

end YauGap.Harmonic
