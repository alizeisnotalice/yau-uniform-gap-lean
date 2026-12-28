module

public import YauGap.Spectral.NormalChainPhysicalBudget
public import YauGap.Spectral.NormalChainResidual
public import YauGap.Normal.First
public import YauGap.Hodge.TraceGradient

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent YauGap.Hodge YauGap.Sampling

namespace YauGap.Spectral

variable {n : ℕ}

/-- Actual centered test product, including the finite positive area
and the exact identity with the uncentered bilinear test. -/
theorem normal_chain_centered_product_test {M : Set (E (n+2))}
    (hM : Hypersurface M) (g : testSpace hM) (a φ : E (n+2)→ℝ)
    (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ)
    (hg : (embed hM g).val=surfaceL2 hM a ha.continuous) (C : ℝ)
    (hφB : ∀ᵐ y ∂surfaceMeasure M, |φ y|≤C)
    (hgradB : ∀ᵐ y ∂surfaceMeasure M, ‖surfaceGradient M φ y‖≤C) :
    ∃ z : testSpace hM,
      B hM z g=thresholdForm M (fun y=>φ y*a y) a ∧
      B hM z z≤2*C^2*(dirichletEnergy M a+∫ y,a y^2 ∂surfaceMeasure M) := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  let f y := φ y*a y
  let d : ℝ := (∫ y,f y ∂surfaceMeasure M)/(surfaceMeasure M).real univ
  let b y := f y-d
  have hf : ContDiff ℝ ∞ f := hφ.mul ha
  have hb : ContDiff ℝ ∞ b := hf.sub contDiff_const
  have hm : 0<(surfaceMeasure M).real univ := ENNReal.toReal_pos (surfaceMeasure_pos hM).ne' (measure_ne_top _ _)
  have hb₀ : ∫ y,b y ∂surfaceMeasure M=0 := by
    dsimp only [b]
    rw [integral_sub (integrable_surface_of_continuous hM hf.continuous) (integrable_const _),
      integral_const,smul_eq_mul]
    dsimp only [d]
    rw [mul_div_cancel₀ _ hm.ne',sub_self]
  let z := ofMeanZero hM hb hb₀
  have hz : z.val=smoothPair hM b hb := rfl
  have hga := repr_of_value hM g ha hg
  refine ⟨z,?_,?_⟩
  · rw [B_eq hM hz hga]
    exact thresholdForm_sub_const_left_of_mean_zero hM hf.continuous ha.continuous (repr_mean hM hga) d
  · rw [B_eq hM hz hz,thresholdForm,dirichletForm_self,surfaceInner_self]
    have hMass : 0≤surfaceMass M b := integral_nonneg fun _=>sq_nonneg _
    refine (sub_le_self _ (mul_nonneg (by positivity) hMass)).trans ?_
    exact normal_chain_surface_product_energy hM a φ (ha.of_le (by simp)) (hφ.of_le (by simp)) C d hφB hgradB

/-- Original intrinsic residual of a centered trace tested against
the product of that trace with one fixed smooth cut-off. -/
theorem normal_chain_actual_intrinsic_residual (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (g : ∀ i,testSpace (hM i)) (a : ℕ→E (n+2)→ℝ)
    (ha : ∀ i,ContDiff ℝ ∞ (a i))
    (hRep : ∀ i,(embed (hM i) (g i)).val=surfaceL2 (hM i) (a i) (ha i).continuous)
    (hSmall : Tendsto (fun i=>B (hM i) (g i) (g i)) atTop (𝓝 0))
    (K : ℝ) (hBound : ∀ i,dirichletEnergy (M i) (a i)+∫ y,(a i y)^2 ∂surfaceMeasure (M i)≤K)
    (φ : E (n+2)→ℝ) (hφ : ContDiff ℝ ∞ φ) (C : ℝ)
    (hφB : ∀ i,∀ᵐ y ∂surfaceMeasure (M i),|φ y|≤C)
    (hgradB : ∀ i,∀ᵐ y ∂surfaceMeasure (M i),‖surfaceGradient (M i) φ y‖≤C) :
    Tendsto (fun i=>thresholdForm (M i) (fun y=>φ y*a i y) (a i)) atTop (𝓝 0) := by
  choose z hz hZ using fun i=>normal_chain_centered_product_test (hM i) (g i) (a i) φ (ha i) hφ
    (hRep i) C (hφB i) (hgradB i)
  let b i : testSpace (hM i) →ₗ[ℝ] testSpace (hM i) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y=>B (hM i) x y) (fun x y z=>by simp) (fun c x y=>by simp)
      (fun x y z=>by simp) (fun c x y=>by simp)
  have hEq (i:ℕ) (x y:testSpace (hM i)) : b i x y=B (hM i) x y := rfl
  have h := normal_chain_intrinsic_residual_vanishes b g z
    (fun i x y=>by simp only [hEq];exact B_symm (hM i) x y)
    (fun i x=> B_nonneg (hM i) hn x) hSmall (2*C^2*K)
    (fun i=> (hZ i).trans (mul_le_mul_of_nonneg_left (hBound i) (by positivity)))
  exact h.congr (fun i=>by rw [hEq,B_symm,hz])

/-- Exact expanded product residual. -/
theorem normal_chain_intrinsic_product_identity {M:Set (E (n+2))}
    (hM : Hypersurface M) (a φ:E (n+2)→ℝ) (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ) :
    thresholdForm M (fun y=>φ y*a y) a =
      (∫ y,φ y*‖surfaceGradient M a y‖^2+
        a y*⟪surfaceGradient M a y,surfaceGradient M φ y⟫_ℝ ∂surfaceMeasure M) -
        (n:ℝ)/2*(∫ y,φ y*(a y)^2 ∂surfaceMeasure M) := by
  unfold thresholdForm dirichletForm surfaceInner
  congr 1
  · apply integral_congr_ae
    exact ae_of_all _ fun y=>by
      change ⟪surfaceGradient M (fun z=>φ z*a z) y,surfaceGradient M a y⟫_ℝ=
        φ y*‖surfaceGradient M a y‖^2+a y*⟪surfaceGradient M a y,surfaceGradient M φ y⟫_ℝ
      rw [local_surfaceGradient_product M φ a y (hφ.differentiable (by simp) y) (ha.differentiable (by simp) y),
        inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
        real_inner_comm (surfaceGradient M φ y) (surfaceGradient M a y)]
  · congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by ring

end YauGap.Spectral
