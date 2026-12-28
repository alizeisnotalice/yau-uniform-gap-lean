module

public import YauGap.Green.Field
public import YauGap.Green.Localization
public import YauGap.Poincare.Surface

/-! # Green's first identity on a closed embedded hypersurface -/

@[expose] public noncomputable section

namespace YauGap.Green

open MeasureTheory Geometry Filter Function Set
open scoped Topology ContDiff InnerProductSpace

variable {n : ℕ} {U : Set (E n)} {M : Set (E (n+2))} {X : E n → E (n+2)}
  {u : E n} {f g L : E (n+2) → ℝ}

/-- Agreement of a scalar function with the intrinsic Laplacian on every chart. -/
def IsLaplacian (M : Set (E (n+2))) (f L : E (n+2) → ℝ) : Prop :=
  ∀ U X, Patch M U X → ∀ u ∈ U, localLaplacian X (f ∘ X) u = L (X u)

def greenIntegrand (M : Set (E (n+2))) (f L g : E (n+2) → ℝ) (x : E (n+2)) : ℝ :=
  g x * L x + ⟪surfaceGradient M f x, surfaceGradient M g x⟫_ℝ

theorem integrable_greenIntegrand (hM : Hypersurface M)
    (hf : ContDiff ℝ ∞ f) (hL : ContinuousOn L M) (hg : ContDiff ℝ ∞ g) :
    Integrable (greenIntegrand M f L g) (surfaceMeasure M) :=
  (surface_integrable_of_continuousOn hM (hg.continuous.continuousOn.mul hL)).add
    (integrable_surfaceGradient_inner hM (hf.of_le (by simp)) (hg.of_le (by simp)))

theorem greenIntegrand_off (M : Set (E (n+2))) (f L g : E (n+2) → ℝ)
    {x : E (n+2)} (hx : x ∉ tsupport g) : greenIntegrand M f L g x = 0 := by
  have hxg : g x = 0 := Classical.byContradiction fun hne => hx (subset_tsupport g hne)
  simp [greenIntegrand, surfaceGradient, gradient, hxg, fderiv_of_notMem_tsupport ℝ hx]

theorem green_single_chart (hM : Hypersurface M) (h : Patch M U X)
    (hf : ContDiff ℝ ∞ f) (hL : ContinuousOn L M) (hΔ : IsLaplacian M f L)
    (hg : ContDiff ℝ ∞ g) (hs : M ∩ tsupport g ⊆ X '' U) :
    (∫ x, greenIntegrand M f L g x ∂surfaceMeasure M) = 0 := by
  have hi := integrable_greenIntegrand hM hf hL hg
  have ha : ∀ᵐ x ∂surfaceMeasure M, x ∉ X '' U → greenIntegrand M f L g x = 0 := by
    have hm : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
    filter_upwards [hm] with x hx hxu
    exact greenIntegrand_off M f L g (fun hxt => hxu (hs ⟨hx, hxt⟩))
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero ha,
    Area.integral_surface_chart h h.1.measurableSet (Subset.refl _) hi.aestronglyMeasurable.restrict]
  obtain ⟨hc, hsU⟩ := pullTest_compact h hM.1 hs
  let B := testField U X f g
  have hB : HasCompactSupport B :=
    hc.of_isClosed_subset (isClosed_tsupport _) (testField_support U X f g)
  have hBo : ∀ x, x ∉ U → euclideanDivergence B x = 0 :=
    fun _ hx => euclideanDivergence_off fun hb => hx (hsU (testField_support U X f g hb))
  refine Eq.trans (b := ∫ u in U, euclideanDivergence B u) ?_ ?_
  · apply setIntegral_congr_fun h.1.measurableSet
    intro x hx
    change _ = euclideanDivergence (testField U X f g) x
    rw [divergence_testField h hx hf hg, hΔ U X h x hx]
    rfl
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero hBo]
    exact integral_divergence_zero ((smooth_testField h hf hg hsU).of_le (by simp)) hB


/-- Green's identity with the Laplacian defined by metric contraction in the
given regular charts and with the induced Hausdorff measure. -/
theorem green_first (hM : Hypersurface M)
    (hf : ContDiff ℝ ∞ f) (hL : ContinuousOn L M) (hΔ : IsLaplacian M f L)
    (hg : ContDiff ℝ ∞ g) :
    dirichletForm M f g = -(∫ x, g x * L x ∂surfaceMeasure M) := by
  let P (b : E (n+2) → ℝ) := (∫ x, greenIntegrand M f L b x ∂surfaceMeasure M) = 0
  have hP : P g := by
    refine localize_test hM.1 P ?_ ?_ ?_ g hg
    · intro b _ hs
      change (∫ x, greenIntegrand M f L b x ∂surfaceMeasure M) = 0
      apply integral_eq_zero_of_ae
      have hm : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
      filter_upwards [hm] with x hx
      exact greenIntegrand_off M f L b (Set.disjoint_left.mp hs hx)
    · intro a b ha hb hPa hPb
      have hlin : greenIntegrand M f L (fun y => a y + b y) =
          fun y => greenIntegrand M f L a y + greenIntegrand M f L b y := by
        funext x
        have hadd : surfaceGradient M (fun y => a y + b y) x =
            surfaceGradient M a x + surfaceGradient M b x := by
          simpa only [one_mul, one_smul] using surfaceGradient_add_mul (M := M)
            (ha.differentiable (by simp) x) (hb.differentiable (by simp) x) 1
        simp only [greenIntegrand, hadd, inner_add_right, add_mul]
        ring
      dsimp only [P] at hPa hPb ⊢
      rw [hlin, integral_add (integrable_greenIntegrand hM hf hL ha)
        (integrable_greenIntegrand hM hf hL hb), hPa, hPb, add_zero]
    · intro x hx
      obtain ⟨V, Y, hY, hxy⟩ := hM.2.2.2.1 x hx
      obtain ⟨O, ho, him⟩ := hY.2.2.2.2
      rw [him] at hxy
      refine ⟨O, ho, hxy.2, fun b hb hs => green_single_chart hM hY hf hL hΔ hb ?_⟩
      rw [him]
      exact Set.inter_subset_inter_right M hs
  unfold P greenIntegrand at hP
  have hgl : Integrable (fun x => g x * L x) (surfaceMeasure M) :=
    surface_integrable_of_continuousOn hM (hg.continuous.continuousOn.mul hL)
  rw [integral_add hgl
    (integrable_surfaceGradient_inner hM (hf.of_le (by simp)) (hg.of_le (by simp)))] at hP
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hP)

end YauGap.Green
