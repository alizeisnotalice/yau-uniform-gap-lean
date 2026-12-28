module

public import YauGap.Normal.Full
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Monotone nonlinear tests for the normal graph

The approximation uses the ambient energy only. A square error measured
in the gradient variable absorbs the discrepancy in the nonlinear test. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ContDiff Topology InnerProductSpace

namespace YauGap.Normal

open Geometry Resolvent Harmonic Limit

variable {n : ℕ} {M : Set (E (n+2))}

theorem roundGradient_comp {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    {f : E (n+2) → ℝ} (hf : Differentiable ℝ f) (x : E (n+2)) :
    roundGradient (φ ∘ f) x = deriv φ (f x) • roundGradient f x := by
  have hd := (hφ (f x)).hasDerivAt.comp_hasFDerivAt x (hf x).hasFDerivAt
  simp only [roundGradient, roundProjection, gradient, hd.fderiv,
    map_smulₛₗ, starRingEnd_apply, star_trivial, real_inner_smul_left, smul_sub, smul_smul]

private theorem point_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) {a C : ℝ} (ha : 0 ≤ a) (haC : a ≤ C) :
    -(C * ⟪u-v,u-v⟫_ℝ) ≤ ⟪u, a • v⟫_ℝ := by
  rw [real_inner_self_eq_norm_sq,real_inner_smul_right]
  have h : 0 ≤ ‖u-v‖^2 + ⟪u,v⟫_ℝ := by
    rw [norm_sub_sq_real]
    have h' := sq_nonneg ‖u-v‖
    rw [norm_sub_sq_real] at h'
    linarith only [h',sq_nonneg ‖u‖,sq_nonneg ‖v‖]
  linarith only [mul_nonneg ha h, mul_le_mul_of_nonneg_right haC (sq_nonneg ‖u-v‖)]

abbrev bulkGradL2 (n : ℕ) := Lp (E (n+2)) 2 (sideMeasure (unitSphere n))

def sphereGrad (n : ℕ) : sphereMeanZeroSpace n →L[ℝ] bulkGradL2 n :=
  (sideGradientL2 (unitSphere n)).comp (sphereMeanZeroSpace n).subtypeL

theorem sphereGrad_test (f : E (n+2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    (sphereGrad n (centeredSphereJetIn n (centerSphereTest f hf)) : E (n+2) → E (n+2))
      =ᵐ[sideMeasure (unitSphere n)] roundGradient f := by
  let c := (∫ x, f x ∂sphereVolume n) / (sphereVolume n).real univ
  filter_upwards [sideGradientL2_sideJetL2_ae (D := unitSphere n)
    (fun x => f x - c) (hf.sub contDiff_const)] with x hx
  exact hx.trans (roundGradient_sub_const (hf.differentiable (by simp)) c x)

theorem monotone_test_error (hM : Hypersurface M) (q : centered hM)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hm : Monotone φ) {C : ℝ}
    (hC : ∀ z, deriv φ z ≤ C) (f : CenteredSphereTests n) (c : ℝ) :
    -(C * ‖bulkGradient hM q - sphereGrad n (centeredSphereJetIn n f)‖^2) ≤
      ⟪q.val,surfaceL2 hM (φ ∘ (fun x => f.val.val x - c))
        (hφ.continuous.comp ((SmoothSphereTests.smooth f.val).continuous.sub continuous_const))⟫_ℝ := by
  have hf := SmoothSphereTests.smooth f.val
  let g := fun x => f.val.val x - c
  have hg : ContDiff ℝ ∞ g := hf.sub contDiff_const
  let U := bulkGradient hM q
  let V := sphereGrad n (centeredSphereJetIn n f)
  let W := sphereGrad n (centeredSphereJetIn n (centerSphereTest (φ ∘ g) (hφ.comp hg)))
  rw [← pairing_on_test hM q (φ ∘ g) (hφ.comp hg)]
  change -(C * ‖U - V‖^2) ≤ ⟪U,W⟫_ℝ
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,← integral_const_mul,← integral_neg]
  refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) (U - V) (U - V)).const_mul C).neg
    (L2.integrable_inner U W) ?_
  filter_upwards [Lp.coeFn_sub U V,sideGradientL2_sideJetL2_ae (D := unitSphere n) f.val.val hf,
    sphereGrad_test (φ ∘ g) (hφ.comp hg)] with x huv hv hw
  change V x = roundGradient f.val.val x at hv
  change W x = _ at hw
  rw [huv,Pi.sub_apply,hv,hw,roundGradient_comp (hφ.differentiable (by simp))
    (hg.differentiable (by simp)),roundGradient_sub_const (hf.differentiable (by simp))]
  exact point_bound _ _ hm.deriv_nonneg (hC _)

theorem compose_surfaceL2 (hM : Hypersurface M) {φ : ℝ → ℝ} {C : ℝ≥0}
    (hL : LipschitzWith C φ) (hz : φ 0 = 0) {a : E (n+2) → ℝ} (ha : Continuous a) :
    hL.compLp hz (surfaceL2 hM a ha) = surfaceL2 hM (φ ∘ a) (hL.continuous.comp ha) := by
  apply Lp.ext
  refine (hL.coeFn_compLp hz _).trans (EventuallyEq.trans ?_ (surfaceL2_ae hM _ _).symm)
  filter_upwards [surfaceL2_ae hM a ha] with x hx
  exact congrArg φ hx

theorem monotone_test (hM : Hypersurface M) {x y : ScalarL2 M} (hxy : IsNormalPair hM x y)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hm : Monotone φ) {C : ℝ≥0}
    (hL : LipschitzWith C φ) (hz : φ 0 = 0) : 0 ≤ ⟪y,hL.compLp hz x⟫_ℝ := by
  obtain ⟨hy,c,hc⟩ := (pair_iff_potential hM x y).mp hxy
  let q : centered hM := ⟨y,hy⟩
  have hC (z : ℝ) : deriv φ z ≤ C :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
      norm_deriv_le_of_lipschitz (x₀ := z) hL)
  have h (p : sphereMeanZeroSpace n) :
      -((C : ℝ) * ‖bulkGradient hM q - sphereGrad n p‖^2) ≤
        ⟪y,hL.compLp hz (sphereJetTrace hM p - c • surfaceOneL2 hM)⟫_ℝ := by
    refine (denseRange_centeredSphereJetIn n).induction_on p
      (isClosed_le (by fun_prop)
        (continuous_const.inner ((hL.continuous_compLp hz).comp
          ((sphereJetTrace hM).continuous.sub continuous_const)))) ?_
    intro f
    have hf := (SmoothSphereTests.smooth f.val).continuous
    rw [sphereJetTrace_centered hM (trace_bound hM)]
    change _ ≤ ⟪y,hL.compLp hz (surfaceL2 hM f.val.val hf - c • surfaceOneL2 hM)⟫_ℝ
    rw [← const_surfaceL2 hM c, ← surfaceL2_sub, compose_surfaceL2]
    exact monotone_test_error hM q hφ hm hC f c
  have ht := h (spherePoissonJet hM y)
  rw [hc, add_sub_cancel_right, show sphereGrad n (spherePoissonJet hM y) =
      bulkGradient hM q from rfl, sub_self, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero, neg_zero] at ht
  exact ht

end YauGap.Normal
