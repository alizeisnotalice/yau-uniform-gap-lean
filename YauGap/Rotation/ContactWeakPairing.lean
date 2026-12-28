module

public import YauGap.Rotation.ContactMetricTensor
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! First-order weak integration by parts in the actual chart. This
identifies the positive-direction distributional action with the
gradient formulation, retaining the metric drift exactly. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Function YauGap Geometry
open scoped Topology ContDiff BigOperators InnerProductSpace NNReal
namespace YauGap.Rotation

variable {n:ℕ} {μ:Measure (E n)} [μ.IsAddHaarMeasure]

theorem lipschitz_fderiv_mul_integrable {u g:E n→ℝ} {K:ℝ≥0}
    (hu:LipschitzWith K u) (hg:Integrable g μ) (v:E n) :
    Integrable (fun x=>fderiv ℝ u x v*g x) μ := by
  have hm:Measurable (fun x=>fderiv ℝ u x v):=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_fderiv ℝ u)
  apply hg.bdd_mul hm.aestronglyMeasurable
  filter_upwards with x
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hu) (norm_nonneg _))

theorem lipschitz_hessian_test_pairing {u φ:E n→ℝ} {K:ℝ≥0}
    (hu:LipschitzWith K u) (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) (v:E n) :
    (∫ x,u x*iteratedFDeriv ℝ 2 φ x ![v,v] ∂μ)=
      -(∫ x,fderiv ℝ u x v*fderiv ℝ φ x v ∂μ) := by
  let g (x:E n):ℝ:=fderiv ℝ φ x v
  have hg:ContDiff ℝ ∞ g:=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hφ.fderiv_right (by simp))
  have hgc:HasCompactSupport g:=hc.fderiv_apply ℝ v
  obtain ⟨D,hD⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hgc hg (by simp)
  have H:=hu.integral_lineDeriv_mul_eq (μ:=μ) hD hgc v
  have h1:(∫ x,lineDeriv ℝ u x v*g x ∂μ)=∫ x,fderiv ℝ u x v*g x ∂μ:=by
    apply integral_congr_ae
    filter_upwards [hu.ae_differentiableAt (μ:=μ)] with x hx
    rw [hx.lineDeriv_eq_fderiv]
  have h2 (x:E n):lineDeriv ℝ g x (-v)= -iteratedFDeriv ℝ 2 φ x ![v,v]:=by
    rw [((hg.differentiable (by simp)) x).lineDeriv_eq_fderiv,map_neg,iteratedFDeriv_two_apply]
    congr 1
    change fderiv ℝ (fun y=>fderiv ℝ φ y v) x v=_
    rw [fderiv_clm_apply ((hφ.fderiv_right (m:=1) (by simp)).differentiable (by simp) x)
      (differentiableAt_const v)]
    simp
  rw [h1] at H
  simp_rw [h2,neg_mul] at H
  rw [integral_neg] at H
  calc
    _=∫ x,iteratedFDeriv ℝ 2 φ x ![v,v]*u x ∂μ:=by congr 1;funext x;ring
    _=-(∫ x,fderiv ℝ u x v*g x ∂μ):=by rw [H,neg_neg]

theorem weightedHessian_weak_pairing {ι:Type*} [Fintype ι]
    {u:E n→ℝ} {K:ℝ≥0} (hu:LipschitzWith K u)
    (v:ι→E n) (φ:ι→E n→ℝ)
    (hφ:∀ k,ContDiff ℝ ∞ (φ k)) (hc:∀ k,HasCompactSupport (φ k)) :
    (∑ k,∫ x,u x*iteratedFDeriv ℝ 2 (φ k) x ![v k,v k] ∂μ)=
      -(∫ x,∑ k,fderiv ℝ (φ k) x (v k)*fderiv ℝ u x (v k) ∂μ) := by
  simp_rw [lipschitz_hessian_test_pairing (μ:=μ) hu (hφ _) (hc _)]
  rw [Finset.sum_neg_distrib,integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    funext x
    ring
  · intro k _
    have H:Integrable (fun x=>fderiv ℝ (φ k) x (v k)) μ:=
      (((hφ k).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
       ((hc k).fderiv_apply ℝ (v k))
    simpa only [mul_comm] using lipschitz_fderiv_mul_integrable hu H (v k)

end YauGap.Rotation
