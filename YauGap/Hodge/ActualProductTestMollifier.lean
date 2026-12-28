module

public import YauGap.Rotation.ContactCutoffMollify
public import YauGap.Hodge.GlobalTangentialApproxCollar
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal Convolution
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation
variable {d:ℕ}

/-- Uniform value error for the actual normalized mollifier, including
on the lower-dimensional trace. No ambient almost-everywhere event is
used in this uniform estimate. -/
theorem actualProduct_mollify_uniform {q:ℝ} (hq:0<q) (k:ℕ)
    {f:E d→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f) (x:E d) :
    |contactCutoffMollify volume q hq k f x-f x|≤(K:ℝ)*(q/(k+1)) := by
  let φ:ContDiffBump (0:E d):=contactCutoffBump q hq k
  have H:=φ.dist_normed_convolution_le (μ:=volume) (g:=f)
    (x₀:=x) hf.continuous.aestronglyMeasurable
    (fun y hy=>(hf.dist_le_mul y x).trans
      (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le (by positivity)))
  exact H

theorem actualProduct_mollify_gradient_bound {q:ℝ} (hq:0<q) (k:ℕ)
    {f:E d→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f) (x:E d) :
    ‖gradient (contactCutoffMollify volume q hq k f) x‖≤(K:ℝ) := by
  rw[gradient,LinearIsometryEquiv.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
  intro w
  rw[contactCutoffMollify_derivative hq k hf]
  exact contactCutoffMollify_abs_le (μ:=volume) hq k
    (fun y=>(ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))) x

theorem actualProduct_gradient_coordinate (f:E d→ℝ) (x:E d) (i:Fin d):
    gradient f x i=fderiv ℝ f x (coordinateVector i):=by
  rw[←inner_gradient_left]
  exact (EuclideanSpace.inner_basisFun_real (ι:=Fin d) (gradient f x) i).symm

/-- Actual gradient convergence, measured in the chart's own Euclidean
dimension. The surface chart approximation uses this result in dimension
n, the volume chart approximation in dimension n+1. -/
theorem actualProduct_mollify_gradient_ae {q:ℝ} (hq:0<q)
    {f:E d→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f):
    ∀ᵐ x∂(volume:Measure (E d)),Tendsto
      (fun k=>gradient (contactCutoffMollify volume q hq k f) x) atTop (𝓝 (gradient f x)) := by
  have H:∀ᵐ x∂(volume:Measure (E d)),∀i:Fin d,Tendsto
      (fun k=>fderiv ℝ (contactCutoffMollify volume q hq k f) x (coordinateVector i)) atTop
      (𝓝 (fderiv ℝ f x (coordinateVector i))):=
    (ae_all_iff).mpr fun i=>contactCutoffMollify_derivative_ae_limit (μ:=volume) hq hf _
  filter_upwards[H] with x hx
  have hT:Tendsto (fun k i=>gradient (contactCutoffMollify volume q hq k f) x i) atTop
      (𝓝 (fun i=>gradient f x i)):=tendsto_pi_nhds.mpr (fun i=>by simpa only [actualProduct_gradient_coordinate] using hx i)
  exact ((PiLp.continuous_toLp 2 (fun _:Fin d=>ℝ)).tendsto _).comp hT

end YauGap.Hodge
