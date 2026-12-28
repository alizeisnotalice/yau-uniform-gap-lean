module

public import YauGap.Hodge.ActualProductTestMollifier

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal Convolution
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ:Measure V} [μ.IsAddHaarMeasure]

theorem actualProduct_mollify_uniform_general {q:ℝ} (hq:0<q) (k:ℕ)
    {f:V→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f) (x:V) :
    |contactCutoffMollify μ q hq k f x-f x|≤(K:ℝ)*(q/(k+1)) := by
  let φ:ContDiffBump (0:V):=contactCutoffBump q hq k
  have H:=φ.dist_normed_convolution_le (μ:=μ) (g:=f)
    (x₀:=x) hf.continuous.aestronglyMeasurable
    (fun y hy=>(hf.dist_le_mul y x).trans
      (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le (by positivity)))
  exact H

theorem actualProduct_mollify_derivative_bound {q:ℝ} (hq:0<q) (k:ℕ)
    {f:V→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f) (x:V) :
    ‖fderiv ℝ (contactCutoffMollify μ q hq k f) x‖≤(K:ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
  intro w
  rw[contactCutoffMollify_derivative hq k hf]
  exact contactCutoffMollify_abs_le (μ:=μ) hq k
    (fun y=>(ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))) x

theorem actualProduct_mollify_Lip {q:ℝ} (hq:0<q) (k:ℕ)
    {f:V→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f) :
    LipschitzWith K (contactCutoffMollify μ q hq k f):=
  lipschitzWith_of_nnNorm_fderiv_le
    ((contactCutoffMollify_smooth (μ:=μ) hq k hf.continuous).differentiable (by simp))
    (fun x=>NNReal.coe_le_coe.mp (actualProduct_mollify_derivative_bound (μ:=μ) hq k hf x))

/-- A genuine full Fréchet derivative limit, obtained from the finitely
many directional limits via a continuous reconstruction in a basis.
Applicable to the product collar with its actual product norm. -/
theorem actualProduct_mollify_derivative_ae {q:ℝ} (hq:0<q)
    {f:V→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f):
    ∀ᵐ x∂μ,Tendsto (fun k=>fderiv ℝ (contactCutoffMollify μ q hq k f) x)
      atTop (𝓝 (fderiv ℝ f x)) := by
  let b:=Module.finBasis ℝ V
  let c (i:Fin (Module.finrank ℝ V)):V→L[ℝ]ℝ:=(b.coord i).toContinuousLinearMap
  have hrepr (A:V→L[ℝ]ℝ):A=∑i,(A (b i))•c i:=by
    ext w
    have h:=congrArg A (b.sum_repr w)
    simp only[map_sum,map_smul,smul_eq_mul] at h
    rw[←h]
    simp only[sum_apply,smul_apply,smul_eq_mul,mul_comm]
    rfl
  have h:∀ᵐ x∂μ,∀i:Fin (Module.finrank ℝ V),
      Tendsto (fun k=>fderiv ℝ (contactCutoffMollify μ q hq k f) x (b i)) atTop
      (𝓝 (fderiv ℝ f x (b i))) :=
    ae_all_iff.mpr (fun i=>contactCutoffMollify_derivative_ae_limit (μ:=μ) hq hf _)
  filter_upwards[h] with x hx
  have hh:=tendsto_finsetSum (Finset.univ:Finset (Fin (Module.finrank ℝ V)))
    (fun i _=>(hx i).smul_const (c i))
  rw[←hrepr (fderiv ℝ f x)] at hh
  exact hh.congr' (Eventually.of_forall (fun k=>(hrepr _).symm))

end YauGap.Hodge
