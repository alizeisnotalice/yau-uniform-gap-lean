module

public import YauGap.Limit.SupportedSublevelSolution
public import YauGap.Limit.SupportedThreshold
public import YauGap.Sampling.LocalSphereAnnulusScale
public import YauGap.Normalization.MaskEnergy

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Regularity Extension Resolvent Normalization Sampling

variable {n:ℕ}{M:Set (E (n+2))}

/-- Smooth transition's derivative is uniformly bounded on the real
line, using its actual compact transition interval and constant tails. -/
theorem smoothTransition_global_derivative:
    ∃D:ℝ,0<D∧∀x,|deriv Real.smoothTransition x|≤D:=by
  obtain ⟨D,hD,hBound⟩:=local_smoothTransition_deriv_uniform
  refine ⟨D,hD,?_⟩
  intro x
  rw[abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
  by_cases h:x∈Icc (0:ℝ) 1
  · exact hBound x h
  · have he:deriv Real.smoothTransition x=0:=by
      rcases lt_or_ge x 0 with hx|hx
      · have hh:Real.smoothTransition=ᶠ[𝓝 x] (fun _=>0):=
          (gt_mem_nhds hx).mono fun _ h=>Real.smoothTransition.zero_of_nonpos h.le
        rw[hh.deriv_eq,deriv_const]
      · have hx':1<x:=lt_of_not_ge (fun h'=>h ⟨hx,h'⟩)
        have hh:Real.smoothTransition=ᶠ[𝓝 x] (fun _=>1):=
          (lt_mem_nhds hx').mono fun _ h=>Real.smoothTransition.one_of_one_le h.le
        rw[hh.deriv_eq,deriv_const]
    rw[he]
    exact hD.le

/-- A smooth true Dirichlet competitor, supported strictly inside
the sublevel, with explicit transition and gradient estimates. -/
theorem exists_supported_cutoff {ε:ℝ}(hε:0<ε):
    ∃D:ℝ,0≤D∧∀{n:ℕ}{M:Set (E (n+2))}(hM:Hypersurface M)
      {f:E (n+2)→ℝ}(hf:ContDiff ℝ ∞ f)(t:ℝ),
    ∃(g:E (n+2)→ℝ)(hg:ContDiff ℝ ∞ g),
      tsupport g⊆{x|f x<t} ∧
      (∀x,g x∈Icc (0:ℝ) 1) ∧ (∀x,f x≤t-ε→g x=1) ∧
      (∀x,t-ε/2≤f x→g x=0) ∧
      (∀x,‖surfaceGradient M g x‖^2≤D*‖surfaceGradient M f x‖^2) ∧
      (∀x, f x<t-ε ∨ t-ε/2<f x → surfaceGradient M g x=0):=by
  obtain ⟨C,hC,hBd⟩:=smoothTransition_global_derivative
  let D:=(2/ε*C)^2
  refine ⟨D,sq_nonneg _,?_⟩
  intro n M hM f hf t
  let φ:ℝ→ℝ:=fun y=>1-Real.smoothTransition ((2/ε)*(y-(t-ε)))
  have hφ:ContDiff ℝ ∞ φ:=contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  let g:=φ∘f
  have hg:ContDiff ℝ ∞ g:=hφ.comp hf
  have hLo (x:ℝ)(hx:x≤t-ε):φ x=1:=by dsimp[φ];rw[Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx)),sub_zero]
  have hHi (x:ℝ)(hx:t-ε/2≤x):φ x=0:=by
    dsimp[φ]
    have h:1≤2/ε*(x-(t-ε)):=by
      rw[div_mul_eq_mul_div,le_div_iff₀ hε,one_mul]
      linarith
    rw[Real.smoothTransition.one_of_one_le h,sub_self]
  have hSup:tsupport g⊆{x|f x<t}:=by
    have h1:tsupport g⊆{x|f x≤t-ε/2}:=closure_minimal
      (fun x hx=>le_of_not_ge (fun h=>hx (hHi _ h)))
      (isClosed_le hf.continuous continuous_const)
    intro x hx
    exact (show f x≤t-ε/2 from h1 hx).trans_lt (by linarith)
  have hDer (y:ℝ):deriv φ y= -(deriv Real.smoothTransition ((2/ε)*(y-(t-ε)))*(2/ε)):=by
    have h1:HasDerivAt (fun z:ℝ=>(2/ε)*(z-(t-ε))) (2/ε) y:=by
      simpa using ((hasDerivAt_id y).sub_const (t-ε)).const_mul (2/ε)
    exact ((hasDerivAt_const y (1:ℝ)).sub
      (( (show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp) _).hasDerivAt.comp y h1)).deriv.trans
      (by rw[zero_sub])
  refine ⟨g,hg,hSup,?_,fun x hx=>hLo _ hx,fun x hx=>hHi _ hx,?_,?_⟩
  · intro x
    dsimp[g,φ]
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),by linarith[Real.smoothTransition.nonneg (2/ε*(f x-(t-ε)))]⟩
  · intro x
    rw[surfaceGradient_scalar_comp (hf.differentiable (by simp) x)
      ((hφ.differentiable (by simp) _).hasDerivAt),norm_smul,Real.norm_eq_abs,mul_pow,hDer,abs_neg,abs_mul,
      abs_of_nonneg (by positivity:0≤2/ε)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right (hBd _) (by positivity)).trans_eq (mul_comm _ _)) _
  · intro x hx
    rw[surfaceGradient_scalar_comp (hf.differentiable (by simp) x)
      ((hφ.differentiable (by simp) _).hasDerivAt)]
    have hD:deriv φ (f x)=0:=by
      rcases hx with h|h
      · have hEq:φ=ᶠ[𝓝 (f x)] fun _=>1:=(gt_mem_nhds h).mono fun y hy=>hLo y hy.le
        rw[hEq.deriv_eq,deriv_const]
      · have hEq:φ=ᶠ[𝓝 (f x)] fun _=>0:=(lt_mem_nhds h).mono fun y hy=>hHi y hy.le
        rw[hEq.deriv_eq,deriv_const]
    rw[hD,zero_smul]

end YauGap.Limit
