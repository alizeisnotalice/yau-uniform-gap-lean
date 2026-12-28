module

public import YauGap.Limit.SupportedHelmholtzClassical
public import YauGap.Contacts.Support
public import Mathlib.Analysis.Convex.Deriv

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology BigOperators InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Regularity Extension Contacts

/-- A twice continuously differentiable function has nonpositive second
directional derivative at an actual local maximum. Proof uses strict
convexity on a real line segment if the second derivative were positive. -/
theorem localSecond_nonpos_of_localMax {n:ℕ}{f:E n→ℝ}{x:E n}
    (hf:ContDiffAt ℝ 2 f x)(hmax:IsLocalMax f x)(v:E n):
    localSecond f x v v≤0:=by
  let A:ℝ→L[ℝ] E n:=(ContinuousLinearMap.id ℝ ℝ).smulRight v
  let J:ℝ→E n:=fun t=>x+A t
  let g:=f∘J
  have hJ (t:ℝ):HasFDerivAt J A t:=A.hasFDerivAt.const_add x
  have hJ0:J 0=x:=by simp[J]
  have hg:ContDiffAt ℝ 2 g 0:=by
    have hc:ContDiffAt ℝ 2 J 0:=contDiffAt_const.add A.contDiff.contDiffAt
    exact (hJ0.symm ▸ hf).comp 0 hc
  have hgmax:IsLocalMax g 0:=by
    change ∀ᶠ t in 𝓝 (0:ℝ),g t≤g 0
    have h:=((hJ 0).continuousAt.tendsto.eventually (show ∀ᶠ y in 𝓝 (J 0),f y≤f x from hJ0.symm ▸ hmax))
    exact h.mono (fun t ht=>by simpa[g,hJ0] using ht)
  have he:deriv g=ᶠ[𝓝 (0:ℝ)] fun t=>fderiv ℝ f (J t) v:=by
    have hn:∀ᶠ t in 𝓝 (0:ℝ),ContDiffAt ℝ 1 f (J t):=
      (hJ 0).continuousAt.tendsto.eventually (hJ0.symm ▸ ((hf.eventually (by decide)).mono (fun _ h=>h.of_le (by decide))))
    filter_upwards[hn] with t ht
    rw[←fderiv_apply_one_eq_deriv,show g=f∘J by rfl,
      fderiv_comp t (ht.differentiableAt (by decide)) (hJ t).differentiableAt,(hJ t).fderiv]
    simp[A]
  have hDer:deriv (deriv g) 0=localSecond f x v v:=by
    rw[he.deriv_eq]
    have hF:HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (J 0):=by
      rw[hJ0]
      exact ((hf.fderiv_right (m:=1) (by decide)).differentiableAt_one).hasFDerivAt
    have h:=((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp 0 (hF.comp 0 (hJ 0))).fderiv
    rw[←fderiv_apply_one_eq_deriv]
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v)∘fderiv ℝ f∘J) 0 1=_
    rw[h]
    simp[A,localSecond]
  by_contra h
  have h2:0<deriv (deriv g) 0:=by rw[hDer];exact lt_of_not_ge h
  have hCont:ContinuousAt (deriv (deriv g)) 0:=
    (show ContDiffAt ℝ 0 (deriv (deriv g)) 0 from
      (show ContDiffAt ℝ 1 (deriv g) 0 from hg.derivWithin (by decide)).derivWithin (by decide)).continuousAt
  have hNear:∀ᶠ t in 𝓝 (0:ℝ),0<deriv (deriv g) t:=
    hCont (lt_mem_nhds h2)
  have hgc:∀ᶠ t in 𝓝 (0:ℝ),ContinuousAt g t:=
    (hg.eventually (by decide: (2:ℕ∞ω)≠(∞:ℕ∞ω))).mono fun _ h=>h.continuousAt
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (hNear.and (hgc.and hgmax))
  let I:=Icc (-r/2) (r/2)
  have hI:I⊆ball (0:ℝ) r:=by
    intro t ht
    rw[mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith[ht.1,ht.2]
  have hStrict:StrictConvexOn ℝ I g:=strictConvexOn_of_deriv2_pos' (convex_Icc _ _)
    (fun t ht=>(hball (hI ht)).2.1.continuousWithinAt)
    (fun t ht=>(hball (hI ht)).1)
  have ha:(-r/2)∈I:=⟨le_rfl,by linarith⟩
  have hb:(r/2)∈I:=⟨by linarith,le_rfl⟩
  have hh:=hStrict.2 ha hb (by linarith) (by norm_num:0<(1/2:ℝ)) (by norm_num:0<(1/2:ℝ)) (by norm_num:(1/2:ℝ)+1/2=1)
  have hmid:(1/2:ℝ) • (-r/2)+(1/2:ℝ) • (r/2)=0:=by simp[smul_eq_mul];ring
  rw[hmid,smul_eq_mul,smul_eq_mul] at hh
  linarith[(hball (hI ha)).2.2,(hball (hI hb)).2.2]

/-- The actual intrinsic Laplace operator at a local maximum is
nonpositive, using the actual induced metric's orthonormal frame. -/
theorem localLaplacian_nonpos_of_localMax {n:ℕ}{X:E n→E (n+2)}{x:E n}
    (hI:Injective (fderiv ℝ X x)){f:E n→ℝ}(hf:ContDiffAt ℝ 2 f x)
    (hm:IsLocalMax f x):localLaplacian X f x≤0:=by
  obtain ⟨B⟩:=tangent_frame_exists hI
  rw[localLaplacian_frame hI B,hm.fderiv_eq_zero,zero_apply,sub_zero]
  exact Finset.sum_nonpos fun j _=>localSecond_nonpos_of_localMax hf hm _

theorem localLaplacian_nonneg_of_localMin {n:ℕ}{X:E n→E (n+2)}{x:E n}
    (hI:Injective (fderiv ℝ X x)){f:E n→ℝ}(hf:ContDiffAt ℝ 2 f x)
    (hm:IsLocalMin f x):0≤localLaplacian X f x:=by
  obtain ⟨B⟩:=tangent_frame_exists hI
  rw[localLaplacian_frame hI B,hm.fderiv_eq_zero,zero_apply,sub_zero]
  apply Finset.sum_nonneg
  intro j _
  let v:=frameInverse hI (B j)
  have h:=localSecond_nonpos_of_localMax hf.neg hm.neg v
  have he:fderiv ℝ (fun t=>-f t)=fun t=>-fderiv ℝ f t:=by
    funext t
    exact fderiv_neg
  change fderiv ℝ (fderiv ℝ (fun t=>-f t)) x v v≤0 at h
  rw[he] at h
  have he':fderiv ℝ (fun t=> -fderiv ℝ f t) x = - fderiv ℝ (fderiv ℝ f) x:=by
    change fderiv ℝ (- (fderiv ℝ f)) x = _
    exact fderiv_neg
  rw[he'] at h
  change -(localSecond f x v v)≤0 at h
  exact neg_nonpos.mp h

end YauGap.Limit
