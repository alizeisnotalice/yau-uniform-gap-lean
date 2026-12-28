module

public import YauGap.Limit.SupportedSublevelTrace
public import YauGap.Green.Strong

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Regularity Extension Resolvent Green

variable {n:ℕ}{M O:Set (E (n+2))}{hM:Hypersurface M}

/-- Smooth Laplacian of a smooth supported test vanishes at every point
of the hypersurface outside the support. -/
theorem laplacian_eq_zero_off_tsupport (hM:Hypersurface M) {g L:E (n+2)→ℝ}
    (hΔ:IsLaplacian M g L) {x:E (n+2)}(hx:x∈M)(hn:x∉tsupport g):
    L x=0:=by
  obtain ⟨U,X,hX,z,hz,rfl⟩:=hM.2.2.2.1 x hx
  have hE:(g∘X)=ᶠ[𝓝 z] (fun _=>0):=
    (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
      (hX.2.1.continuousOn.continuousAt (hX.1.mem_nhds hz))
  rw[←hΔ U X hX z hz,localLaplacian_congr hE]
  simp [localLaplacian,contract,localSecond,metricTrace]

/-- Testing on compactly supported smooth functions identifies the
classical Helmholtz equation on the actual open part, using true global
Green identity and the actual strong scalar/gradient approximants. -/
theorem WeakHelmholtzDirichlet.classical_inside
    {lam:ℝ}{u₀:E (n+2)→ℝ}(w:WeakHelmholtzDirichlet lam hM O u₀)
    {F:E (n+2)→ℝ}(hF:ContDiff ℝ ∞ F)
    (hRep:(w.u:E (n+2)→ℝ)=ᵐ[(surfaceMeasure M).restrict O] F):
    ∀U X,Patch M U X→∀z∈U,X z∈O→localLaplacian X (F∘X) z=-(lam*F (X z)):=by
  obtain ⟨L,hL,hΔ⟩:=exists_smooth_laplacian hM hF
  let R:=fun x=>L x+lam*F x
  have hR:ContDiff ℝ ∞ R:=hL.add (contDiff_const.mul hF)
  have hTest (g:E (n+2)→ℝ)(hg:ContDiff ℝ ∞ g)(hSup:tsupport g⊆O):
      ∫ x,R x*g x∂surfaceMeasure M=0:=by
    obtain ⟨B,hB,hBΔ⟩:=exists_smooth_laplacian hM hg
    have hA:=w.grads.inner (𝕜:=ℝ)
      (tendsto_const_nhds (x:=surfaceGradientL2 hM g (hg.of_le (by simp))))
    have hV: Tendsto (fun j=>-⟪surfaceL2 hM (w.seq j) (w.smooth j).continuous,
        surfaceL2 hM B hB.continuous⟫_ℝ) atTop
      (𝓝 (-⟪w.u,surfaceL2 hM B hB.continuous⟫_ℝ)):=
        (w.values.inner (𝕜:=ℝ) tendsto_const_nhds).neg
    have hEq:⟪w.v,surfaceGradientL2 hM g (hg.of_le (by simp))⟫_ℝ=
        -⟪w.u,surfaceL2 hM B hB.continuous⟫_ℝ:=
      tendsto_nhds_unique hA (hV.congr fun j=>
        (inner_gradient_eq_laplacian hM (w.smooth j) hg hB hBΔ).symm)
    have hU (h:E (n+2)→ℝ)(hh:Continuous h)(hOutside:∀x∈M,x∉O→h x=0):
        ⟪w.u,surfaceL2 hM h hh⟫_ℝ=⟪surfaceL2 hM F hF.continuous,surfaceL2 hM h hh⟫_ℝ:=by
      rw[L2.inner_def,L2.inner_def]
      apply integral_congr_ae
      filter_upwards[(ae_restrict_iff' w.isOpen.measurableSet).mp hRep,
        surfaceL2_ae hM F hF.continuous,surfaceL2_ae hM h hh,
        ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet] with x hx hFx hHx hm
      by_cases ho:x∈O
      · rw[hx ho,hFx]
      · rw[hHx,hOutside x hm ho,inner_zero_right,inner_zero_right]
    have hgEq:=hU g hg.continuous (fun x _ hx=>image_eq_zero_of_notMem_tsupport
      (fun h=>hx (hSup h)))
    have hBEq:=hU B hB.continuous (fun x hx ho=>laplacian_eq_zero_off_tsupport hM
      hBΔ hx (fun h=>ho (hSup h)))
    rw[w.weak g hg hSup,hgEq,hBEq,←inner_gradient_eq_laplacian hM hF hg hB hBΔ] at hEq
    rw[inner_surfaceGradientL2 hM (hF.of_le (by simp)) (hg.of_le (by simp)),
      green_first hM hF hL.continuous.continuousOn hΔ hg,
      inner_surfaceL2 hM hF.continuous hg.continuous,surfaceInner] at hEq
    have hLin:(∫ x,R x*g x∂surfaceMeasure M)=
        (∫ x,g x*L x∂surfaceMeasure M)+lam*(∫ x,F x*g x∂surfaceMeasure M):=by
      have he:R*g=(fun x=>g x*L x)+(fun x=>lam*(F x*g x)):=by
        funext x;dsimp[R];ring
      change (∫ x,(R*g) x∂surfaceMeasure M)=_
      have hI:Integrable (fun x=>g x*L x) (surfaceMeasure M):=surface_integrable_of_continuousOn hM (hg.continuous.mul hL.continuous).continuousOn
      have hJ:Integrable (fun x=>lam*(F x*g x)) (surfaceMeasure M):=surface_integrable_of_continuousOn hM (continuous_const.mul (hF.continuous.mul hg.continuous)).continuousOn
      rw[he]
      change (∫x,g x*L x+lam*(F x*g x)∂surfaceMeasure M)=_
      rw[integral_add hI hJ,integral_const_mul]
    rw[hLin]
    linarith
  intro U X hX z hz ho
  have hx:X z∈M:=Area.patch_image_subset hX Subset.rfl ⟨z,hz,rfl⟩
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (w.isOpen.mem_nhds ho)
  let χ:ContDiffBump (X z):=
    {rIn:=r/4,rOut:=r/2,rIn_pos:=by positivity,rIn_lt_rOut:=by linarith}
  have hχ:tsupport (χ:E (n+2)→ℝ)⊆O:=by
    rw[χ.tsupport_eq]
    exact (closedBall_subset_ball (by change r/2<r;linarith)).trans hball
  let g:=fun x=>χ x^2*R x
  have hg:ContDiff ℝ ∞ g:=(χ.contDiff.pow 2).mul hR
  have hs:tsupport g⊆O:=by
    apply (tsupport_mul_subset_left (f:=fun x=>χ x^2) (g:=R)).trans
    apply (closure_mono ?_).trans hχ
    intro x hx
    exact fun h=>hx (by simp[h])
  have hInt:=hTest g hg hs
  have hMass:surfaceMass M (fun x=>χ x*R x)=0:=by
    rw[←hInt]
    apply integral_congr_ae
    filter_upwards [] with x
    change (χ x*R x)^2=R x*(χ x^2*R x)
    ring
  have hZero:χ (X z)*R (X z)=0:=by
    by_contra hn
    exact (surfaceMass_pos hM ((show ContDiff ℝ ∞ (χ:E (n+2)→ℝ) from χ.contDiff).continuous.mul hR.continuous) hx hn).ne hMass.symm
  rw[χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le),one_mul] at hZero
  rw[hΔ U X hX z hz]
  exact eq_neg_of_add_eq_zero_left hZero

end YauGap.Limit
