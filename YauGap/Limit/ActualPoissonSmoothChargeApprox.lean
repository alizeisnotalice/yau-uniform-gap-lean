module
public import YauGap.Limit.ActualPoissonSmoothChargeProfile

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation

namespace YauGap.Limit.ActualSmoothPoissonCharge

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n → Bool}

def smul {d:ℝ}(hM:Hypersurface M)(hc:GlobalSides (wall M) c)(t:ℝ)
    (F:ActualSmoothPoissonCharge M c d):ActualSmoothPoissonCharge M c (t*d) where
  f:=fun s=>t • F.f s
  a:=t • F.a
  b:=t • F.b
  ha:=contDiff_const.smul F.ha
  hb:=contDiff_const.smul F.hb
  hf:=fun s q hq=>contDiffAt_const.smul (F.hf s q hq)
  radial:=by
    intro s q hq
    filter_upwards [F.radial s q hq,((F.hf s q hq).of_le (show (1:ℕ∞ω)≤∞ by simp)).eventually (by simp)] with y hy hyD
    rw [fderiv_const_smul (hyD.differentiableAt (by simp)) t]
    change t*((fderiv ℝ (F.f s) y) y)=0
    rw [hy,mul_zero]
  laplace:=fun s q hq=>by
    rw [InnerProductSpace.laplacian_smul t ((F.hf s q (subset_closure hq)).of_le (by simp)),F.laplace s q hq]
    rfl
  trace:=fun s q hq=>by
    change t*F.f s q=t*F.a q
    rw [F.trace s hq]
  charge:=by
    intro q hq
    change t*F.b q=sphereTraceCharge M c (fun s=>t • F.f s) q
    rw [F.charge hq]
    unfold sphereTraceCharge
    have hcl(s:Bool):q∈closure (region M c s):=by rw [hc.region_closure hM s]; exact Or.inr hq
    rw [fderiv_const_smul ((F.hf false q (hcl false)).differentiableAt (by simp)) t,
      fderiv_const_smul ((F.hf true q (hcl true)).differentiableAt (by simp)) t]
    simp only [smul_apply,smul_eq_mul]
    ring

theorem sub_bL2 (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {d e:ℝ}(F:ActualSmoothPoissonCharge M c d)(G:ActualSmoothPoissonCharge M c e):
    (F.sub hM hc G).bL2 hM=F.bL2 hM-G.bL2 hM:=
  surfaceL2_sub hM F.hb.continuous G.hb.continuous

/-- The fixed compensated reference converts the genuine centered normal
graph approximation into a compensated one with exactly the original
constant interior Laplacian. -/
theorem exists_approx_of_reference
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    (R:ActualSmoothPoissonCharge M c 1)
    (hR : ∫q,R.b q∂surfaceMeasure M=(sphereVolume n).real univ)
    {b:LocalAmbient n→ℝ}(hb:ContDiff ℝ ∞ b) :
    let d:=(∫q,b q∂surfaceMeasure M)/(sphereVolume n).real univ
    ∃ F:ℕ→ActualSmoothPoissonCharge M c d,
      Tendsto (fun j=>(F j).bL2 hM) atTop (𝓝 (surfaceL2 hM b hb.continuous)) ∧
      Tendsto (fun j=>(F j).J hM) atTop (𝓝 (surfaceGradientL2 hM b (hb.of_le (by simp)))) ∧
      CauchySeq (fun j=>(F j).p hM hc) ∧ CauchySeq (fun j=>(F j).T hM hc):=by
  let d:=(∫q,b q∂surfaceMeasure M)/(sphereVolume n).real univ
  let A:=R.smul hM hc (-d)
  let b0:=fun q=>b q+A.b q
  have hb0:ContDiff ℝ ∞ b0:=hb.add A.hb
  have hW:=sphereVolume_mass_pos n
  have hAmean : ∫q,A.b q∂surfaceMeasure M=-(∫q,b q∂surfaceMeasure M):=by
    change ∫q,(-d)*R.b q∂surfaceMeasure M=_
    rw [integral_const_mul,hR]
    dsimp [d]
    field_simp [hW.ne']
  have hZero : ∫q,b0 q∂surfaceMeasure M=0:=by
    unfold b0
    rw [integral_add (integrable_surface_of_continuous hM hb.continuous)
      (integrable_surface_of_continuous hM A.hb.continuous),hAmean,add_neg_cancel]
  obtain ⟨G,hVal,hGrad⟩:=exists_centered hM hc hn hb0 hZero
  let G'(j:ℕ):ActualSmoothPoissonCharge M c (0-(-d)*1):=(G j).sub hM hc A
  let F(j:ℕ):ActualSmoothPoissonCharge M c d:=(by rw [mul_one,zero_sub,neg_neg] :
      0-(-d)*1=d) ▸ G' j
  have hF_val(j:ℕ):(F j).bL2 hM=(G j).bL2 hM-A.bL2 hM:=by
    have he:0-(-d)*1=d:=by ring
    have h : ∀ (e:ℝ)(h:(0-(-d)*1)=e), (h ▸ G' j : ActualSmoothPoissonCharge M c e).bL2 hM = (G' j).bL2 hM:=by
      intro e h
      subst e
      rfl
    exact (h d he).trans (sub_bL2 hM hc (G j) A)
  have hF_J(j:ℕ):(F j).J hM=(G j).J hM-A.J hM:=by
    have he:0-(-d)*1=d:=by ring
    have h : ∀ (e:ℝ)(h:(0-(-d)*1)=e), (h ▸ G' j : ActualSmoothPoissonCharge M c e).J hM = (G' j).J hM:=by
      intro e h
      subst e
      rfl
    exact (h d he).trans (sub_J hM hc (G j) A)
  have hv : Tendsto (fun j=>(F j).bL2 hM) atTop (𝓝 (surfaceL2 hM b hb.continuous)):=by
    have h:=hVal.sub (tendsto_const_nhds (x:=A.bL2 hM))
    have he : surfaceL2 hM b0 hb0.continuous-A.bL2 hM=surfaceL2 hM b hb.continuous:=by
      change surfaceL2 hM (fun x=>b x+A.b x) _-surfaceL2 hM A.b A.hb.continuous=_
      rw [surfaceL2_add hM hb.continuous A.hb.continuous,add_sub_cancel_right]
    rw [he] at h
    exact h.congr' (Eventually.of_forall fun j=>(hF_val j).symm)
  have hg : Tendsto (fun j=>(F j).J hM) atTop (𝓝 (surfaceGradientL2 hM b (hb.of_le (by simp)))):=by
    have h:=hGrad.sub (tendsto_const_nhds (x:=A.J hM))
    have he : surfaceGradientL2 hM b0 (hb0.of_le (by simp))-A.J hM =
        surfaceGradientL2 hM b (hb.of_le (by simp)):=by
      change surfaceGradientL2 hM (fun x=>b x+A.b x) _-surfaceGradientL2 hM A.b (A.hb.of_le (by simp))=_
      rw [surfaceGradientL2_add hM (hb.of_le (by simp)) (A.hb.of_le (by simp)),add_sub_cancel_right]
    rw [he] at h
    exact h.congr' (Eventually.of_forall fun j=>(hF_J j).symm)
  exact ⟨F,hv,hg,cauchy_fields_of_charge hM hc hn F hg.cauchySeq⟩

end YauGap.Limit.ActualSmoothPoissonCharge
