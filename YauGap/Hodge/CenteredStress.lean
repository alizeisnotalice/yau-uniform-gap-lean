module

public import YauGap.Hodge.WeakStressLimit
public import YauGap.Spectral.NormalChainContinuousValue
public import YauGap.Hodge.GraphPolarization

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Separation YauGap.Resolvent YauGap.Normal YauGap.Spectral

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n→Bool}

private theorem smooth_shift_fderiv (f : LocalAmbient n→ℝ) (d : ℝ) :
    fderiv ℝ (fun q=>f q-d)=fderiv ℝ f := funext fun _ => fderiv_sub_const d

theorem sphereHessianSquared_sub_const (f : LocalAmbient n→ℝ) (d : ℝ) :
    sphereHessianSquared (fun q=>f q-d)=sphereHessianSquared f := by
  have h := smooth_shift_fderiv f d
  have hd (v : LocalAmbient n) : directionalDerivative (fun q=>f q-d) v=directionalDerivative f v := by
    funext q
    unfold directionalDerivative
    rw [h]
  funext q
  unfold sphereHessianSquared frameHessianSquared
  have hg : gradient (fun q=>f q-d) q=gradient f q := by unfold gradient; rw [h]
  simp only [hd,hg]

private theorem laplacian_sub_const_eq (f : LocalAmbient n→ℝ) (d : ℝ) :
    Laplacian.laplacian (fun q=>f q-d)=Laplacian.laplacian f := by
  have he : iteratedFDeriv ℝ 2 (fun q=>f q-d)=iteratedFDeriv ℝ 2 f := by
    funext q
    rw [iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_succ_eq_comp_right,smooth_shift_fderiv]
  funext q
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,he]

/-- A common additive constant is immaterial to the true gradient charge;
only the centered scalar volume norm enters the negative Sobolev bound. -/
theorem weak_gradientCharge_centered_coexact_bound (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {f : Bool→LocalAmbient n→ℝ}
    (hf : ∀ s q, q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hE : ∀ s q, q∈closure (region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0)
    (hL : ∀ s q,q∈region M c s→Laplacian.laplacian (f s) q=0)
    {a b : LocalAmbient n→ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hTrace : ∀ s, EqOn (f s) a M) (hCharge : EqOn b (sphereTraceCharge M c f) M)
    (d : ℝ) (V : ℕ→LocalAmbient n→LocalAmbient n) (hV : ∀ i, ContDiff ℝ ∞ (V i))
    {z : OneFormJetL2 n} {η : VectorL2 M}
    (hz : Tendsto (fun i=>oneFormJetL2 (V i) (hV i)) atTop (𝓝 z))
    (hη : Tendsto (fun i=>surfaceTangentFieldL2 hM (V i) (hV i)) atTop (𝓝 η)) :
    |⟪surfaceGradientL2 hM b (hb.of_le (by simp : (1:ℕ∞ω)≤∞)),η⟫_ℝ|≤
      (Real.sqrt (∫ q in sphere 0 1 \ M,glueSphereRegions M c (sphereHessianSquared ∘ f) q ∂μHE[n+1])+
        (n:ℝ)*Real.sqrt (n+2)*Real.sqrt (∫ q in sphere 0 1 \ M,
          (glueSphereRegions M c f q-d)^2 ∂μHE[n+1]))*‖z‖ := by
  let F (s : Bool) (q : LocalAmbient n) := f s q-d
  have hF (s q) (hq : q∈closure (region M c s)) : ContDiffAt ℝ ∞ (F s) q := (hf s q hq).sub contDiffAt_const
  have hfd (s : Bool) : fderiv ℝ (F s)=fderiv ℝ (f s) := smooth_shift_fderiv (f s) d
  have hFE (s q) (hq : q∈closure (region M c s)) :
      ∀ᶠ y in 𝓝 q,fderiv ℝ (F s) y y=0 := by rw [hfd]; exact hE s q hq
  have hFL (s q) (hq : q∈region M c s) : Laplacian.laplacian (F s) q=0 := by
    rw [laplacian_sub_const_eq]; exact hL s q hq
  have hTr (s : Bool) : EqOn (F s) (fun q=>a q-d) M := fun q hq => congrArg (fun x:ℝ=>x-d) (hTrace s hq)
  have hC : EqOn b (sphereTraceCharge M c F) M := by
    intro q hq
    rw [sphereTraceCharge,hfd,hfd,← sphereTraceCharge]
    exact hCharge hq
  have h := weak_gradientCharge_coexact_trace_bound hM hc hF hFE hFL (ha.sub contDiff_const)
    hb hTr hC V hV hz hη
  have heH : sphereHessianSquared ∘ F=sphereHessianSquared ∘ f := funext fun s =>
    sphereHessianSquared_sub_const (f s) d
  have heV (q : LocalAmbient n) : glueSphereRegions M c F q=glueSphereRegions M c f q-d := by
    classical
    by_cases hq : q∈region M c false <;> simp [glueSphereRegions,hq,F]
  simpa only [heH,heV] using h

end YauGap.Hodge
