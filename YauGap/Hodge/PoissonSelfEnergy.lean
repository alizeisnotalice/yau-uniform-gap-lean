module

public import YauGap.Hodge.PoissonLoadTrace
public import YauGap.Hodge.HessianNorm
public import YauGap.Geometry.ReillyClassical
public import YauGap.Harmonic.SpherePoincare

/-! # Compensated Poisson self-energy on the actual two chambers -/

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Separation YauGap.Harmonic

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n→Bool}

/-- Apply the full Reilly divergence (with the square of the interior
Laplacian retained) to both true chambers. Their conormals sum to the
intrinsic boundary flux already evaluated by Green's identity. -/
theorem poisson_self_energy_constant_reilly (hM : Hypersurface M)
    (hc : GlobalSides (wall M) c)
    {f : Bool→LocalAmbient n→ℝ} {a b : LocalAmbient n→ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b)
    (hf : ∀ s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hE : ∀ s q,q∈closure (region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0)
    {d : ℝ} (hL : ∀ s q,q∈region M c s→Laplacian.laplacian (f s) q=d)
    (hTrace : ∀ s,EqOn (f s) a M) (hCharge : EqOn b (sphereTraceCharge M c f) M) :
    (∫ q,glueSphereRegions M c (sphereHessianSquared∘f) q ∂sphereVolume n)+
      (n:ℝ)*(∫ q,glueSphereRegions M c (fun s y=>‖gradient (f s) y‖^2) q ∂sphereVolume n)=
      d^2*(sphereVolume n).real univ+2*dirichletForm M a b := by
  obtain ⟨L,hLsm,hΔ⟩ := Green.exists_smooth_laplacian hM ha
  let BR := canonicalSphereReillyField∘f
  let divFun := glueSphereRegions M c (sphereDivergence∘BR)
  let hessFun := glueSphereRegions M c (sphereHessianSquared∘f)
  let energyFun := glueSphereRegions M c (fun s y=>‖gradient (f s) y‖^2)
  let Ω := sphere (0:LocalAmbient n) 1 \ M
  let ν : Measure (LocalAmbient n) := μHE[n+1]
  have hΩ : MeasurableSet Ω := isClosed_sphere.measurableSet.diff hM.1.measurableSet
  have hμ : ν.restrict Ω=sphereVolume n :=
    (restrict_sphere_sdiff_hypersurface hM).trans (sphereVolume_eq_hausdorff_restrict n).symm
  have hSmooth (s:Bool) (q:LocalAmbient n) (hq:q∈closure (region M c s)) :
      ContDiffAt ℝ ∞ (BR s) q :=
    contDiffAt_canonicalSphereReillyField (hf s q hq)
  have hSide (s:Bool) : EqOn divFun (fun q=>d^2-hessFun q-(n:ℝ)*energyFun q) (region M c s) := by
    intro q hq
    change glueSphereRegions M c (sphereDivergence∘BR) q = d^2-
      glueSphereRegions M c (sphereHessianSquared∘f) q-(n:ℝ)*
        glueSphereRegions M c (fun s y=>‖gradient (f s) y‖^2) q
    rw [eqOn_glueSphereRegions (sphereDivergence∘BR) s hq,
      eqOn_glueSphereRegions (sphereHessianSquared∘f) s hq,
      eqOn_glueSphereRegions (fun s y=>‖gradient (f s) y‖^2) s hq]
    have hqS : ‖q‖=1 := by simpa only [Round,mem_sphere,dist_zero_right] using
      (region_subset M c s hq).1
    change sphereDivergence (canonicalSphereReillyField (f s)) q=_
    rw [sphereDivergence_canonicalSphereReillyField hqS ((hf s q (subset_closure hq)).of_le (by simp))
      (hE s q (subset_closure hq)),hL s q hq]
    rfl
  have hEq : EqOn divFun (fun q=>d^2-hessFun q-(n:ℝ)*energyFun q) Ω := by
    change EqOn divFun _ (Round n \ M)
    rw [←region_union M c]
    exact (hSide false).union (hSide true)
  have hReilly := integral_sphereRegions_stokes hM hc hSmooth
    (fun _ _ hq=>inner_canonicalSphereReillyField_position hq) (g:=fun _=>1) contDiff_const
  have hOne : sphereDivergenceTest (glueSphereRegions M c BR) divFun (fun _=>1)=divFun := by
    funext q
    have hD := (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) q).fderiv
    change fderiv ℝ (fun _ : LocalAmbient n => (1:ℝ)) q=0 at hD
    simp [sphereDivergenceTest,hD]
  change (∫ q in Ω,sphereDivergenceTest (glueSphereRegions M c BR) divFun (fun _=>1) q ∂ν)=_ at hReilly
  rw [hOne] at hReilly
  simp only [one_mul] at hReilly
  rw [setIntegral_congr_fun hΩ hEq,setIntegral_congr_fun hM.1.measurableSet
    (sphereRegionJump_reillyField_eq hM hc hf hE ha hb hTrace hCharge hΔ),
    integral_intrinsic_reillyFlux hM ha hb hLsm.continuous.continuousOn hΔ] at hReilly
  have hDivInt : IntegrableOn divFun Ω ν :=
    integrableOn_glueSphereRegions hM hc (fun s q hq=>
      (continuousAt_sphereDivergence_of_contDiffAt ((hSmooth s q hq).of_le (by simp))).continuousWithinAt)
  have hEnInt : IntegrableOn energyFun Ω ν := by
    apply integrableOn_glueSphereRegions hM hc
    intro s q hq
    have hG : ContinuousAt (gradient (f s)) q :=
      (InnerProductSpace.toDual ℝ (LocalAmbient n)).symm.continuous.continuousAt.comp
        ((hf s q hq).continuousAt_fderiv (by simp))
    exact (hG.norm.pow 2).continuousWithinAt
  have hConst : IntegrableOn (fun _ : LocalAmbient n =>d^2) Ω ν := by
    change Integrable (fun _ : LocalAmbient n =>d^2) (ν.restrict Ω)
    rw [hμ]
    let : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
    exact integrable_const _
  have hHessInt : IntegrableOn hessFun Ω ν := by
    apply ((hConst.sub hDivInt).sub (hEnInt.const_mul (n:ℝ))).congr_fun _ hΩ
    intro q hq
    change d^2-divFun q-(n:ℝ)*energyFun q=hessFun q
    rw [hEq hq];ring
  change (∫ q in Ω,(((fun _ : LocalAmbient n=>d^2)-hessFun) q)-(fun y=>(n:ℝ)*energyFun y) q ∂ν) =_ at hReilly
  rw [integral_sub (hConst.sub hHessInt) (hEnInt.const_mul _)] at hReilly
  simp only [Pi.sub_apply] at hReilly
  rw [
    integral_sub hConst hHessInt,integral_const_mul,integral_const,smul_eq_mul] at hReilly
  change (∫ q,hessFun q ∂sphereVolume n)+(n:ℝ)*(∫ q,energyFun q ∂sphereVolume n)=_
  change (ν.restrict Ω).real univ*d^2-(∫ q,hessFun q ∂(ν.restrict Ω))-
    (n:ℝ)*(∫ q,energyFun q ∂(ν.restrict Ω))=-2*dirichletForm M a b at hReilly
  rw [hμ] at hReilly
  linarith

/-- The exact regular covariant Hessian and radial gradient used in the
weak Poisson identities have the same self-energy; the wall is of zero
volume, and no regularity of a glued normal derivative across it is used. -/
theorem poisson_self_energy_covariant (hM : Hypersurface M)
    (hc : GlobalSides (wall M) c)
    {f : Bool→LocalAmbient n→ℝ} {a b : LocalAmbient n→ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b)
    (hf : ∀ s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hE : ∀ s q,q∈closure (region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0)
    {d : ℝ} (hL : ∀ s q,q∈region M c s→Laplacian.laplacian (f s) q=d)
    (hTrace : ∀ s,EqOn (f s) a M) (hCharge : EqOn b (sphereTraceCharge M c f) M) :
    let T := glueSphereRegions M c (fun s q=>covariantCoordinates (covariantDerivative (gradient (f s)) q))
    let p := glueSphereRegions M c (fun s=>radialTangentField (gradient (f s)))
    (∫ q,‖T q‖^2 ∂sphereVolume n)+(n:ℝ)*(∫ q,‖p q‖^2 ∂sphereVolume n)=
      d^2*(sphereVolume n).real univ+2*dirichletForm M a b := by
  let T := glueSphereRegions M c (fun s q=>covariantCoordinates (covariantDerivative (gradient (f s)) q))
  let p := glueSphereRegions M c (fun s=>radialTangentField (gradient (f s)))
  have hμ : sphereVolume n=(μHE[n+1] : Measure (LocalAmbient n)).restrict (sphere 0 1 \ M) :=
    (sphereVolume_eq_hausdorff_restrict n).trans (restrict_sphere_sdiff_hypersurface hM).symm
  have hAE : ∀ᵐ q∂sphereVolume n,q∈region M c false ∪ region M c true := by
    rw [hμ,region_union]
    exact ae_restrict_mem (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
  have hT : (∫ q,‖T q‖^2 ∂sphereVolume n)=
      ∫ q,glueSphereRegions M c (sphereHessianSquared∘f) q ∂sphereVolume n := by
    apply integral_congr_ae
    filter_upwards [hAE] with q hq
    have hOne (s:Bool) (hs:q∈region M c s) : ‖T q‖^2=glueSphereRegions M c (sphereHessianSquared∘f) q := by
      have hq₁ : ‖q‖=1 := by simpa only [Round,mem_sphere,dist_zero_right] using (region_subset M c s hs).1
      dsimp [T]
      rw [eqOn_glueSphereRegions (fun s q=>covariantCoordinates (covariantDerivative (gradient (f s)) q)) s hs,
        eqOn_glueSphereRegions (sphereHessianSquared∘f) s hs,covariantCoordinates_norm_sq]
      exact covariantGradientEnergy_eq_sphereHessianSquared hq₁
        ((hf s q (subset_closure hs)).of_le (by simp)) (hE s q (subset_closure hs))
    exact hq.elim (hOne false) (hOne true)
  have hp : (∫ q,‖p q‖^2 ∂sphereVolume n)=
      ∫ q,glueSphereRegions M c (fun s y=>‖gradient (f s) y‖^2) q ∂sphereVolume n := by
    apply integral_congr_ae
    filter_upwards [hAE] with q hq
    have hOne (s:Bool) (hs:q∈region M c s) : ‖p q‖^2=glueSphereRegions M c (fun s y=>‖gradient (f s) y‖^2) q := by
      have hq₁ : ‖q‖=1 := by simpa only [Round,mem_sphere,dist_zero_right] using (region_subset M c s hs).1
      dsimp [p]
      rw [eqOn_glueSphereRegions (fun s=>radialTangentField (gradient (f s))) s hs,
        eqOn_glueSphereRegions (fun s y=>‖gradient (f s) y‖^2) s hs]
      unfold radialTangentField
      rw [radialRetraction_eq_self_of_norm_eq_one hq₁]
      change ‖sphereProjectedGradient (f s) q‖^2=_
      rw [sphereProjectedGradient_eq_gradient_of_radialDerivative_eq_zero (hE s q (subset_closure hs)).self_of_nhds]
    exact hq.elim (hOne false) (hOne true)
  change (∫ q,‖T q‖^2 ∂sphereVolume n)+(n:ℝ)*(∫ q,‖p q‖^2 ∂sphereVolume n)=_
  rw [hT,hp]
  exact poisson_self_energy_constant_reilly hM hc ha hb hf hE hL hTrace hCharge

end YauGap.Hodge
