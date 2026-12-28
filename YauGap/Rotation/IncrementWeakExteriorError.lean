module
public import YauGap.Rotation.IncrementWeakExteriorActualGeneral
public import YauGap.Hodge.TraceField

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic
namespace YauGap.Rotation
variable {n:ℕ}{M:Set (LocalAmbient n)}{c:Round n→Bool}
local notation "V" => LocalAmbient n

theorem incrementExteriorBoundaryError_continuousOn (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {N X Y:V→V}(hN:ContDiff ℝ ∞ N)(hX:ContDiff ℝ ∞ X)(hY:ContDiff ℝ ∞ Y)(e:V):
    ContinuousOn (incrementExteriorBoundaryError M c N e X Y) M:=by
  have hν:=continuousOn_outwardSphereNormal hM hc
  have ht(V₁:V→V)(h:ContDiff ℝ ∞ V₁):ContinuousOn (radialTangentField V₁) M:=by
    intro q hq
    have hq1:=hM.2.2.1 q hq
    have hq0:q≠0:=by intro e; simp [e] at hq1
    exact (contDiffAt_radialTangentField hq0 h.contDiffAt).continuousAt.continuousWithinAt
  have hXt:=ht X hX
  have hYt:=ht Y hY
  have hD:Continuous (fderiv ℝ N):=hN.continuous_fderiv (by simp)
  have hL(V₁:V→V)(h:ContinuousOn V₁ M):
      ContinuousOn (fun q=>⟪e,sphereTangentProjection q (fderiv ℝ N q (surfaceTangent M q (V₁ q)))⟫_ℝ) M:=by
    have hT:=continuousOn_surfaceTangent_apply hM h
    have hDT:ContinuousOn (fun q=>fderiv ℝ N q (surfaceTangent M q (V₁ q))) M:=
      hD.continuousOn.clm_apply hT
    unfold sphereTangentProjection
    change ContinuousOn (fun q=>⟪e, fderiv ℝ N q (surfaceTangent M q (V₁ q))-
      ⟪q,fderiv ℝ N q (surfaceTangent M q (V₁ q))⟫_ℝ • q⟫_ℝ) M
    have hi:ContinuousOn (fun q:V=>q) M:=continuous_id.continuousOn
    have hI:ContinuousOn (fun q=>⟪q,fderiv ℝ N q (surfaceTangent M q (V₁ q))⟫_ℝ) M:=hi.inner hDT
    have hS:ContinuousOn (fun q=>⟪q,fderiv ℝ N q (surfaceTangent M q (V₁ q))⟫_ℝ • q) M:=hI.smul hi
    exact continuousOn_const.inner (hDT.sub hS)
  exact ((hL (radialTangentField X) hXt).mul (hYt.inner hν)).sub
    ((hL (radialTangentField Y) hYt).mul (hXt.inner hν))

theorem incrementExteriorBoundaryError_bounded (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {N X Y:V→V}(hN:ContDiff ℝ ∞ N)(hX:ContDiff ℝ ∞ X)(hY:ContDiff ℝ ∞ Y)(e:V):
    ∃ C:ℝ,0≤C∧∀ q∈M,|incrementExteriorBoundaryError M c N e X Y q|≤C:=by
  obtain ⟨C,hC⟩:=hM.1.exists_bound_of_continuousOn
    (incrementExteriorBoundaryError_continuousOn hM hc hN hX hY e)
  exact ⟨max C 0,le_max_right _ _,fun q hq=>(by simpa only [Real.norm_eq_abs] using hC q hq : |incrementExteriorBoundaryError M c N e X Y q|≤C).trans (le_max_left _ _)⟩

end YauGap.Rotation
