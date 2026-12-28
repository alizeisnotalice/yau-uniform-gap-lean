module

public import YauGap.Rotation.ProjectorVariableActualFinite
public import YauGap.Hodge.CoordinateTrace

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Limit

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- True radial cutoff extension converts a sphere-supported test to a
smooth globally supported test, preserving its full covariant jet and
all physical trace pairings. -/
theorem projectorVariable_trace_extension_support_jet {Y:V → V} (hY:ContDiff ℝ ∞ Y)
    {S:Set V} (hS:IsClosed S) (hYsupport:∀q∈unitSphere n,q∉S → Y q=0):
    ContDiff ℝ ∞ (traceRadialExtension Y) ∧
    tsupport (traceRadialExtension Y)⊆radialRetraction ⁻¹' S ∧
    ∀q∈unitSphere n,oneFormJetRep (traceRadialExtension Y) q=oneFormJetRep Y q ∧
      radialTangentField (traceRadialExtension Y) q=radialTangentField Y q := by
  let Z:=traceRadialExtension Y
  have hZ:=contDiff_traceRadialExtension hY
  have hE (q:V) (hq:q≠0):radialTangentField Z q=radialTangentField Y q:=by
    let u:=radialRetraction q
    have hu:‖u‖=1:=norm_radialRetraction hq
    have hZu:Z u=radialTangentField Y u:=(traceRadialExtension_eventuallyEq Y hu).self_of_nhds
    have he:radialTangentField Y u=radialTangentField Y q:=by
      unfold radialTangentField
      change roundProjection (radialRetraction u) (Y (radialRetraction u))=roundProjection u (Y u)
      rw [radialRetraction_eq_self_of_norm_eq_one hu]
    change roundProjection u (Z u)=_
    rw [hZu,←he,roundProjection]
    have hInner:⟪radialTangentField Y u,u⟫_ℝ=0:=(real_inner_comm _ _).trans (inner_radialTangentField_position Y u)
    rw [hInner,zero_smul,sub_zero]
  refine ⟨hZ,?_,?_⟩
  · intro q hq
    by_contra hOff
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hq
    by_cases hq0:q=0
    · subst q
      let R (q:V):ℝ:=⟪q,q⟫_ℝ
      have hR:Continuous R:=continuous_id.inner continuous_id
      have hh:traceRadiusBump =ᶠ[𝓝 (R (0:V))] 0:=by
        apply notMem_tsupport_iff_eventuallyEq.mp
        rw [traceRadiusBump.tsupport_eq]
        norm_num [R,traceRadiusBump,mem_closedBall,Real.dist_eq]
      filter_upwards [hR.continuousAt.tendsto.eventually hh] with y hy
      change traceRadiusBump (R y) • radialTangentField Y y=0
      rw [show traceRadiusBump (R y)=0 from hy,zero_smul]
    · have hh:∀ᶠ y in 𝓝 q,radialRetraction y∈Sᶜ:=
        (contDiffAt_radialRetraction (k:=1) hq0).continuousAt.tendsto.eventually (hS.isOpen_compl.mem_nhds hOff)
      have hn:∀ᶠ y in 𝓝 q,y≠0:=eventually_ne_nhds hq0
      filter_upwards [hh,hn] with y hy hy0
      have hY0:=hYsupport (radialRetraction y) (norm_radialRetraction hy0) hy
      simp [Z,traceRadialExtension,radialTangentField,roundProjection,hY0]
  · intro q hq
    have hq0:q≠0:=by intro h; simp [h] at hq
    have he:radialTangentField Z=ᶠ[𝓝 q] radialTangentField Y:=by
      filter_upwards [eventually_ne_nhds hq0] with y hy
      exact hE y hy
    constructor
    · unfold oneFormJetRep covariantDerivative
      rw [he.self_of_nhds,he.fderiv_eq]
    · exact hE q hq0

end YauGap.Rotation
