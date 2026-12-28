module
public import YauGap.Rotation.RootWedgePhysicalFamily

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Metric Set Filter
open scoped InnerProductSpace ENNReal BigOperators Topology ContDiff
open YauGap.Geometry YauGap.Harmonic YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V"=>LocalAmbient n

/-- Actual measurable representative of the source spherical gradient,
with the true scalar radial derivative and the actual angular direction. -/
def rootWedgeSourceRadial (weight t:ℝ)(k:ℝ→ℝ)(x y:V):V:=
  deriv (radialCompactGreen n weight t k) (Real.arccos ⟪x,y⟫_ℝ) • wedgeAngularDirection y x

theorem root_wedge_source_radial_measurable (weight t:ℝ)(k:ℝ→ℝ):
    Measurable (Function.uncurry (rootWedgeSourceRadial (n:=n) weight t k)):=by
  have hA:Measurable (fun p:V×V=>wedgeAngularDirection p.2 p.1):=by unfold wedgeAngularDirection roundProjection;fun_prop
  have hD:Measurable (fun p:V×V=>deriv (radialCompactGreen n weight t k) (Real.arccos ⟪p.1,p.2⟫_ℝ)):=
    (measurable_deriv _).comp (Real.continuous_arccos.measurable.comp (measurable_fst.inner measurable_snd))
  exact hD.smul hA

def rootWedgeTangentBorel (M:Set V)(c:Round n→Bool)(weight t:ℝ)(k:ℝ→ℝ)(G:V→ℝ)(x:V):V:=
  ∫ y,G y • directSphereTransport y x (rootWedgeTangential (rootWedgeNormalExt M c y) (rootWedgeSourceRadial weight t k x y))∂surfaceMeasure M

theorem root_wedge_tangent_borel_measurable {M:Set V}(hM:Hypersurface M){c:Round n→Bool}(hc:GlobalSides (wall M) c)
    (weight t:ℝ)(k:ℝ→ℝ)(G:V→ℝ)(hG:Measurable G):Measurable (rootWedgeTangentBorel M c weight t k G):=by
  haveI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hS:=root_wedge_source_radial_measurable (n:=n) weight t k
  have hN:=root_wedge_normalExt_measurable hM hc
  have hT:Measurable (fun p:V×V=>rootWedgeTangential (rootWedgeNormalExt M c p.2) (rootWedgeSourceRadial weight t k p.1 p.2)):=by
    unfold rootWedgeTangential Function.uncurry at *
    fun_prop
  have hF:Measurable (fun p:V×V=>G p.2 • directSphereTransport p.2 p.1 (rootWedgeTangential (rootWedgeNormalExt M c p.2) (rootWedgeSourceRadial weight t k p.1 p.2))):=by
    unfold directSphereTransport;fun_prop
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

theorem root_wedge_tangent_borel_eq {M:Set V}(hM:Hypersurface M){c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (G:V→ℝ){x:V}(hx:‖x‖=1)(hxM:x∉M):
    rootWedgeTangentBorel M c weight t k G x=wedgeActualTangential M weight t k G x:=by
  unfold rootWedgeTangentBorel wedgeActualTangential
  apply integral_congr_ae
  filter_upwards[ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
  have he : rootWedgeSourceRadial weight t k x y=roundGradient (wedgeActualGreen weight t k x) y:=
    (wedgeActualGreen_gradient_direction hw ht htπ hI hx (hM.2.2.1 y hy) (fun h=>hxM (h.symm▸hy))).symm
  rw [he,root_wedge_normalExt_eq hy]
  congr 2
  unfold rootWedgeTangential
  exact sub_eq_iff_eq_add.mpr (wedge_source_gradient_decompose hM hc hy _)

end YauGap.Rotation
