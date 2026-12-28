module
public import YauGap.Rotation.ProfileTangentialDualSelectedGrowth
public import YauGap.Rotation.AngularScaleGeometryActualCross
public import YauGap.Limit.ActualPoissonH1CurlPairing

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Function YauGap.Geometry YauGap.Hodge YauGap.Limit
open scoped Topology InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 2000000

theorem angularGlobal_weighted_restrict {M P:Set V}{c:ℝ}(hc:0<c)
    (A:V→ℝ)(hA:Measurable A)(hAb:∀x,0≤A x∧A x≤1)(hP:MeasurableSet P)
    (hSupp:∀ᵐ y∂surfaceMeasure M,y∉P→A y=0):
    (ENNReal.ofReal c•surfaceMeasure M).withDensity (fun y=>ENNReal.ofReal (A y))≤
      (ENNReal.ofReal c•surfaceMeasure M).restrict P:=by
  rw [←withDensity_indicator_one hP]
  apply withDensity_mono
  filter_upwards [Measure.ae_smul_measure hSupp (ENNReal.ofReal c)] with y hy
  by_cases h:y∈P
  · rw [indicator_of_mem h];exact ENNReal.ofReal_le_one.mpr (hAb y).2
  · rw [indicator_of_notMem h,hy h,ENNReal.ofReal_zero]

theorem angularGlobal_normalized_lintegral {M:Set V}(hM:Hypersurface M){c:ℝ}(hc:0<c)(g:V→ℝ≥0∞):
    (∫⁻ x:S,g x.val∂sphericalSurfaceMeasure M)=
      (ENNReal.ofReal (c*W))⁻¹*(∫⁻x,g x∂ENNReal.ofReal c•surfaceMeasure M):=by
  have h:=angularScale_weighted_surface_lintegral hM (fun _=>(1:ℝ)) measurable_const g
  simp only [angularScaleWeightedMeasure,ENNReal.ofReal_one] at h
  change (∫⁻ y:S,g y.val∂(sphericalSurfaceMeasure M).withDensity 1)=
    (roundVolume n univ)⁻¹*(∫⁻y,g y∂(surfaceMeasure M).withDensity 1) at h
  rw [withDensity_one,withDensity_one] at h
  have hW:ENNReal.ofReal W=roundVolume n univ:=by
    change ENNReal.ofReal ((roundVolume n) univ).toReal=_
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hc0:ENNReal.ofReal c≠0:=(ENNReal.ofReal_pos.mpr hc).ne'
  have hcfin:ENNReal.ofReal c≠⊤:=ENNReal.ofReal_ne_top
  have hW0:roundVolume n univ≠0:=by
    intro hh
    have hp:=roundVolume_mass_pos n
    change 0<((roundVolume n) univ).toReal at hp
    rw [hh,ENNReal.toReal_zero] at hp
    exact lt_irrefl _ hp
  rw [h,lintegral_smul_measure,smul_eq_mul,ENNReal.ofReal_mul hc.le,hW,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hcfin)]
  calc
    _=(roundVolume n univ)⁻¹*((ENNReal.ofReal c)⁻¹*ENNReal.ofReal c)*(∫⁻x,g x∂surfaceMeasure M):=by
      rw [ENNReal.inv_mul_cancel hc0 hcfin,mul_one]
    _=_:=by ac_rfl

theorem angularGlobal_normalized_energy {M:Set V}(hM:Hypersurface M){c E:ℝ}(hc:0<c)(hE:0≤E)
    (e:V→ℝ)(hEn:(∫⁻x,ENNReal.ofReal (e x)^2∂ENNReal.ofReal c•surfaceMeasure M)≤ENNReal.ofReal E):
    (∫⁻x:S,ENNReal.ofReal (e x.val)^2∂sphericalSurfaceMeasure M)≤ENNReal.ofReal (E/(c*W)):=by
  rw [angularGlobal_normalized_lintegral hM hc (fun x=>ENNReal.ofReal (e x)^2)]
  have hs:0<c*W:=mul_pos hc (roundVolume_mass_pos n)
  refine (mul_le_mul_right hEn _).trans_eq ?_
  rw [show E/(c*W)=(c*W)⁻¹*E by ring,ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),ENNReal.ofReal_inv_of_pos hs]

/-- Exact rescaling of the positive sharp Haar angular family. The
supremum is kept in normalized units until the common physical area
factor is multiplied back after the finite absorption. -/
theorem angularGlobal_physical_ENNReal {c v B:ℝ}(hc:0<c)(hv:0≤v)
    (hB:(c*W)^2*v≤B):
    (ENNReal.ofReal c*(roundVolume n univ))^2*ENNReal.ofReal v≤ENNReal.ofReal B:=by
  rw [←ENNReal.ofReal_toReal (measure_ne_top (roundVolume n) univ),←ENNReal.ofReal_mul hc.le,
    ←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hB

end YauGap.Rotation
