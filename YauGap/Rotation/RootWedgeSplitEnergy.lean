module
public import YauGap.Rotation.RootWedgeTangentBorel

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace ENNReal BigOperators Topology ContDiff
open YauGap.Geometry YauGap.Harmonic YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V"=>LocalAmbient n

theorem root_wedge_squared_add_le {F:Type*}[NormedAddCommGroup F][InnerProductSpace ℝ F][CompleteSpace F]
    (u w v:F):rootWedgeSquared (-u+w) v≤2*rootWedgeSquared u v+2*rootWedgeSquared w v:=by
  simp_rw [←root_wedge_linear_norm_sq, map_add,map_neg]
  have h:=norm_add_le (-rootWedgeLinear v u) (rootWedgeLinear v w)
  rw [norm_neg] at h
  have h2:=pow_le_pow_left₀ (norm_nonneg _) h (2:ℕ)
  nlinarith [sq_nonneg (‖rootWedgeLinear v u‖-‖rootWedgeLinear v w‖)]

theorem root_wedge_squared_le_product {F:Type*}[NormedAddCommGroup F][InnerProductSpace ℝ F]
    (u v:F):rootWedgeSquared u v≤‖u‖^2*‖v‖^2:=by unfold rootWedgeSquared; exact sub_le_self _ (sq_nonneg _)

/-- The actual compact potential gradient is the sum of its literal
normal and tangential derivatives. Wedge with a genuine supported bounded
volume vector, and integrate exactly on the true spherical volume. -/
theorem root_wedge_actual_split_energy {M:Set V}(hM:Hypersurface M){c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ}(hG:ContDiff ℝ 1 G)(v:V→V)(Q:Set V)(hQ:MeasurableSet Q)
    {L:ℝ}(hL:0≤L)(hV:∀x∈Q,‖v x‖≤L)(hSupport:∀x∉Q,v x=0):
    (∫⁻ x,ENNReal.ofReal (rootWedgeSquared (roundGradient (wedgeActualPotential M weight t k G) x) (v x))∂sphereVolume n)≤
      2*(∫⁻ x,ENNReal.ofReal (rootWedgeSquared (wedgeActualNormal M c weight t k G x) (v x))∂sphereVolume n)+
      ENNReal.ofReal (2*L^2)*(∫⁻ x,ENNReal.ofReal (‖wedgeActualTangential M weight t k G x‖^2)∂(sphereVolume n).restrict Q):=by
  classical
  let μ:=sphereVolume n
  let T:=fun x=>ENNReal.ofReal (‖wedgeActualTangential M weight t k G x‖^2)
  let N:=fun x=>ENNReal.ofReal (rootWedgeSquared (wedgeActualNormal M c weight t k G x) (v x))
  have hOff:∀ᵐ x∂μ,x∉M:=ae_iff.2 (by simpa only [not_not,ofPred_mem_eq] using Limit.sphereVolume_interface_null hM)
  have hUnit:∀ᵐ x∂μ,‖x‖=1:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hPt:∀ᵐ x∂μ,ENNReal.ofReal (rootWedgeSquared (roundGradient (wedgeActualPotential M weight t k G) x) (v x))≤
      2*N x+ENNReal.ofReal (2*L^2)*(Q.indicator T x):=by
    filter_upwards[hOff,hUnit] with x hx hunit
    rw [(wedge_actual_potential_split hM hc hw ht htπ hI hG hunit hx).2]
    by_cases hxQ:x∈Q
    · rw [indicator_of_mem hxQ]
      let u:=wedgeActualTangential M weight t k G x
      let w:=wedgeActualNormal M c weight t k G x
      have hN:0≤rootWedgeSquared w (v x):=by rw [←root_wedge_linear_norm_sq];positivity
      have hTang:rootWedgeSquared u (v x)≤‖u‖^2*L^2:=
        (root_wedge_squared_le_product u (v x)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hV x hxQ) 2) (sq_nonneg _))
      have hBound:=root_wedge_squared_add_le u w (v x)
      have hR:=hBound.trans (show 2*rootWedgeSquared u (v x)+2*rootWedgeSquared w (v x)≤2*rootWedgeSquared w (v x)+2*L^2*‖u‖^2 by nlinarith [hTang])
      have H:=ENNReal.ofReal_le_ofReal hR
      rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,
        ENNReal.ofReal_mul (by positivity:0≤2*L^2)] at H
      exact H
    · simp [hSupport x hxQ,rootWedgeSquared,N,indicator_of_notMem hxQ]
  -- Off M the derivative decomposition also provides measurable
  -- representatives for the true vector integrals. We only need the
  -- indicator-weighted term to be a.e. measurable for integral additivity.
  have hTanAE : AEMeasurable T μ := by
    have hT : Measurable (fun x=>ENNReal.ofReal (‖rootWedgeTangentBorel M c weight t k G x‖^2)):=
      ((root_wedge_tangent_borel_measurable hM hc weight t k G hG.continuous.measurable).norm.pow_const 2).ennreal_ofReal
    apply hT.aemeasurable.congr
    filter_upwards[hOff,hUnit] with x hx hunit
    unfold T
    rw [root_wedge_tangent_borel_eq hM hc hw ht htπ hI G hunit hx]
  calc
    _≤∫⁻ x,2*N x+ENNReal.ofReal (2*L^2)*(Q.indicator T x)∂μ:=lintegral_mono_ae hPt
    _=2*(∫⁻ x,N x∂μ)+ENNReal.ofReal (2*L^2)*(∫⁻ x in Q,T x∂μ):=by
      have hT : AEMeasurable (fun x=>ENNReal.ofReal (2*L^2)*Q.indicator T x) μ := aemeasurable_const.mul (hTanAE.indicator hQ)
      rw [lintegral_add_right' (fun x=>2*N x) hT,
        lintegral_const_mul' _ _ (by norm_num),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator hQ]
    _=_:=rfl

end YauGap.Rotation
