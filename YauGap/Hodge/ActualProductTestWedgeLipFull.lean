module
public import YauGap.Hodge.ActualProductTestWedgeLipSchur
public import YauGap.Hodge.ActualProductTestWedgeLipNormal

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset ContinuousLinearMap
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators
set_option maxHeartbeats 2500000
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
theorem actualProduct_wedge_continuous_split_energy {M:Set V}(hM:Hypersurface M){c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ}(hG:Continuous G)(v:V→V)(Q:Set V)(hQ:MeasurableSet Q)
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
    rw [(actualProduct_wedge_continuous_split hM hc hw ht htπ hI hG hunit hx).2]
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
      ((root_wedge_tangent_borel_measurable hM hc weight t k G hG.measurable).norm.pow_const 2).ennreal_ofReal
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

theorem actualProduct_wedge_lip_full_family {I:Type*}(s:Finset I)
    {M:Set V}(hM:Hypersurface M)(hn:2≤n){c:Round n→Bool}(hc:GlobalSides (wall M) c)
    (r weight:I→ℝ)(hr:∀i∈s,0<r i)(hw:∀i∈s,0<weight i)
    (σ b C D L:ℝ)(hσ:0≤σ)(hb:0<b)(hC:0≤C)(hD:0≤D)(hL:0≤L)
    (htπ:∀i∈s,b*r i≤Real.pi/2)(k:I→ℝ→ℝ)
    (hI:∀i∈s,IntegrableOn (fun a=>k i a*(weight i*Real.sin a^n)) (Icc 0 (b*r i)))
    (hK:∀i∈s,∀l∈Ioo 0 (b*r i),|radialCompactGreen n (weight i) (b*r i) (k i) l|≤D*l^(1-(n:ℝ)))
    (G:I→V→ℝ)(hG:∀i∈s,Continuous (G i))(Sdata:∀i∈s,ActualProductScalarData M (G i))
    (P Q:I→Set V)(hP:∀i∈s,MeasurableSet (P i))(hQ:∀i∈s,MeasurableSet (Q i))
    (hSuppG:∀i∈s,∀y∈M,y∉P i→G i y=0∧intrinsicTraceGradient M (G i) y=0)
    (v:I→V→V)(hV:∀i∈s,∀x∈Q i,‖v i x‖≤L/r i)(hSuppV:∀i∈s,∀x∉Q i,v i x=0)
    (hRow:∀i∈s,∀x h,0<h→h≤b*r i→((surfaceMeasure M).restrict (P i)) (ball x h)≤ENNReal.ofReal ((σ/r i)*h^n))
    (hCol:∀i∈s,∀y h,0<h→h≤b*r i→(sphereVolume n) (ball y h)≤ENNReal.ofReal (C*h^(n+1)))
    (BN BT BG:ℝ≥0∞)
    (hN:∑ i∈s,∫⁻ x,ENNReal.ofReal (rootWedgeSquared (wedgeActualNormal M c (weight i) (b*r i) (k i) (G i) x) (v i x))∂sphereVolume n≤BN)
    (hT:∑ i∈s,∫⁻ y,(ENNReal.ofReal (|G i y|+‖intrinsicTraceGradient M (G i) y‖))^2∂(surfaceMeasure M).restrict (P i)≤BT)
    (hG2:∑ i∈s,∫⁻ y,(ENNReal.ofReal |G i y|)^2∂(surfaceMeasure M).restrict (P i)≤BG):
    (∑ i∈s,∫⁻ x,ENNReal.ofReal (rootWedgeSquared (roundGradient (wedgeActualPotential M (weight i) (b*r i) (k i) (G i)) x) (v i x))∂sphereVolume n)
      ≤2*BN+ENNReal.ofReal (2*L^2*(12*((3*(n:ℝ)+7)*D)^2*((2:ℝ)^(n-1))^2)*σ*C*b^3)*BT ∧
    (∑ i∈s,ENNReal.ofReal (1/(r i)^2)*(∫⁻ x,ENNReal.ofReal (|wedgeActualPotential M (weight i) (b*r i) (k i) (G i) x|^2)∂sphereVolume n))
      ≤ENNReal.ofReal ((12*D^2*((2:ℝ)^(n-1))^2)*σ*C*b^3)*BG:=by
  let DN:=12*((3*(n:ℝ)+7)*D)^2*((2:ℝ)^(n-1))^2
  let DV:=12*D^2*((2:ℝ)^(n-1))^2
  have hDN:0≤DN:=by dsimp[DN];positivity
  have hDV:0≤DV:=by dsimp[DV];positivity
  constructor
  · calc
      _≤∑ i∈s,(2*(∫⁻ x,ENNReal.ofReal (rootWedgeSquared (wedgeActualNormal M c (weight i) (b*r i) (k i) (G i) x) (v i x))∂sphereVolume n)+
        ENNReal.ofReal (2*(L/r i)^2)*(∫⁻ x,ENNReal.ofReal (‖wedgeActualTangential M (weight i) (b*r i) (k i) (G i) x‖^2)∂(sphereVolume n).restrict (Q i))):=by
        apply Finset.sum_le_sum
        intro i hi
        exact actualProduct_wedge_continuous_split_energy hM hc (hw i hi) (mul_pos hb (hr i hi)) (htπ i hi) (hI i hi) (hG i hi) _ _ (hQ i hi) (div_nonneg hL (hr i hi).le) (hV i hi) (hSuppV i hi)
      _≤∑ i∈s,(2*(∫⁻ x,ENNReal.ofReal (rootWedgeSquared (wedgeActualNormal M c (weight i) (b*r i) (k i) (G i) x) (v i x))∂sphereVolume n)+
        ENNReal.ofReal (2*L^2*DN*σ*C*b^3)*(∫⁻ y,(ENNReal.ofReal (|G i y|+‖intrinsicTraceGradient M (G i) y‖))^2∂(surfaceMeasure M).restrict (P i))):=by
        apply Finset.sum_le_sum
        intro i hi
        apply add_le_add_right
        have H:=actualProduct_wedge_lip_tangential_schur hM hn (hw i hi) (mul_pos hb (hr i hi)) (htπ i hi) hD (div_nonneg hσ (hr i hi).le) hC (hI i hi) (hK i hi) (hG i hi) (Sdata i hi) (P i) (Q i) (hP i hi) (hSuppG i hi) (hRow i hi)
          (fun y h hp hh=>(Measure.restrict_le_self (s:=Q i) (μ:=sphereVolume n) _).trans (hCol i hi y h hp hh))
        refine (mul_le_mul_right H _).trans_eq ?_
        rw [←mul_assoc,root_wedge_t_scale DN σ C b (r i) L (hr i hi) hDN hσ hC hb.le hL]
      _=2*(∑ i∈s,∫⁻ x,ENNReal.ofReal (rootWedgeSquared (wedgeActualNormal M c (weight i) (b*r i) (k i) (G i) x) (v i x))∂sphereVolume n)+
          ENNReal.ofReal (2*L^2*DN*σ*C*b^3)*(∑ i∈s,∫⁻ y,(ENNReal.ofReal (|G i y|+‖intrinsicTraceGradient M (G i) y‖))^2∂(surfaceMeasure M).restrict (P i)):=by
        rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
      _≤_:=add_le_add (mul_le_mul_right hN _) (mul_le_mul_right hT _)
  · calc
      _≤∑ i∈s,ENNReal.ofReal (DV*σ*C*b^3)*(∫⁻ y,(ENNReal.ofReal |G i y|)^2∂(surfaceMeasure M).restrict (P i)):=by
        apply Finset.sum_le_sum
        intro i hi
        have H:=actualProduct_wedge_continuous_potential_schur hM hn (hw i hi) (mul_pos hb (hr i hi)) (htπ i hi) hD (div_nonneg hσ (hr i hi).le) hC (hI i hi) (hK i hi) (hG i hi) (P i) univ (hP i hi) (fun y hy hp=>(hSuppG i hi y hy hp).1) (hRow i hi)
          (fun y h hp hh=>(Measure.restrict_le_self (s:=univ) (μ:=sphereVolume n) _).trans (hCol i hi y h hp hh))
        rw [Measure.restrict_univ] at H
        refine (mul_le_mul_right H _).trans_eq ?_
        rw [←mul_assoc,root_wedge_value_scale DV σ C b (r i) (hr i hi) hDV hσ hC hb.le]
      _=ENNReal.ofReal (DV*σ*C*b^3)*(∑ i∈s,∫⁻ y,(ENNReal.ofReal |G i y|)^2∂(surfaceMeasure M).restrict (P i)):=by rw [Finset.mul_sum]
      _≤_:=mul_le_mul_right hG2 _


end YauGap.Hodge
