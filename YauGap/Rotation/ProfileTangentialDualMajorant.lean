module
public import YauGap.Rotation.ProfileTangentialDualScaledNear
public import YauGap.Rotation.ProjectorVariableActualC1CompFinite
public import YauGap.Limit.ActualMajorantChambers

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling YauGap.Harmonic YauGap.Limit
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

def profileNormalizedDual (σ:ℝ)(χ:V→ℝ)(Y:V→V)(q:V):V:=
  ((Real.sqrt σ)⁻¹*χ q)•Y q

def profileNormalizedMajorant (σ r A F:ℝ)(Y:V→V)(q:V):ℝ:=
  (12*F^2*A^2/σ)*(‖oneFormJetRep Y q‖^2+r⁻¹^2*‖radialTangentField Y q‖^2)

theorem profileNormalizedDual_C1 {χ:V→ℝ}{Y:V→V}
    (hχ:ContDiff ℝ ∞ χ)(hY:ContDiff ℝ 1 Y)(σ:ℝ):
    ContDiff ℝ 1 (profileNormalizedDual σ χ Y):=
  ((contDiff_const.mul hχ).of_le (by simp : (1:ℕ∞ω)≤(∞:ℕ∞ω))).smul hY

theorem profileNormalizedDual_support (σ:ℝ)(χ:V→ℝ)(Y:V→V):
    tsupport (profileNormalizedDual σ χ Y)⊆tsupport χ:=by
  apply closure_mono
  intro q hq
  by_contra hn
  have hχ:χ q=0:=notMem_support.mp hn
  exact (mem_support.mp hq) (by simp [profileNormalizedDual,hχ])

theorem profileNormalizedDual_pointwise {χ:V→ℝ}{Y:V→V}
    (hχ:ContDiff ℝ ∞ χ)(hY:ContDiff ℝ 1 Y){σ r A:ℝ}
    (hσ:0<σ)(hr:0<r)(hA:0≤A){q:V}(hq:‖q‖=1)
    (hχ0:|χ q|≤A)(hχ1:‖roundGradient χ q‖≤A/r):
    ‖oneFormJetRep (profileNormalizedDual σ χ Y) q‖^2≤
      (2*A^2/σ)*(‖oneFormJetRep Y q‖^2+r⁻¹^2*‖radialTangentField Y q‖^2) ∧
    ‖radialTangentField (profileNormalizedDual σ χ Y) q‖^2≤
      (A^2/σ)*‖radialTangentField Y q‖^2:=by
  let a (y:V):ℝ:=(Real.sqrt σ)⁻¹*χ y
  have ha:ContDiff ℝ ∞ a:=(contDiff_const (c:=(Real.sqrt σ)⁻¹)).mul hχ
  have hs:0<Real.sqrt σ:=Real.sqrt_pos.2 hσ
  have hS:((Real.sqrt σ)⁻¹)^2=1/σ:=by rw [inv_pow,Real.sq_sqrt hσ.le,one_div]
  have ha0:a q^2≤A^2/σ:=by
    dsimp[a]
    rw [mul_pow,hS]
    have hh:=pow_le_pow_left₀ (abs_nonneg _) hχ0 2
    rw [sq_abs] at hh
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
  have ha1:‖roundGradient a q‖^2≤(A/r)^2/σ:=by
    rw [ActualChamberExtension.roundGradient_scale_smooth hχ (Real.sqrt σ)⁻¹ q]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs.le),mul_pow,hS]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hχ1 2) (by positivity)).trans_eq (by ring)
  have hJet:=projectorVariable_C1_product_raw ha hY hq
  have hV:‖radialTangentField (profileNormalizedDual σ χ Y) q‖^2=
      a q^2*‖radialTangentField Y q‖^2:=by
    change ‖radialTangentField (fun y=>a y•Y y) q‖^2=_
    rw [radialTangentField_smul]
    change ‖radialExtension a q•radialTangentField Y q‖^2=_
    rw [radialExtension,Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one hq,norm_smul,
      Real.norm_eq_abs,mul_pow,sq_abs]
  constructor
  · change ‖oneFormJetRep (fun y=>a y•Y y) q‖^2≤_
    refine hJet.trans ?_
    calc
      _≤2*(A^2/σ)*‖oneFormJetRep Y q‖^2+2*((A/r)^2/σ)*‖radialTangentField Y q‖^2:=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha0 (by norm_num)) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha1 (by norm_num)) (sq_nonneg _))
      _=_:=by field_simp [hσ.ne',hr.ne'] <;> ring
  · rw [hV]
    exact mul_le_mul_of_nonneg_right ha0 (sq_nonneg _)

theorem profileNormalizedMajorant_pointwise {χ:V→ℝ}{Y:V→V}
    (hχ:ContDiff ℝ ∞ χ)(hY:ContDiff ℝ 1 Y){σ r A F g G:ℝ}
    (hσ:0<σ)(hr:0<r)(hA:0≤A)(hF:0≤F){q:V}(hq:‖q‖=1)
    (hχ0:|χ q|≤A)(hχ1:‖roundGradient χ q‖≤A/r)
    (hg:|g|≤F)(hG:|G|≤F/r):
    4*(g^2*‖oneFormJetRep (profileNormalizedDual σ χ Y) q‖^2+
      G^2*‖radialTangentField (profileNormalizedDual σ χ Y) q‖^2)≤
      profileNormalizedMajorant σ r A F Y q:=by
  obtain ⟨hjet,hval⟩:=profileNormalizedDual_pointwise hχ hY hσ hr hA hq hχ0 hχ1
  have hg2:=pow_le_pow_left₀ (abs_nonneg _) hg 2
  have hG2:=pow_le_pow_left₀ (abs_nonneg _) hG 2
  rw [sq_abs] at hg2 hG2
  unfold profileNormalizedMajorant
  calc
    _≤4*(F^2*((2*A^2/σ)*(‖oneFormJetRep Y q‖^2+r⁻¹^2*‖radialTangentField Y q‖^2))+
      (F/r)^2*((A^2/σ)*‖radialTangentField Y q‖^2)):=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul hg2 hjet (sq_nonneg _) (sq_nonneg _))
          (mul_le_mul hG2 hval (sq_nonneg _) (sq_nonneg _))) (by norm_num)
    _≤_:=by
      have hz:0≤(4*F^2*A^2/σ)*‖oneFormJetRep Y q‖^2:=by positivity
      have hEq:4*(F^2*((2*A^2/σ)*(‖oneFormJetRep Y q‖^2+r⁻¹^2*‖radialTangentField Y q‖^2))+
        (F/r)^2*((A^2/σ)*‖radialTangentField Y q‖^2))+(4*F^2*A^2/σ)*‖oneFormJetRep Y q‖^2=
        (12*F^2*A^2/σ)*(‖oneFormJetRep Y q‖^2+r⁻¹^2*‖radialTangentField Y q‖^2):=by
        field_simp [hσ.ne',hr.ne'] <;> ring
      linarith

theorem profileNormalizedMajorant_integrable {Y:V→V}(hY:ContDiff ℝ 1 Y)(σ r A F:ℝ):
    Integrable (profileNormalizedMajorant σ r A F Y) (sphereVolume n):=by
  have hJi:Integrable (fun q=>‖oneFormJetRep Y q‖^2) (sphereVolume n):=
    (projectorVariable_C1_jet_memLp hY).integrable_norm_pow (by decide)
  have hVal:ContinuousOn (fun q=>‖radialTangentField Y q‖^2) (sphere (0:V) 1):=by
    have hc:=((WithLp.fstL 2 ℝ V (CovariantTensor n)).continuous.comp_continuousOn
      (projectorVariable_C1_jet_continuous hY)).norm.pow 2
    apply hc.congr
    intro q hq
    rfl
  have hVi:Integrable (fun q=>‖radialTangentField Y q‖^2) (sphereVolume n):=by
    rw [sphereVolume_eq_hausdorff_restrict]
    exact hVal.integrableOn_of_subset_isCompact (isCompact_sphere _ _) isClosed_sphere.measurableSet Subset.rfl measure_unitSphere_ne_top
  exact (hJi.add (hVi.const_mul (r⁻¹^2))).const_mul (12*F^2*A^2/σ)

theorem profileNormalizedMajorant_integral_bound {Y:V→V}(hY:ContDiff ℝ 1 Y)
    {σ r A F U₀ U₁:ℝ}(hσ:0<σ)(hr:0<r)(hr1:r≤1)
    (hA:0≤A)(hF:0≤F)(hU₀:0≤U₀)(hU₁:0≤U₁)
    (hVal:(∫ y,‖radialTangentField Y y‖^2∂sphereVolume n)≤U₀*σ*r^2)
    (hCov:(∫ y,covariantEnergy Y y∂sphereVolume n)≤U₁*σ):
    (∫ q,profileNormalizedMajorant σ r A F Y q∂sphereVolume n)≤12*F^2*A^2*(2*U₀+U₁):=by
  have hJi:Integrable (fun q=>‖oneFormJetRep Y q‖^2) (sphereVolume n):=
    (projectorVariable_C1_jet_memLp hY).integrable_norm_pow (by decide)
  have hValC:ContinuousOn (fun q=>‖radialTangentField Y q‖^2) (sphere (0:V) 1):=by
    have hc:=((WithLp.fstL 2 ℝ V (CovariantTensor n)).continuous.comp_continuousOn
      (projectorVariable_C1_jet_continuous hY)).norm.pow 2
    apply hc.congr;intro q hq;rfl
  have hVi:Integrable (fun q=>‖radialTangentField Y q‖^2) (sphereVolume n):=by
    rw [sphereVolume_eq_hausdorff_restrict]
    exact hValC.integrableOn_of_subset_isCompact (isCompact_sphere _ _) isClosed_sphere.measurableSet Subset.rfl measure_unitSphere_ne_top
  have hCi:Integrable (covariantEnergy Y) (sphereVolume n):=by
    have hEq:(covariantEnergy Y)=fun q=>‖oneFormJetRep Y q‖^2-‖radialTangentField Y q‖^2:=by
      funext q;rw [oneFormJetRep_norm_sq,add_sub_cancel_left]
    rw [hEq];exact hJi.sub hVi
  unfold profileNormalizedMajorant
  simp_rw [oneFormJetRep_norm_sq]
  rw [integral_const_mul]
  have hVC:Integrable (fun q=>‖radialTangentField Y q‖^2+covariantEnergy Y q) (sphereVolume n):=hVi.add hCi
  rw [integral_add hVC (hVi.const_mul (r⁻¹^2)),integral_add hVi hCi,integral_const_mul]
  have hSc:=mul_le_mul_of_nonneg_left hVal (by positivity : 0≤r⁻¹^2)
  have hR:U₀*σ*r^2≤U₀*σ:=by
    have hh:r^2≤1:=pow_le_one₀ hr.le hr1
    exact mul_le_of_le_one_right (by positivity) hh
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hVal.trans hR) hCov) hSc) (by positivity)).trans_eq ?_
  field_simp [hσ.ne',hr.ne'] <;> ring

end YauGap.Rotation
