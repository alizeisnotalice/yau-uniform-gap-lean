module

public import YauGap.Limit.SupportedCutoffMass
public import YauGap.Limit.LowRegionRetain

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent YauGap.Normal

variable {n:ℕ}{M:Set (E (n+2))}{c:Round n→Bool}

/-- The actual full Markov normal resolvent of g contracts intrinsic H¹
by Reilly's nonnegative cross form, and its actual harmonic chamber
extension satisfies the quantitative scaled Hessian bound. -/
theorem actual_resolvent_H1_reilly (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {g z:E (n+2)→ℝ}(hg:ContDiff ℝ ∞ g)(hz:ContDiff ℝ ∞ z)
    (A:ActualChamberExtension hM hc z hz){κ σ α:ℝ}(hκ:0<κ)(hσ:0<σ)(hα:0<α)
    (hP:surfaceL2 hM z hz.continuous=fullP hM (α*σ/κ) (surfaceL2 hM g hg.continuous)):
    ‖surfaceL2 hM z hz.continuous‖≤‖surfaceL2 hM g hg.continuous‖ ∧
    ‖surfaceGradientL2 hM z (hz.of_le (by simp))‖^2≤‖surfaceGradientL2 hM g (hg.of_le (by simp))‖^2 ∧
    σ*(∫q,glueSphereRegions M c (sphereHessianSquared∘radialExtension∘A.chambers) q
      ∂sphereVolume n)≤2*κ/α*‖surfaceGradientL2 hM g (hg.of_le (by simp))‖^2:=by
  let s:=α*σ/κ
  have hs:0<s:=by dsimp[s];positivity
  let G:=surfaceL2 hM g hg.continuous
  let Z:=surfaceL2 hM z hz.continuous
  have hZP:Z=fullP hM s G:=hP
  let d:=fun x=>g x-z x
  have hd:ContDiff ℝ ∞ d:=hg.sub hz
  let D:=surfaceL2 hM d hd.continuous
  have hD:D=G-Z:=surfaceL2_sub hM hg.continuous hz.continuous
  have hR:D=fullR hM s G:=by
    rw[hD,hZP]
    apply sub_eq_of_eq_add
    exact (full_split hM s G).symm.trans (add_comm _ _)
  let b:=fun x=>s⁻¹*d x
  have hb:ContDiff ℝ ∞ b:=contDiff_const.mul hd
  have hB:surfaceL2 hM b hb.continuous=fullFlux hM s G:=by
    rw[surfaceL2_mul hM hd.continuous]
    change s⁻¹ • D=_
    rw[hR]
    change s⁻¹ • (s • fullFlux hM s G)=_
    exact inv_smul_smul₀ hs.ne' _
  have hPair:Normal.IsNormalPair hM Z (surfaceL2 hM b hb.continuous):=by
    rw[hZP,hB]
    exact fullP_graph hM hs G
  have hCharge:=eqOn_sphereTraceCharge_of_normalPair hM hc hz hb A.smooth A.rep hPair
  obtain ⟨B,hb',hCh,hPair',_,_,hReilly,hPos⟩:=
    normalPair_reilly_of_ae_valueSlot hM hc hz A.smooth A.rep
  have hEq:surfaceL2 hM B hb'.continuous=surfaceL2 hM b hb.continuous:=by
    apply surfaceL2_congr hM hb'.continuous hb.continuous
    filter_upwards[ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet] with x hx
    exact (hCh hx).trans (hCharge hx).symm
  rw[thresholdForm_congr_right_surfaceL2 hM hz hb' hb hEq,
    thresholdForm_mul_right hM (hz.of_le (by simp)) (hd.of_le (by simp))] at hReilly hPos
  have hT:0≤thresholdForm M z d:=nonneg_of_mul_nonneg_right hPos (inv_pos.mpr hs)
  have hCross:0≤surfaceInner M z d:=by
    rw[←inner_surfaceL2 hM hz.continuous hd.continuous]
    change 0≤⟪Z,D⟫_ℝ
    rw[hZP,hR]
    exact full_cross hM hs G
  let U:=surfaceGradientL2 hM z (hz.of_le (by simp))
  let V:=surfaceGradientL2 hM d (hd.of_le (by simp))
  let H:=surfaceGradientL2 hM g (hg.of_le (by simp))
  have hUV:V=H-U:=surfaceGradientL2_sub hM (hg.of_le (by simp)) (hz.of_le (by simp))
  have hGrad:0≤⟪U,V⟫_ℝ:=by
    rw[inner_surfaceGradientL2 hM (hz.of_le (by simp)) (hd.of_le (by simp))]
    unfold thresholdForm at hT
    linarith[mul_nonneg (show 0≤(n:ℝ)/2 by positivity) hCross]
  have hSum:U+V=H:=by rw[hUV];abel
  have hNorm:‖U‖^2+‖V‖^2≤‖H‖^2:=by
    rw[←hSum,norm_add_sq_real]
    linarith
  have hU:‖U‖^2≤‖H‖^2:=(le_add_of_nonneg_right (sq_nonneg _)).trans hNorm
  have hV:‖V‖^2≤‖H‖^2:=(le_add_of_nonneg_left (sq_nonneg _)).trans hNorm
  have hUL:‖U‖≤‖H‖:=le_of_sq_le_sq hU (norm_nonneg _)
  have hVL:‖V‖≤‖H‖:=le_of_sq_le_sq hV (norm_nonneg _)
  have hTbd:thresholdForm M z d≤‖H‖^2:=by
    unfold thresholdForm
    rw[←inner_surfaceGradientL2 hM (hz.of_le (by simp)) (hd.of_le (by simp))]
    change ⟪U,V⟫_ℝ-(n:ℝ)/2*surfaceInner M z d≤_
    have hCS:⟪U,V⟫_ℝ≤‖H‖^2:=(real_inner_le_norm _ _).trans
      (by rw[pow_two];exact mul_le_mul hUL hVL (norm_nonneg _) (norm_nonneg _))
    linarith[mul_nonneg (show 0≤(n:ℝ)/2 by positivity) hCross]
  refine ⟨by rw[hP];exact fullP_contract hM hs G,hU,?_⟩
  rw[hReilly]
  have hScale:σ*(2*(s⁻¹*thresholdForm M z d))=2*κ/α*thresholdForm M z d:=by
    dsimp[s]
    field_simp[hκ.ne',hσ.ne',hα.ne']
  rw[hScale]
  exact mul_le_mul_of_nonneg_left hTbd (by positivity)

end YauGap.Limit
