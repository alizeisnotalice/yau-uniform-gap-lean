module
public import YauGap.Hodge.ActualProductTestWedgeChargeSelected

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit YauGap.Normalization
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal Classical
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Exact change from the weighted physical wall cost to the
unnormalized geometric wall integral. Restricting the source only
decreases the nonnegative bound. -/
theorem actualProduct_charge_raw_sum {I:Type*}[Fintype I] (μ:Measure V)(P:I→Set V)(g:I→V→ℝ)
    {κ W:ℝ}(hκ:0<κ)(hW:0≤W)
    (hg:∀i,0≤ᵐ[ENNReal.ofReal κ•μ] g i)
    (hInt:∀i,Integrable (g i) (ENNReal.ofReal κ•μ))
    (hSum:∑i,∫x,g i x∂ENNReal.ofReal κ•μ≤W):
    (∑i,∫⁻x,ENNReal.ofReal (g i x)∂μ.restrict (P i))≤ENNReal.ofReal (W/κ):=by
  let a:=ENNReal.ofReal κ
  have ha:a≠0:=ENNReal.ofReal_ne_zero_iff.mpr hκ
  have haf:a≠⊤:=ENNReal.ofReal_ne_top
  let B:=∑i,∫⁻x,ENNReal.ofReal (g i x)∂μ
  have hB:a*B≤ENNReal.ofReal W:=by
    calc
      _=∑i,∫⁻x,ENNReal.ofReal (g i x)∂a•μ:=by
        simp only[lintegral_smul_measure,smul_eq_mul,B,Finset.mul_sum]
      _=ENNReal.ofReal (∑i,∫x,g i x∂a•μ):=by
        rw[ENNReal.ofReal_sum_of_nonneg (fun i _=>integral_nonneg_of_ae (hg i))]
        exact sum_congr rfl fun i _=>(ofReal_integral_eq_lintegral_ofReal (hInt i) (hg i)).symm
      _≤_:=ENNReal.ofReal_le_ofReal hSum
  calc
    _≤B:=sum_le_sum fun i _=>lintegral_mono' (Measure.restrict_le_self (s:=P i) (μ:=μ)) le_rfl
    _=a⁻¹*(a*B):=by rw[←mul_assoc,ENNReal.inv_mul_cancel ha haf,one_mul]
    _≤a⁻¹*ENNReal.ofReal W:=mul_le_mul_right hB _
    _=_:=by rw[ENNReal.ofReal_div_of_pos hκ,div_eq_mul_inv,mul_comm]

/-- The two Schur aggregate inputs simultaneously follow from the
single real charge-plus-intrinsic-gradient cost. -/
theorem actualProduct_charge_raw_twice {I:Type*}[Fintype I] (M:Set V)(P:I→Set V)(g:I→V→ℝ)
    {κ W:ℝ}(hκ:0<κ)(hW:0≤W)
    (hInt:∀i,Integrable (fun x=>(|g i x|+‖intrinsicTraceGradient M (g i) x‖)^2) (ENNReal.ofReal κ•surfaceMeasure M))
    (hSum:∑i,∫x,(|g i x|+‖intrinsicTraceGradient M (g i) x‖)^2∂ENNReal.ofReal κ•surfaceMeasure M≤W):
    (∑i,∫⁻x,(ENNReal.ofReal (|g i x|+‖intrinsicTraceGradient M (g i) x‖))^2∂(surfaceMeasure M).restrict (P i))≤ENNReal.ofReal (W/κ)∧
    (∑i,∫⁻x,(ENNReal.ofReal |g i x|)^2∂(surfaceMeasure M).restrict (P i))≤ENNReal.ofReal (W/κ):=by
  have h:=actualProduct_charge_raw_sum (surfaceMeasure M) P
    (fun i x=>(|g i x|+‖intrinsicTraceGradient M (g i) x‖)^2) hκ hW
    (fun i=>ae_of_all _ fun x=>sq_nonneg _) hInt hSum
  constructor
  · simp_rw[←ENNReal.ofReal_pow (by positivity : 0≤|g _ _|+‖intrinsicTraceGradient M (g _) _‖)]
    exact h
  · refine le_trans (sum_le_sum fun i _=>lintegral_mono fun x=>?_) h
    exact (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (norm_nonneg _))) 2).trans_eq
      (ENNReal.ofReal_pow (by positivity) 2).symm

end YauGap.Hodge
