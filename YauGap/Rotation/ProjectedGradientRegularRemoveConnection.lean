module
public import YauGap.Rotation.ProjectedGradientRegularLiteralPatch
public import YauGap.Sampling.LocalRadialCancellationFirstOrder

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation
open Geometry Harmonic Hodge Separation Sampling Limit

variable {X:Type*}[PseudoMetricSpace X][SecondCountableTopology X][MeasurableSpace X][BorelSpace X]

theorem projectedRegular_volume_row (ν:Measure X) (n:ℕ) {r V:ℝ} (hr:0<r) (hV:0≤V)
    (hVol:∀x s,0<s→s≤r→ν (ball x s)≤ENNReal.ofReal (V*s^(n+1))) (w:X) :
    (∫⁻ z,rootWedgeMetricTruncated n r w z∂ν)≤ENNReal.ofReal (V*(2:ℝ)^(n+1)*r) := by
  rw [←show (fun z=>localInversePower (n:ℝ) (r/2) w z)=(fun z=>rootWedgeMetricTruncated n r w z)
    from funext (fun z=>projectedRegular_kernel_eq n w z)]
  have h:=localInversePower_firstOrder_bound ν (n+1) (by omega) w hV (show 0<r/2 by positivity)
    (fun s hs hs'=>hVol w s hs (by linarith))
  rw [Nat.cast_add_one,add_sub_cancel_right] at h
  exact h.trans_eq (by congr 1;ring)

theorem projectedRegular_six_remove_bounded (μ ν:Measure X)[SFinite ν]
    (n:ℕ) (r:ℝ) (g F H:X→ℝ≥0∞) (e L R:ℝ≥0∞) (A:X→X→ℝ≥0∞)
    (hH:Measurable H) (hFH:∀ᵐ z∂ν,F z≤H z+L)
    (hRow:∀w,(∫⁻ z,rootWedgeMetricTruncated n r w z∂ν)≤R) (y x:X) :
    (∑ i:Fin 6,projectedRegular_six μ ν n r g F e A i y x)≤
    (∑ i:Fin 6,projectedRegular_six μ ν n r g H (e+2*L*R) A i y x) := by
  let K:=rootWedgeMetricTruncated (X:=X) n r
  have hB(w:X):(∫⁻ z,K w z*F z∂ν)≤(∫⁻ z,K w z*H z∂ν)+L*R := by
    have hK:Measurable (K w):=(projectedRegular_truncated_measurable (X:=X) n r).comp
      (measurable_const.prodMk measurable_id)
    calc
      _≤∫⁻ z,K w z*(H z+L)∂ν:=by
        apply lintegral_mono_ae
        filter_upwards [hFH] with z hz
        exact mul_le_mul_right hz _
      _=(∫⁻ z,K w z*H z∂ν)+L*(∫⁻ z,K w z∂ν):=by
        simp_rw [mul_add,mul_comm _ L]
        have hKH:Measurable (fun z=>K w z*H z):=hK.mul hH
        rw [lintegral_add_left hKH,lintegral_const_mul _ hK]
      _≤_:=add_le_add le_rfl (mul_le_mul_right (hRow w) _)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ_zero_eq_one,add_zero]
  let By:=∫⁻ z,K y z*H z∂ν
  let Bx:=∫⁻ z,K x z*H z∂ν
  let Jy:=∫⁻ z,K y z*A y z∂μ
  let Jx:=∫⁻ z,K x z*A y z∂μ
  change g y+(e+((∫⁻ z,K y z*F z∂ν)+((∫⁻ z,K x z*F z∂ν)+(Jy+Jx))))≤
    g y+((e+2*L*R)+(By+(Bx+(Jy+Jx))))
  calc
    _≤g y+(e+((By+L*R)+((Bx+L*R)+(Jy+Jx)))):=by gcongr;exact hB y;exact hB x
    _=_:=by ring

variable {n:ℕ}
local notation "V" => E (n+2)

def projectedRegular_hessianSize (M:Set V) (c:Round n→Bool) (f:Bool→V→ℝ) : V→ℝ :=
  glueSphereRegions M c (fun s z=>Real.sqrt (tensorNormSquared (covariantDerivative (gradient (f s)) z)))

theorem projectedRegular_bulkSize_split (M:Set V) (c:Round n→Bool) (f:Bool→V→ℝ) (z:V) :
    projectedRegular_bulkSize M c f z=projectedRegular_hessianSize M c f z+
      ‖projectedRegular_vectorField M c f z‖ := by
  by_cases hz:z∈region M c false <;> simp [projectedRegular_bulkSize,projectedRegular_hessianSize,
    projectedRegular_vectorField,glueSphereRegions,hz]

theorem projectedRegular_hessianSize_nonneg (M:Set V) (c:Round n→Bool) (f:Bool→V→ℝ) (z:V):
    0≤projectedRegular_hessianSize M c f z := by
  by_cases hz:z∈region M c false <;> simp [projectedRegular_hessianSize,glueSphereRegions,hz,Real.sqrt_nonneg]

/-- A measurable Hessian-only representative, using the pointwise
identification of the actual bulk gradient away from the interface.
There is no additional global gradient-energy hypothesis. -/
theorem projectedRegular_exists_hessian_rep {M:Set V} {c:Round n→Bool}
    (hM:Hypersurface M) (hc:GlobalSides (wall M) c) (f:Bool→V→ℝ) (hf:∀s,ContDiff ℝ ∞ (f s))
    (ψ:V→ℝ) (hRep:EqOn ψ (glueSphereRegions M c f) (unitSphere n))
    (F:V→ℝ≥0∞) (hF:Measurable F)
    (hFE:∀z∈unitSphere n\M,F z=ENNReal.ofReal (projectedRegular_bulkSize M c f z)) :
    ∃ H:V→ℝ≥0∞,Measurable H ∧
      (∀z∈unitSphere n\M,H z=ENNReal.ofReal (projectedRegular_hessianSize M c f z)) := by
  let G:V→ℝ≥0∞:=fun z=>ENNReal.ofReal ‖gradient (radialExtension ψ) z‖
  have hG:Measurable G:=
    ((InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.continuous.measurable.comp (measurable_fderiv ℝ _)).norm.ennreal_ofReal
  let H:=fun z=>F z-G z
  refine ⟨H,hF.sub hG,?_⟩
  intro z hz
  have hE:gradient (radialExtension ψ) z=projectedRegular_vectorField M c f z:=
    projectedRegular_radialGradient_eq hM hc hf ψ hRep hz
  unfold H G
  rw [hFE z hz,projectedRegular_bulkSize_split,ENNReal.ofReal_add (projectedRegular_hessianSize_nonneg M c f z) (norm_nonneg _),hE]
  exact ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top

end YauGap.Rotation
