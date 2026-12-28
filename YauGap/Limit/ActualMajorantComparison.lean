module
public import YauGap.Limit.ActualMajorantPowers

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:Set (E (n+2))}

theorem physicalFilter_trace_abs_bound (hM:Hypersurface M)(hn:0<n){t:ℝ}(ht:0<t)
    (h K:SmoothPhysicalTrace n)(hK:∀q∈M,|h.value q|≤K.value q)
    {l u p a b:ℕ}(ha:l≤a)(hu:a+b≤u):
    ∀q∈M,|(physicalFilter hM hn ht p a b h).value q|≤
      (4:ℝ)^p*(2:ℝ)^b*(positivePowerSum hM hn ht K l u).value q:=by
  let A:=physicalFilter hM hn ht p a b h
  let H:=positivePowerSum hM hn ht K l u
  have hAE:=power_residual_abs_domination hM hn ht h K hK l u b a ha hu
  let U:=(fullP hM t)^[a] ((fullR hM t)^[b] (h.vec hM))
  apply continuous_surface_le_of_ae hM A.smooth.continuous.abs
    (continuous_const.mul H.smooth.continuous)
  have he: A.vec hM = (4:ℝ)^p • U:=physicalFilter_vec hM hn ht p a b h
  filter_upwards[hAE,surfaceL2_ae hM A.value A.smooth.continuous,
    Lp.coeFn_smul ((4:ℝ)^p) U] with q hq hA hU
  change |U q|≤(2:ℝ)^b*H.value q at hq
  change A.vec hM q=A.value q at hA
  change |A.value q|≤(4:ℝ)^p*(2:ℝ)^b*H.value q
  rw[←hA,he,hU,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(4:ℝ)^p)]
  exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq (by ring)

/-- The same positive H bounds the canonical chamber representative
of every original filter polynomial, including w and V. -/
theorem physicalFilter_extension_abs_bound (hM:Hypersurface M)(hn:0<n){t:ℝ}(ht:0<t)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c)
    (h K:SmoothPhysicalTrace n)(hK:∀q∈M,|h.value q|≤K.value q)
    {l u p a b:ℕ}(ha:l≤a)(hu:a+b≤u)
    (A:ActualChamberExtension hM hc (physicalFilter hM hn ht p a b h).value
      (physicalFilter hM hn ht p a b h).smooth)
    (H:ActualChamberExtension hM hc (positivePowerSum hM hn ht K l u).value
      (positivePowerSum hM hn ht K l u).smooth):
    ∀q∈unitSphere n,|A.value q|≤(4:ℝ)^p*(2:ℝ)^b*H.value q:=by
  intro q hq
  have h:=A.abs_le_of_trace (H.scale ((4:ℝ)^p*(2:ℝ)^b))
    (physicalFilter_trace_abs_bound hM hn ht h K hK ha hu) q hq
  rwa[ActualChamberExtension.value_scale] at h

/-- Uniform original coefficient bound for all five literal filters.
The constants depend only on n, not on h, σ/κ, or the hypersurface. -/
theorem five_physicalFilters_trace_majorant (hM:Hypersurface M)(hn:0<n){t:ℝ}(ht:0<t)
    (h K:SmoothPhysicalTrace n)(hK:∀q∈M,|h.value q|≤K.value q):
    let H:=positivePowerSum hM hn ht K (n+6) (2*(n+8))
    let C:=(4:ℝ)^(n+8)*(2:ℝ)^(n+10)
    ∀q∈M, 0≤H.value q ∧
      |(filterK hM hn ht h).value q|≤C*H.value q∧
      |(filterJ hM hn ht h).value q|≤C*H.value q∧
      |(filterF hM hn ht h).value q|≤C*H.value q∧
      |(filterXF hM hn ht h).value q|≤C*H.value q∧
      |(filterXXF hM hn ht h).value q|≤C*H.value q:=by
  intro H C q hq
  have hH:0≤H.value q:=positivePowerSum_nonneg hM hn ht K
    (fun q hq=>(abs_nonneg _).trans (hK q hq)) _ _ q hq
  have hb (a b:ℕ)(ha:n+6≤a)(hu:a+b≤2*(n+8))(hb:b≤n+10):
      |(physicalFilter hM hn ht (n+8) a b h).value q|≤C*H.value q:=by
    apply (physicalFilter_trace_abs_bound hM hn ht h K hK ha hu q hq).trans
    apply mul_le_mul_of_nonneg_right _ hH
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) hb) (by positivity)
  exact ⟨hH,hb _ _ (by omega) (by omega) (by omega),hb _ _ (by omega) (by omega) (by omega),
    hb _ _ (by omega) (by omega) (by omega),hb _ _ (by omega) (by omega) (by omega),
    hb _ _ (by omega) (by omega) (by omega)⟩

end YauGap.Limit
