module
public import YauGap.Rotation.IncrementSelectedDsplit
public import YauGap.Rotation.IncrementSelectedPhysicalNormalizedBudget

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling YauGap.Normalization YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
namespace YauGap.Rotation
variable {n:ℕ}{Ms:ℕ→Set (E (n+2))}{hMs:∀i,Hypersurface (Ms i)} {P:SelectedPhysicalData Ms hMs}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 1800000

theorem increment_selected_area_integral (P:SelectedPhysicalData Ms hMs)(hn:2≤n)(i:ℕ)(f:V→ℝ):
    (∫q,f q∂(P.filtered (lt_of_lt_of_le (by decide : 0<2) hn)).area i)=
    (P.filtered (lt_of_lt_of_le (by decide : 0<2) hn)).κ i*(∫q,f q∂surfaceMeasure ((P.filtered (lt_of_lt_of_le (by decide : 0<2) hn)).M i)):=by
  let Q:=P.filtered (lt_of_lt_of_le (by decide : 0<2) hn)
  change (∫q,f q∂(ENNReal.ofReal (Q.κ i) • surfaceMeasure (Q.M i)))=_
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (Q.hκ i)]

theorem increment_selected_normalized_surface_integral
    (P:SelectedPhysicalData Ms hMs)(hn:2≤n)(i:ℕ)(f:V→ℝ)
    (hf:AEStronglyMeasurable f (surfaceMeasure ((P.filtered (lt_of_lt_of_le (by decide : 0<2) hn)).M i))):
    let Q:=P.filtered (lt_of_lt_of_le (by decide : 0<2) hn)
    (∫q:S,Q.κ i*f q∂sphericalSurfaceMeasure (Q.M i))=
      W⁻¹*(∫q,f q∂Q.area i):=by
  dsimp only
  let Q:=P.filtered (lt_of_lt_of_le (by decide : 0<2) hn)
  rw [integral_sphericalSurfaceMeasure_ae (Q.hM i) (fun q:V=>Q.κ i*f q) (hf.const_mul _),
    integral_const_mul,increment_selected_area_integral P hn i f]

/-- Exact graph source norm in the original weighted area, with precisely
one κ factor (cancelled by the physical growth). -/
theorem SelectedIncrementGraph.source_norm_sq {T:ActualSelectedSamplingFrame P hn}{i:ℕ}{j:ℤ}{Φ:ℝ→ℝ}
    (A:SelectedIncrementGraph T i j Φ):
    let Q:=P.filtered (lt_of_lt_of_le (by decide : 0<2) hn)
    ‖A.Bg.val.fst‖^2=Q.κ i*(∫q,(T.F.chi i j q*Φ (Q.f i q))^2∂Q.area i):=by
  dsimp only
  let Q:=P.filtered (lt_of_lt_of_le (by decide : 0<2) hn)
  rw [←incrementVolume_Lp_norm_sq A.Bg.val.fst]
  have he:(∫q,‖A.Bg.val.fst q‖^2∂surfaceMeasure (Q.M i))=
      ∫q,(Q.κ i)^2*(T.F.chi i j q*Φ (Q.f i q))^2∂surfaceMeasure (Q.M i):=
    integral_congr_ae (A.Bg_value.mono fun q hq=>by
      change ‖A.Bg.val.fst q‖^2=(Q.κ i)^2*(T.F.chi i j q*Φ (Q.f i q))^2
      rw [hq,Real.norm_eq_abs,sq_abs]
      unfold incrementSelectedGValue
      ring)
  rw [he,integral_const_mul,increment_selected_area_integral P hn i]
  ring

theorem increment_selected_unweighted_growth
    (P:SelectedPhysicalData Ms hMs)(hn:2≤n)(i:ℕ){q:V}{s A:ℝ}(hA:0≤A)
    (h:(P.filtered (lt_of_lt_of_le (by decide : 0<2) hn)).area i (ball q s)≤ENNReal.ofReal A):
    surfaceMeasure ((P.filtered (lt_of_lt_of_le (by decide : 0<2) hn)).M i) (ball q s)≤
      ENNReal.ofReal (A/(P.filtered (lt_of_lt_of_le (by decide : 0<2) hn)).κ i):=by
  let Q:=P.filtered (lt_of_lt_of_le (by decide : 0<2) hn)
  have hκ:0<Q.κ i:=P.hκ i
  haveI:IsFiniteMeasure (surfaceMeasure (Q.M i)):=surfaceMeasure_finite (Q.hM i).1 (Q.hM i).2.2.2.1
  have h0:surfaceMeasure (Q.M i) (ball q s)≠⊤:=measure_ne_top _ _
  have h1:ENNReal.ofReal (Q.κ i)*surfaceMeasure (Q.M i) (ball q s)≤ENNReal.ofReal A:=h
  have h2:=ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hκ.le,ENNReal.toReal_ofReal hA] at h2
  have h3:(surfaceMeasure (Q.M i) (ball q s)).toReal≤A/Q.κ i:=by
    exact (le_div_iff₀ hκ).mpr (by rwa [mul_comm])
  exact (by rw [←ENNReal.ofReal_toReal h0];exact ENNReal.ofReal_le_ofReal h3)

/-- Actual normalized source leading energy equals κ_i/W times the
physical weighted leading derivative integral. -/
theorem SelectedIncrementGraph.lead_norm_sq {T:ActualSelectedSamplingFrame P hn}{i:ℕ}{j:ℤ}{Φ:ℝ→ℝ}
    (A:SelectedIncrementGraph T i j Φ)(hΦ:ContDiff ℝ ∞ Φ)(d:ℝ):
    let Q:=P.filtered (lt_of_lt_of_le (by decide : 0<2) hn)
    let m:=sphericalSurfaceMeasure (Q.M i)
    let mP:=m.restrict (Subtype.val ⁻¹' incrementSelectedWall T d i j)
    (∫q:S,‖incrementSelectedLead T i j Φ q‖^2∂mP)=
      W⁻¹*(Q.κ i*(∫q,‖Φ (Q.f i q)•intrinsicTraceGradient (Q.M i) (T.F.chi i j) q‖^2∂Q.area i)):=by
  dsimp only
  let Q:=P.filtered (lt_of_lt_of_le (by decide : 0<2) hn)
  let m:=sphericalSurfaceMeasure (Q.M i)
  let Wall:=incrementSelectedWall T d i j
  have hWall:MeasurableSet Wall:=(Q.hM i).1.measurableSet.inter isClosed_cthickening.measurableSet
  have hS:∀ᵐ q:S∂m,(q:V)∉Wall→‖incrementSelectedLead T i j Φ q‖^2=0:=
    (A.lead_support (d:=d)).mono fun x hx hOff=>by rw [(hx hOff).1,norm_zero,zero_pow (by norm_num)]
  rw [←increment_integral_restrict_of_ae_support (hWall.preimage measurable_subtypeVal) hS]
  let h(q:V):V:=Φ (Q.f i q)•intrinsicTraceGradient (Q.M i) (T.F.chi i j) q
  have hm:Measurable h:=((hΦ.continuous.comp (Q.hf i).continuous).measurable).smul
    (intrinsicTraceGradient_measurable (Q.hM i) _)
  have hEq:(∫q:S,‖incrementSelectedLead T i j Φ q‖^2∂m)=
      ∫q:S,(Q.κ i)^2*‖h q‖^2∂m:=by
    apply integral_congr_ae (ae_of_all _ fun q=>?_ )
    change ‖Q.κ i•h q‖^2=(Q.κ i)^2*‖h q‖^2
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [hEq,integral_sphericalSurfaceMeasure (Q.hM i) (fun q=>Q.κ i ^2 *‖h q‖^2) (measurable_const.mul (hm.norm.pow_const 2)),
    integral_const_mul,increment_selected_area_integral P hn i]
  ring

/-- Exact physical error transfer: the scaled H1 error pair under m is
one W⁻¹ times the original physical area pairing, not κ_i times it. -/
theorem increment_selected_error_pair (T:ActualSelectedSamplingFrame P hn)
    (i:ℕ)(j:ℤ)(Φ:ℝ→ℝ)(hΦ:ContDiff ℝ ∞ Φ)
    (Y:V→V)(hY:ContinuousOn Y ((P.filtered (lt_of_lt_of_le (by decide : 0<2) hn)).M i)):
    let Q:=P.filtered (lt_of_lt_of_le (by decide : 0<2) hn)
    let f:=Q.f i
    let Err(q:V):= (T.F.chi i j q*(deriv Φ (f q)-Φ (f q)/max (1/4:ℝ) (f q)))•surfaceGradient (Q.M i) f q
    (∫q:S,⟪incrementSelectedErr T i j Φ q,Y q⟫_ℝ∂sphericalSurfaceMeasure (Q.M i))=
      W⁻¹*(∫q,⟪Err q,Y q⟫_ℝ∂Q.area i):=by
  dsimp only
  let Q:=P.filtered (lt_of_lt_of_le (by decide : 0<2) hn)
  let f:=Q.f i
  let Err(q:V):= (T.F.chi i j q*(deriv Φ (f q)-Φ (f q)/max (1/4:ℝ) (f q)))•surfaceGradient (Q.M i) f q
  have hcoeff:Measurable (fun q:V=>T.F.chi i j q*(deriv Φ (f q)-Φ (f q)/max (1/4:ℝ) (f q))):=
    (T.F.chi_measurable i j T.Lcpos).mul
      (((hΦ.continuous_deriv (by simp)).comp (Q.hf i).continuous |>.measurable).sub
        ((hΦ.continuous.comp (Q.hf i).continuous).measurable.div (measurable_const.max (Q.hf i).continuous.measurable)))
  have hErr:AEStronglyMeasurable Err (surfaceMeasure (Q.M i)):=hcoeff.aestronglyMeasurable.smul
    (memLp_surfaceGradient (Q.hM i) ((Q.hf i).of_le (by simp))).aestronglyMeasurable
  have hy:AEStronglyMeasurable Y (surfaceMeasure (Q.M i)):=hY.aestronglyMeasurable (Q.hM i).1.measurableSet
  have he:(∫q:S,⟪incrementSelectedErr T i j Φ q,Y q⟫_ℝ∂sphericalSurfaceMeasure (Q.M i))=
      ∫q:S,Q.κ i*⟪Err q,Y q⟫_ℝ∂sphericalSurfaceMeasure (Q.M i):=by
    apply integral_congr_ae (ae_of_all _ fun q=>?_)
    change ⟪Q.κ i•Err q,Y q⟫_ℝ=_
    rw [real_inner_smul_left]
  rw [he,increment_selected_normalized_surface_integral P hn i _ (hErr.inner hy)]

end YauGap.Rotation
