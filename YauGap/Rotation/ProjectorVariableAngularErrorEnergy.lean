module
public import YauGap.Rotation.ProjectorVariableAngularErrorBand

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation YauGap.Spectral
namespace YauGap.Rotation
set_option maxHeartbeats 3000000
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "W" => Measure.real (roundVolume n) univ
variable {M:ℕ → Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:2 ≤ n}

theorem projectorAngular_error_energy (T:ActualSelectedSamplingFrame P hn)
    (i:ℕ)(j:ℤ)(hj:j ∈ T.F.I i):
    let Q:=P.filtered (show 0<n by omega)
    let Err:S → V:=fun q=>angularIncrementSelectedErr T i j (fun _=>1) q
    let D:=angularActualSupport T i j
    MemLp Err 2 (sphericalSurfaceMeasure (Q.M i)) ∧
    (∀ᵐ q:S∂sphericalSurfaceMeasure (Q.M i),(q:V) ∉ D → Err q=0) ∧
    (∫q:S,‖Err q‖^2∂sphericalSurfaceMeasure (Q.M i)) ≤ 
      W⁻¹*(Q.κ i*(16*(∫q in D,‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂Q.area i))) := by
  let Q:=P.filtered (show 0<n by omega)
  let Err:S → V:=fun q=>angularIncrementSelectedErr T i j (fun _=>1) q
  let D:=angularActualSupport T i j
  let m:=sphericalSurfaceMeasure (Q.M i)
  let a(q:V):ℝ:=T.F.A i j q*(0-1/max (1/4:ℝ) (Q.f i q))
  let h(q:V):V:=a q•surfaceGradient (Q.M i) (Q.f i) q
  have hW:0<W:=roundVolume_mass_pos n
  have hκ:0<Q.κ i:=P.hκ i
  obtain ⟨A⟩:=exists_angularIncrementGraph T hj (fun _=>1) contDiff_const (L:=0) (LipschitzWith.const _) (fun _=>by norm_num)
  have hErr:MemLp Err 2 m:=(A.lead_err_memLp contDiff_const).2
  have hE(q:S):Err q=Q.κ i•h q:=by simp [Err,angularIncrementSelectedErr,h,a,Q]
  have hZero(q:V)(hq:q ∈ Q.M i)(ho:q ∉ D):a q=0:=by
    have hz:T.F.Aroot i j q=0:=by by_contra hnz;exact ho ⟨hq,hnz⟩
    simp [a,ActualSpatialCutoffFamily.A,hz]
  have hSupp:∀ᵐ q:S∂m,(q:V) ∉ D → Err q=0:=by
    filter_upwards [sphericalSurfaceMeasure_ae (Q.hM i)] with q hq ho
    rw [hE]
    change Q.κ i•(a q•surfaceGradient (Q.M i) (Q.f i) q)=0
    rw [hZero q hq ho,zero_smul,smul_zero]
  have ha q:|a q| ≤ 4:=by
    have hr:= (angularActual_range T i j q).1
    have hp:0<max (1/4:ℝ) (Q.f i q):=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hb : 1/max (1/4:ℝ) (Q.f i q) ≤ 4:=(div_le_iff₀ hp).mpr (by linarith [le_max_left (1/4:ℝ) (Q.f i q)])
    dsimp only [a]
    rw [abs_mul,abs_of_nonneg hr.1,zero_sub,abs_neg,abs_of_nonneg (by positivity :0 ≤ 1/max (1/4:ℝ) (Q.f i q))]
    exact (mul_le_mul hr.2 hb (by positivity) (by norm_num)).trans_eq (one_mul _)
  have ham:Measurable a:=((angularActual_measurable T i j).2.2.1).mul
    (measurable_const.sub (measurable_const.div (measurable_const.max (Q.hf i).continuous.measurable)))
  have hdm:MemLp (surfaceGradient (Q.M i) (Q.f i)) 2 (surfaceMeasure (Q.M i)):=
    memLp_surfaceGradient (Q.hM i) ((Q.hf i).of_le (by simp))
  have hh:MemLp h 2 (surfaceMeasure (Q.M i)):=
    (memLp_top_of_bound ham.aestronglyMeasurable 4 (ae_of_all _ fun q=>by rw [Real.norm_eq_abs];exact ha q)).smul hdm
  have hH:MemLp h 2 (Q.area i):=hh.smul_measure ENNReal.ofReal_ne_top
  have hD:MeasurableSet D:=(angularActual_measurable T i j).1
  have hμ:∀ᵐ q∂Q.area i,q ∈ Q.M i:=Measure.ae_smul_measure (ae_restrict_mem (μ:=μHE[n]) (Q.hM i).1.measurableSet) _
  have hB:(∫q,‖h q‖^2∂Q.area i) ≤ 16*(∫q in D,‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂Q.area i):=by
    rw [←integral_const_mul,←integral_indicator hD]
    refine integral_mono_ae (hH.integrable_norm_pow (by decide))
      (((hdm.smul_measure ENNReal.ofReal_ne_top).integrable_norm_pow (by decide)).const_mul _ |>.indicator hD) ?_
    filter_upwards [hμ] with q hq
    by_cases hqD:q ∈ D
    · rw [indicator_of_mem hqD]
      change ‖a q•surfaceGradient (Q.M i) (Q.f i) q‖^2 ≤ 16*‖surfaceGradient (Q.M i) (Q.f i) q‖^2
      rw [norm_smul,Real.norm_eq_abs,mul_pow]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) (ha q) 2).trans_eq (by norm_num)) (sq_nonneg _)
    · rw [indicator_of_notMem hqD]
      change ‖a q•surfaceGradient (Q.M i) (Q.f i) q‖^2 ≤ 0
      rw [hZero q hq hqD,zero_smul,norm_zero,zero_pow (by decide)]
  refine ⟨hErr,hSupp,?_⟩
  have hEq:(∫q:S,‖Err q‖^2∂m)=∫q:S,Q.κ i*(Q.κ i*‖h q‖^2)∂m:=by
    apply integral_congr_ae (ae_of_all _ fun q=>?_)
    rw [hE,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  rw [hEq]
  have hM:=increment_selected_normalized_surface_integral P hn i (fun q=>Q.κ i*‖h q‖^2)
    ((hh.aestronglyMeasurable.norm.pow 2).const_mul (Q.κ i))
  change (∫q:S,Q.κ i*(Q.κ i*‖h q‖^2)∂m)=W⁻¹*(∫q,Q.κ i*‖h q‖^2∂Q.area i) at hM
  rw [hM,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hκ.le) (inv_nonneg.mpr hW.le)

end YauGap.Rotation
