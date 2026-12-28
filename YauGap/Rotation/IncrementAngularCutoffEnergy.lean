module
public import YauGap.Rotation.IncrementAngularCutoffMass
public import YauGap.Rotation.IncrementAngularArootMultiplier

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric Finset
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {M:ℕ→Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)}
variable {P:SelectedPhysicalData (n:=n) M hM} {hn:2≤n}

def angularActualSupport (T:ActualSelectedSamplingFrame P hn)(i:ℕ)(j:ℤ):Set V:=
  (P.filtered (show 0<n by omega)).M i ∩ support (T.F.Aroot i j)

def angularActualErr (T:ActualSelectedSamplingFrame P hn)(i:ℕ)(j:ℤ)(x:V):ℝ:=
  2*‖intrinsicTraceGradient ((P.filtered (show 0<n by omega)).M i) (T.F.Aroot i j) x‖

theorem angularActual_range (T:ActualSelectedSamplingFrame P hn)(i:ℕ)(j:ℤ)(x:V):
    (0≤T.F.A i j x∧T.F.A i j x≤1)∧0≤angularActualErr T i j x := by
  refine ⟨⟨sq_nonneg _,?_⟩,by unfold angularActualErr;positivity⟩
  unfold ActualSpatialCutoffFamily.A
  simpa using pow_le_pow_left₀ (T.F.Aroot_range i j x).1 (T.F.Aroot_range i j x).2 2

theorem angularActual_measurable (T:ActualSelectedSamplingFrame P hn)(i:ℕ)(j:ℤ):
    MeasurableSet (angularActualSupport T i j)∧
    angularActualSupport T i j⊆(P.filtered (show 0<n by omega)).M i∧
    Measurable (T.F.A i j)∧Measurable (angularActualErr T i j):=by
  let Q:=P.filtered (show 0<n by omega)
  have hA:=T.F.Aroot_measurable_actual i j T.Lcpos
  refine ⟨(Q.hM i).1.measurableSet.inter (measurableSet_eq_fun hA measurable_const).compl,inter_subset_left, hA.pow_const 2,?_⟩
  unfold angularActualErr
  exact measurable_const.mul (intrinsicTraceGradient_measurable (Q.hM i) _).norm

theorem angularActual_energy (T:ActualSelectedSamplingFrame P hn):
    ∃C:ℝ,0<C∧∀ᶠ i in atTop,
      let Q:=P.filtered (show 0<n by omega)
      let μ:=Q.area i
      let D:=Q.M i
      (∀j∈T.F.I i,Integrable (fun x=>‖T.F.A i j x‖^2) μ∧
        Integrable (fun x=>‖intrinsicTraceGradient D (T.F.A i j) x‖^2) μ∧
        Integrable (fun x=>(angularActualErr T i j x)^2) μ∧
        (∀ᵐ x∂surfaceMeasure D,x∉angularActualSupport T i j→T.F.A i j x=0∧
          intrinsicTraceGradient D (T.F.A i j) x=0)∧
        (∀ᵐ x∂surfaceMeasure D,‖intrinsicTraceGradient D (T.F.A i j) x‖≤
          Real.sqrt (T.F.A i j x)*angularActualErr T i j x)∧
        (∫⁻x,ENNReal.ofReal (angularActualErr T i j x)^2∂μ)=
          ENNReal.ofReal (∫x,(angularActualErr T i j x)^2∂μ))∧
      (∑j∈T.F.I i,((∫x,‖T.F.A i j x‖^2∂μ)+(∫x,‖intrinsicTraceGradient D (T.F.A i j) x‖^2∂μ)))+
      ∑j∈T.F.I i,∫x,(angularActualErr T i j x)^2∂μ ≤ C := by
  let H:=projectorVariable_frameContact T
  obtain ⟨C₀,hC₀,hMass⟩:=T.F.actualSpatial_family_Aroot_support_mass T.Kpos T.δpos T.Bnonneg T.Lcpos
  obtain ⟨C₁,hC₁,hEnergy⟩:=H.actualSpatial_contact_family_energy hn T.a_pos T.Kpos T.δpos
    T.cap_pos T.εpos T.Lcpos (by linarith[T.Λone]) T.Bnonneg
  refine ⟨C₀+8*C₁,by positivity,?_⟩
  filter_upwards[hMass,eventually_ge_atTop T.G.N] with i hm hi
  let Q:=P.filtered (show 0<n by omega)
  let μ:=Q.area i
  let D:=Q.M i
  letI:IsFiniteMeasure μ:=Q.area_finite i
  have hE:=hEnergy i hi
  have hκ:0<Q.κ i:=P.hκ i
  have hμeq: μ=ENNReal.ofReal (Q.κ i)•surfaceMeasure D:=rfl
  have hAEs:∀ᵐ x∂surfaceMeasure D,∀j∈T.F.I i,
    ‖intrinsicTraceGradient D (T.F.A i j) x‖=
      2*Real.sqrt (T.F.A i j x)*‖intrinsicTraceGradient D (T.F.Aroot i j) x‖:=by
    have h:=hE.2.2.2
    change ∀ᵐ x∂μ,_ at h
    rw[hμeq,Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_ne_zero_iff.mpr hκ)] at h
    exact h
  have hAM:∀ᵐ x∂surfaceMeasure D,x∈D:=ae_restrict_mem (μ:=μHE[n]) (Q.hM i).1.measurableSet
  have hAeq (j:ℤ)(hj:j∈T.F.I i):∀ᵐ x∂μ,‖intrinsicTraceGradient D (T.F.A i j) x‖=
    Real.sqrt (T.F.A i j x)*angularActualErr T i j x:=by
    filter_upwards[hE.2.2.2] with x hx
    have he:‖intrinsicTraceGradient D (T.F.A i j) x‖=2*Real.sqrt (T.F.A i j x)*‖intrinsicTraceGradient D (T.F.Aroot i j) x‖:=hx j hj
    rw[he,angularActualErr]
    ring
  have hEI (j:ℤ)(hj:j∈T.F.I i):Integrable (fun x=>(angularActualErr T i j x)^2) μ:=by
    convert (hE.1 j hj).2.const_mul (4:ℝ) using 1
    funext x
    unfold angularActualErr
    change (2*‖intrinsicTraceGradient D (T.F.Aroot i j) x‖)^2=4*‖intrinsicTraceGradient D (T.F.Aroot i j) x‖^2
    ring
  have hAI (j:ℤ):Integrable (fun x=>‖T.F.A i j x‖^2) μ:=by
    apply (integrable_const (1:ℝ)).mono'
    · exact ((angularActual_measurable T i j).2.2.1.norm.pow_const 2).aestronglyMeasurable
    · exact ae_of_all _ (fun x=>by
        have h:= (angularActual_range T i j x).1
        rw[Real.norm_of_nonneg (sq_nonneg _)]
        change |T.F.A i j x|^2≤1
        rw[abs_of_nonneg h.1]
        simpa using pow_le_pow_left₀ h.1 h.2 2)
  have hDI (j:ℤ)(hj:j∈T.F.I i):Integrable (fun x=>‖intrinsicTraceGradient D (T.F.A i j) x‖^2) μ:=by
    apply (hEI j hj).mono'
    · exact ((intrinsicTraceGradient_measurable (Q.hM i) _).norm.pow_const 2).aestronglyMeasurable
    · filter_upwards[hAeq j hj] with x hx
      rw[Real.norm_of_nonneg (sq_nonneg _),hx,mul_pow,Real.sq_sqrt (angularActual_range T i j x).1.1]
      exact mul_le_of_le_one_left (sq_nonneg _) (angularActual_range T i j x).1.2
  change (∀j∈T.F.I i,_)∧_ 
  constructor
  · intro j hj
    refine ⟨hAI j,hDI j hj,hEI j hj,?_,?_,?_⟩
    · filter_upwards[hAEs,hAM] with x hx hxm
      intro h
      have h0:T.F.Aroot i j x=0:=notMem_support.mp (fun hh=>h ⟨hxm,hh⟩)
      have hA0:T.F.A i j x=0:=by unfold ActualSpatialCutoffFamily.A;rw[h0];norm_num
      refine ⟨hA0,norm_eq_zero.mp ?_⟩
      rw[hx j hj,hA0,Real.sqrt_zero,mul_zero,zero_mul]
    · filter_upwards[hAEs] with x hx
      rw[hx j hj,angularActualErr]
      exact le_of_eq (by ring)
    · change (∫⁻x,ENNReal.ofReal (angularActualErr T i j x)^2∂μ)=ENNReal.ofReal (∫x,(angularActualErr T i j x)^2∂μ)
      rw[ofReal_integral_eq_lintegral_ofReal (hEI j hj) (ae_of_all _ fun _=>sq_nonneg _)]
      apply lintegral_congr
      intro x
      rw[ENNReal.ofReal_pow (angularActual_range T i j x).2]
  · have hSumE:(∑j∈T.F.I i,∫x,(angularActualErr T i j x)^2∂μ)≤4*C₁:=by
      have heq (j:ℤ)(hj:j∈T.F.I i):(∫x,(angularActualErr T i j x)^2∂μ)=4*(∫x,‖intrinsicTraceGradient D (T.F.Aroot i j) x‖^2∂μ):=by
        rw[←integral_const_mul]
        congr 1
        funext x
        unfold angularActualErr
        ring
      rw[sum_congr rfl heq,←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hE.2.2.1 (by norm_num)
    have hSumD:(∑j∈T.F.I i,∫x,‖intrinsicTraceGradient D (T.F.A i j) x‖^2∂μ)≤4*C₁:=by
      refine (sum_le_sum (fun j hj=>integral_mono_ae (hDI j hj) (hEI j hj) ?_)).trans hSumE
      filter_upwards[hAeq j hj] with x hx
      rw[hx,mul_pow,Real.sq_sqrt (angularActual_range T i j x).1.1]
      exact mul_le_of_le_one_left (sq_nonneg _) (angularActual_range T i j x).1.2
    have hSumM:(∑j∈T.F.I i,∫x,‖T.F.A i j x‖^2∂μ)≤C₀:=by
      refine (sum_le_sum (fun j hj=>?_)).trans hm
      let S:=support (T.F.Aroot i j)
      have hSm:MeasurableSet S:=(measurableSet_eq_fun (T.F.Aroot_measurable_actual i j T.Lcpos) measurable_const).compl
      have hs:Integrable (S.indicator (fun _=>1:V→ℝ)) μ:=(integrable_const _).indicator hSm
      have hh:=integral_mono (hAI j) hs (fun x=>by
        by_cases hx:x∈S
        · rw[indicator_of_mem hx]
          change |T.F.A i j x|^2≤1
          rw[abs_of_nonneg (angularActual_range T i j x).1.1]
          simpa using pow_le_pow_left₀ (angularActual_range T i j x).1.1 (angularActual_range T i j x).1.2 2
        · rw[indicator_of_notMem hx]
          have h0:=notMem_support.mp hx
          unfold ActualSpatialCutoffFamily.A
          rw[h0]
          norm_num)
      rw[integral_indicator hSm] at hh
      simpa [measureReal_def] using hh
    rw[Finset.sum_add_distrib]
    linarith
end YauGap.Rotation
