module
public import YauGap.Rotation.ProfileTangentialDualFrameBudget

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric Finset
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation YauGap.Spectral
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {M:ℕ→Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:2≤n}

/-- Exact physical leading list budgets on the chosen source patch;
restriction cannot enlarge either nonnegative integral. -/
theorem profileFrame_leading_budget (T:ActualSelectedSamplingFrame P hn):
    ∃ A E₀:ℝ,0<A∧0<E₀∧∀ {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ),
      (∀m,ContDiff ℝ ∞ (Φ m))→(∀s,∑m∈J,(Φ m s)^2≤1)→
      ∀ᶠ i in atTop,
      let Q:=P.filtered (show 0<n by omega)
      (∑j∈T.F.I i,∑m∈J,∫q,‖T.F.chi i j q*Φ m (Q.f i q)‖^2∂
        (Q.area i).restrict (profileFrameU T i j))≤A∧
      (∑j∈T.F.I i,∑m∈J,∫q,‖Φ m (Q.f i q)•intrinsicTraceGradient (Q.M i) (T.F.chi i j) q‖^2∂
        (Q.area i).restrict (profileFrameU T i j))≤E₀:=by
  let H:=projectorVariable_frameContact T
  obtain ⟨A,E₀,hA,hE₀,hBud⟩:=increment_actual_selected_profile_budget H hn T.a_pos T.Kpos T.δpos T.cap_pos T.εpos T.Lcpos
    (zero_le_one.trans T.Λone) T.Bnonneg
  obtain ⟨C,hC,hEnergy⟩:=H.actualSpatial_contact_family_energy hn T.a_pos T.Kpos T.δpos T.cap_pos T.εpos T.Lcpos
    (zero_le_one.trans T.Λone) T.Bnonneg
  refine ⟨A,E₀,hA,hE₀,?_⟩
  intro ι J Φ hΦ hList
  filter_upwards [hBud J Φ (fun m=>(hΦ m).continuous) hList,eventually_ge_atTop T.G.N] with i hB hi
  let Q:=P.filtered (show 0<n by omega)
  let μ:=Q.area i
  letI:IsFiniteMeasure μ:=Q.area_finite i
  have hφ (m:ι)(hm:m∈J)(q:V):|Φ m (Q.f i q)|≤1:=by
    have hs: (Φ m (Q.f i q))^2≤1:=(single_le_sum (fun k _=>sq_nonneg (Φ k (Q.f i q))) hm).trans (hList _)
    rw[abs_le];constructor <;> nlinarith
  have hI (j:ℤ)(m:ι)(hm:m∈J):Integrable (fun q=>‖T.F.chi i j q*Φ m (Q.f i q)‖^2) μ:=by
    apply (integrable_const (1:ℝ)).mono'
    · exact (((T.F.chi_measurable i j T.Lcpos).mul ((hΦ m).continuous.measurable.comp (Q.hf i).continuous.measurable)).norm.pow_const 2).aestronglyMeasurable
    · apply ae_of_all
      intro q
      rw[Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs,abs_mul,abs_of_nonneg (T.F.chi_range i j q).1]
      have hh:=mul_le_mul (T.F.chi_range i j q).2 (hφ m hm q) (abs_nonneg _) zero_le_one
      exact (pow_le_pow_left₀ (mul_nonneg (T.F.chi_range i j q).1 (abs_nonneg _)) hh 2).trans_eq (by norm_num)
  have hD(j:ℤ)(hj:j∈T.F.I i)(m:ι)(hm:m∈J):Integrable
      (fun q=>‖Φ m (Q.f i q)•intrinsicTraceGradient (Q.M i) (T.F.chi i j) q‖^2) μ:=by
    apply ((hEnergy i hi).1 j hj).1.mono'
    · exact (((hΦ m).continuous.measurable.comp (Q.hf i).continuous.measurable).smul
        (intrinsicTraceGradient_measurable (Q.hM i) (T.F.chi i j))).norm.pow_const 2 |>.aestronglyMeasurable
    · apply ae_of_all
      intro q
      rw[Real.norm_of_nonneg (sq_nonneg _),norm_smul,Real.norm_eq_abs,mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hφ m hm q) 2)
  constructor
  · calc
      _≤∑j∈T.F.I i,∑m∈J,∫q,‖T.F.chi i j q*Φ m (Q.f i q)‖^2∂μ:=by
        apply sum_le_sum;intro j hj
        apply sum_le_sum;intro m hm
        simpa only [setIntegral_univ] using setIntegral_mono_set (s:=profileFrameU T i j) (t:=Set.univ)
          (hI j m hm).integrableOn (Eventually.of_forall fun _=>sq_nonneg _) (Eventually.of_forall fun _ _=>mem_univ _)
      _≤A:=by
        have hh:(∑j∈T.F.I i,∑m∈J,∫q,(T.F.chi i j q*Φ m (Q.f i q))^2∂μ)≤A:=hB.1
        simpa only [Real.norm_eq_abs,sq_abs] using hh
  · calc
      _≤∑j∈T.F.I i,∑m∈J,∫q,‖Φ m (Q.f i q)•intrinsicTraceGradient (Q.M i) (T.F.chi i j) q‖^2∂μ:=by
        apply sum_le_sum;intro j hj
        apply sum_le_sum;intro m hm
        simpa only [setIntegral_univ] using setIntegral_mono_set (s:=profileFrameU T i j) (t:=Set.univ)
          (hD j hj m hm).integrableOn (Eventually.of_forall fun _=>sq_nonneg _) (Eventually.of_forall fun _ _=>mem_univ _)
      _≤E₀:=hB.2
end YauGap.Rotation
