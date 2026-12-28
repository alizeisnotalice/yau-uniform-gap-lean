module
public import YauGap.Sampling.ActualSpatialCutoffFinal
public import YauGap.Sampling.ActualSpatialCutoffOverlap
public import YauGap.Rotation.IncrementGroupedSequence

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory Finset
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal NNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Sampling YauGap.Limit YauGap.Normalization
namespace YauGap.Rotation

/-- Integrate the literal squared-list inequality against any integrable
nonnegative density. This is valid for Lipschitz graph derivatives, not
just smooth cutoffs. -/
theorem increment_profile_list_integrals {Ω ι:Type*}[MeasurableSpace Ω]
    (μ:Measure Ω)(J:Finset ι)(f:Ω→ℝ)(hf:Measurable f)
    (Φ:ι→ℝ→ℝ)(hΦ:∀m,Continuous (Φ m))(hList:∀s,∑m∈J,(Φ m s)^2≤1)
    (w:Ω→ℝ)(hw:Integrable w μ)(hw0:∀q,0≤w q):
    (∑m∈J,∫q,(Φ m (f q))^2*w q∂μ)≤∫q,w q∂μ:=by
  have hEach(m:ι)(hm:m∈J)(q:Ω):(Φ m (f q))^2≤1:=
    (single_le_sum (fun k _=>sq_nonneg (Φ k (f q))) hm).trans (hList (f q))
  have hi(m:ι)(hm:m∈J):Integrable (fun q=>(Φ m (f q))^2*w q) μ:=by
    apply hw.mono' ((((hΦ m).measurable.comp hf).pow_const 2).aestronglyMeasurable.mul hw.aestronglyMeasurable)
    exact ae_of_all _ (fun q=>by
      change ‖(Φ m (f q))^2*w q‖≤w q
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw0 q))]
      exact mul_le_of_le_one_left (hw0 q) (hEach m hm q))
  rw [←integral_finsetSum J hi]
  apply integral_mono (integrable_finsetSum J hi) hw
  intro q
  change (∑m∈J,(Φ m (f q))^2*w q)≤w q
  rw [←Finset.sum_mul]
  exact mul_le_of_le_one_left (hw0 q) (hList (f q))

variable {n:ℕ} {Ms:ℕ→Set (E (n+2))} {hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs} {hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ} {L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}

/-- Both true surface leading budgets for the actual selected cutoffs,
with one constant uniform over the finite profile list and its derivatives.
The gradients are the literal intrinsic Lipschitz gradients. -/
theorem increment_actual_selected_profile_budget (T:ActualSpatialContactFamily G a C Lc ε)
    (hn2:2≤n)(ha:0<a)(hK:0<K)(hδ:0<δ)(hcap:0<cap)(hε:0<ε)
    (hLc:0<Lc)(hΛ:0≤Λ)(hB:0≤B):
    ∃ A E0:ℝ,0<A∧0<E0∧∀ {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ),
      (∀m,Continuous (Φ m))→(∀s,∑m∈J,(Φ m s)^2≤1)→
      ∀ᶠ i in atTop,
      let Q:=P.filtered hn
      let μ:=Q.area i
      (∑j∈T.F.I i,∑m∈J,∫q,(T.F.chi i j q*Φ m (Q.f i q))^2∂μ)≤A∧
      (∑j∈T.F.I i,∑m∈J,∫q,‖Φ m (Q.f i q)•intrinsicTraceGradient (Q.M i) (T.F.chi i j) q‖^2∂μ)≤E0:=by
  obtain ⟨A,hA,hMass⟩:=T.F.actualSpatial_family_mass hK hδ hB hLc
  obtain ⟨E0,hE0,hEnergy⟩:=T.actualSpatial_contact_family_energy hn2 ha hK hδ hcap hε hLc hΛ hB
  refine ⟨A,E0,hA,hE0,?_⟩
  intro ι J Φ hΦ hList
  filter_upwards [hMass,eventually_ge_atTop G.N] with i hm hi
  let Q:=P.filtered hn
  let μ:=Q.area i
  letI:IsFiniteMeasure μ:=Q.area_finite i
  have hf:Measurable (Q.f i):=(Q.hf i).continuous.measurable
  have hE:=hEnergy i hi
  change (∑j∈T.F.I i,∑m∈J,∫q,(T.F.chi i j q*Φ m (Q.f i q))^2∂μ)≤A∧_
  constructor
  · calc
      _≤∑j∈T.F.I i,∫q,(T.F.chi i j q)^2∂μ:=by
        apply sum_le_sum
        intro j hj
        have hχInt:Integrable (fun q=>(T.F.chi i j q)^2) μ:=(integrable_const (1:ℝ)).mono'
          ((T.F.chi_measurable i j hLc).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun q=>by rw [Real.norm_of_nonneg (sq_nonneg _)];simpa only [one_pow] using pow_le_pow_left₀ (T.F.chi_range i j q).1 (T.F.chi_range i j q).2 2)
        have h:=increment_profile_list_integrals μ J (Q.f i) hf Φ hΦ hList _ hχInt (fun _=>sq_nonneg _)
        convert h using 3 <;> funext q <;> ring
      _≤∑j∈T.F.I i,∫q,T.F.chi i j q∂μ:=by
        apply sum_le_sum
        intro j hj
        have hχ:Integrable (T.F.chi i j) μ:=(integrable_const (1:ℝ)).mono' (T.F.chi_measurable i j hLc).aestronglyMeasurable
          (ae_of_all _ fun q=>by
            change ‖T.F.chi i j q‖≤(1:ℝ)
            simpa only [Real.norm_eq_abs,abs_of_nonneg (T.F.chi_range i j q).1] using (T.F.chi_range i j q).2)
        have h0:∀q,(T.F.chi i j q)^2≤T.F.chi i j q:=fun q=>by nlinarith [(T.F.chi_range i j q).1,(T.F.chi_range i j q).2,mul_nonneg (T.F.chi_range i j q).1 (sub_nonneg.mpr (T.F.chi_range i j q).2)]
        apply integral_mono (hχ.mono' ((T.F.chi_measurable i j hLc).pow_const 2).aestronglyMeasurable (ae_of_all _ fun q=>by rw [Real.norm_of_nonneg (sq_nonneg _)];exact h0 q)) hχ h0
      _≤A:=hm.1
  · calc
      _≤∑j∈T.F.I i,∫q,‖intrinsicTraceGradient (Q.M i) (T.F.chi i j) q‖^2∂μ:=by
        apply sum_le_sum
        intro j hj
        have h:=increment_profile_list_integrals μ J (Q.f i) hf Φ hΦ hList _ (hE.1 j hj).1 (fun _=>sq_nonneg _)
        simpa only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] using h
      _≤E0:=hE.2.1

end YauGap.Rotation
