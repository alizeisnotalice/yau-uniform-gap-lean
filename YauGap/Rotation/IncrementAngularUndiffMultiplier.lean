module
public import YauGap.Rotation.IncrementAngularProfileMultiplier
public import YauGap.Rotation.IncrementAngularCutoffMass
public import YauGap.Sampling.ActualSpatialCutoffGrowth

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory Finset
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal NNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Sampling YauGap.Limit YauGap.Normalization
namespace YauGap.Rotation

variable {n:ℕ} {Ms:ℕ→Set (E (n+2))} {hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs} {hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ} {L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}

theorem angularIncrement_actual_cutoff_sq_sum (F:ActualSpatialCutoffFamily G a C Lc ε)(i:ℕ)(q:E (n+2)):
    (∑j∈F.I i,(F.A i j q)^2)≤4:=by
  classical
  let J:=(F.I i).filter (fun j=>F.A i j q≠0)
  have hJ:J⊆F.I i:=filter_subset _ _
  have hCard:J.card≤4:=by
    refine (Finset.card_le_card (show J⊆(F.I i).filter (fun j=>F.Aroot i j q≠0) from ?_)).trans (F.actualSpatial_family_overlap i q).1
    intro j hj
    obtain ⟨hj,hNZ⟩:=mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,fun hz=>hNZ (by unfold ActualSpatialCutoffFamily.A;rw [hz];norm_num)⟩
  rw [←sum_subset hJ (fun j hj hnj=>by
    have hh:F.A i j q=0:=by by_contra h;exact hnj (mem_filter.mpr ⟨hj,h⟩)
    rw [hh];norm_num)]
  calc
    _≤∑j∈J,(1:ℝ):=sum_le_sum fun j hj=>by
      have hA0:0≤F.A i j q:=sq_nonneg _
      have hA1:F.A i j q≤1:=by unfold ActualSpatialCutoffFamily.A;simpa using pow_le_pow_left₀ (F.Aroot_range i j q).1 (F.Aroot_range i j q).2 2
      simpa only [one_pow] using pow_le_pow_left₀ hA0 hA1 2
    _≤4:=by simpa using (show (J.card:ℝ)≤4 by exact_mod_cast hCard)

/-- Actual supported multiplier sum bound for any nonnegative integrable
volume energy density. No count of radii or profiles occurs. In particular
this applies to the true squared regular Hessian of the selected field. -/
theorem angularIncrement_actual_multiplier_energy (F:ActualSpatialCutoffFamily G a C Lc ε)
    (i:ℕ)(hLc:0<Lc){ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ)(hΦ:∀m,Continuous (Φ m))
    (hList:∀v,∑m∈J,(Φ m v)^2≤1)
    (μ:Measure (E (n+2)))(w:E (n+2)→ℝ)(hw:Integrable w μ)(hw0:∀q,0≤w q):
    (∑j∈F.I i,∑m∈J,∫q,(angularIncrementActualProfileMultiplier F i j (Φ m) q)^2*w q∂μ)≤64*(∫q,w q∂μ):=by
  let V:=((P.filtered hn).B i).value
  let d:=fun q=>max (1/4:ℝ) (V q)
  have hd(q:E (n+2)):0<d q:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hdm(q:E (n+2)):(d q)^2≥(1/4:ℝ)^2:=pow_le_pow_left₀ (by norm_num) (le_max_left _ _) 2
  have hdI(q:E (n+2)):((d q)^2)⁻¹≤16:=by
    apply (inv_le_comm₀ (by positivity : 0 < (d q)^2) (by norm_num:0<(16:ℝ))).2
    norm_num
    linarith [hdm q]
  have hχ(q:E (n+2))(j:ℤ):(F.A i j q)^2≤1:=by
    have hA0:0≤F.A i j q:=sq_nonneg _
    have hA1:F.A i j q≤1:=by unfold ActualSpatialCutoffFamily.A;simpa using pow_le_pow_left₀ (F.Aroot_range i j q).1 (F.Aroot_range i j q).2 2
    simpa only [one_pow] using pow_le_pow_left₀ hA0 hA1 2
  have hφ(q:E (n+2))(m:ι)(hm:m∈J):(Φ m (V q))^2≤1:=
    (single_le_sum (fun k _=>sq_nonneg (Φ k (V q))) hm).trans (hList (V q))
  have hBound(q:E (n+2))(j:ℤ)(m:ι)(hm:m∈J):
      (angularIncrementActualProfileMultiplier F i j (Φ m) q)^2≤16:=by
    unfold angularIncrementActualProfileMultiplier
    change (F.A i j q*Φ m (V q)/d q)^2≤16
    rw [div_pow,mul_pow,div_eq_mul_inv]
    have hprod:(F.A i j q)^2*(Φ m (V q))^2≤1:=(mul_le_of_le_one_right (sq_nonneg _) (hφ q m hm)).trans (hχ q j)
    exact (mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg _)) hprod).trans (hdI q)
  have hMeas(j:ℤ)(m:ι):Measurable (angularIncrementActualProfileMultiplier F i j (Φ m)):=
    (((F.Aroot_measurable_actual i j hLc).pow_const 2).mul ((hΦ m).measurable.comp ((P.filtered hn).B i).measurable_value)).div
      (measurable_const.max ((P.filtered hn).B i).measurable_value)
  have hInt(j:ℤ)(m:ι)(hm:m∈J):Integrable (fun q=>(angularIncrementActualProfileMultiplier F i j (Φ m) q)^2*w q) μ:=by
    apply (hw.const_mul 16).mono' (((hMeas j m).pow_const 2).aestronglyMeasurable.mul hw.aestronglyMeasurable)
    exact ae_of_all _ fun q=>by
      change ‖(angularIncrementActualProfileMultiplier F i j (Φ m) q)^2*w q‖≤16*w q
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw0 q))]
      exact mul_le_mul_of_nonneg_right (hBound q j m hm) (hw0 q)
  have hPoint(q:E (n+2)):(∑j∈F.I i,∑m∈J,(angularIncrementActualProfileMultiplier F i j (Φ m) q)^2*w q)≤64*w q:=by
    have he(j:ℤ):(∑m∈J,(angularIncrementActualProfileMultiplier F i j (Φ m) q)^2*w q)=
      ((F.A i j q)^2*((d q)^2)⁻¹*w q)*(∑m∈J,(Φ m (V q))^2):=by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro m hm
      unfold angularIncrementActualProfileMultiplier
      change (F.A i j q*Φ m (V q)/d q)^2*w q=_
      rw [div_pow,mul_pow,div_eq_mul_inv]
      ring
    calc
      _≤∑j∈F.I i,((F.A i j q)^2*((d q)^2)⁻¹*w q):=sum_le_sum fun j hj=>by
        rw [he];exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (sq_nonneg _))) (hw0 q)) (hList (V q))
      _=(∑j∈F.I i,(F.A i j q)^2)*(((d q)^2)⁻¹*w q):=by rw [Finset.sum_mul];apply sum_congr rfl;intro j hj;ring
      _≤4*(16*w q):=mul_le_mul (angularIncrement_actual_cutoff_sq_sum F i q) (mul_le_mul_of_nonneg_right (hdI q) (hw0 q)) (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hw0 q)) (by norm_num)
      _=_:=by ring
  have hIn:∀j∈F.I i,Integrable (fun q=>∑m∈J,(angularIncrementActualProfileMultiplier F i j (Φ m) q)^2*w q) μ:=fun j _=>integrable_finsetSum J fun m hm=>hInt j m hm
  have h:=integral_mono (integrable_finsetSum (F.I i) hIn) (hw.const_mul 64) hPoint
  rw [integral_finsetSum (F.I i) hIn,integral_const_mul] at h
  have he:(∑j∈F.I i,∫q,∑m∈J,(angularIncrementActualProfileMultiplier F i j (Φ m) q)^2*w q∂μ)=
      ∑j∈F.I i,∑m∈J,∫q,(angularIncrementActualProfileMultiplier F i j (Φ m) q)^2*w q∂μ:=by
    apply sum_congr rfl
    intro j hj
    rw [integral_finsetSum J (fun m hm=>hInt j m hm)]
  rwa [he] at h

end YauGap.Rotation
