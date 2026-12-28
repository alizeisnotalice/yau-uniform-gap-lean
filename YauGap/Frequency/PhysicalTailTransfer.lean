module

public import YauGap.Frequency.PhysicalTailMarkov

/-! # Literal truncated tail stability for all fixed physical filters -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ENNReal

namespace YauGap.Frequency

open YauGap.Normal Resolvent

variable {n : ℕ} {M : Set (E (n+2))}

theorem tailPower_sub_le (c x y : ℝ) :
    tailPower c (x-y)≤(2:ℝ)^(3/2:ℝ)*(tailPower (c/2) x+tailPower (c/2) y) := by
  by_cases h : c< |x-y|
  · rw [tailPower,if_pos h]
    have hTri := abs_sub x y
    rcases le_or_gt |x| |y| with hxy|hxy
    · have hy : c/2< |y| := by linarith
      have hyB : |x-y|≤2*|y| := by linarith
      calc
        _ ≤ (2*|y|)^(3/2:ℝ) := Real.rpow_le_rpow (abs_nonneg _) hyB (by norm_num)
        _ = (2:ℝ)^(3/2:ℝ)*|y|^(3/2:ℝ) := Real.mul_rpow (by norm_num : 0≤(2:ℝ)) (abs_nonneg _)
        _ ≤ _ := by
          rw [show tailPower (c/2) y=|y|^(3/2:ℝ) by simp [tailPower,hy]]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (tailPower_nonneg _ _)) (by positivity)
    · have hx : c/2< |x| := by linarith
      have hxB : |x-y|≤2*|x| := by linarith
      calc
        _ ≤ (2*|x|)^(3/2:ℝ) := Real.rpow_le_rpow (abs_nonneg _) hxB (by norm_num)
        _ = (2:ℝ)^(3/2:ℝ)*|x|^(3/2:ℝ) := Real.mul_rpow (by norm_num : 0≤(2:ℝ)) (abs_nonneg _)
        _ ≤ _ := by
          rw [show tailPower (c/2) x=|x|^(3/2:ℝ) by simp [tailPower,hx]]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (tailPower_nonneg _ _)) (by positivity)
  · rw [tailPower,if_neg h]
    exact mul_nonneg (by positivity) (add_nonneg (tailPower_nonneg _ _) (tailPower_nonneg _ _))

theorem physicalTailMoment_antitone (hM : Hypersurface M) {c d : ℝ} (hcd : c≤d) (x : ScalarL2 M) :
    physicalTailMoment (surfaceMeasure M) d x ≤ physicalTailMoment (surfaceMeasure M) c x :=
  integral_mono (tailPower_integrable hM x d) (tailPower_integrable hM x c)
    (fun q=>tailPower_antitone hcd (x q))

/-- The residual 1-P inherits the tail bound from the actual P. -/
theorem fullR_truncated_moment (hM : Hypersurface M) {t : ℝ} (ht : 0<t)
    (x : ScalarL2 M) {c : ℝ} (hc : 0<c) :
    physicalTailMoment (surfaceMeasure M) c (fullR hM t x)≤
      (2:ℝ)^(3/2:ℝ)*(1+(2:ℝ)^(3/2:ℝ))*physicalTailMoment (surfaceMeasure M) (c/4) x := by
  let P := fullP hM t
  let R := fullR hM t
  have hR : R x=x-P x := eq_sub_of_add_eq ((add_comm _ _).trans (full_split hM t x))
  have hAE : ∀ᵐ q∂surfaceMeasure M,tailPower c (R x q) ≤
      (2:ℝ)^(3/2:ℝ)*(tailPower (c/2) (x q)+tailPower (c/2) (P x q)) := by
    rw [hR]
    filter_upwards [Lp.coeFn_sub x (P x)] with q he
    rw [he,Pi.sub_apply]
    exact tailPower_sub_le _ _ _
  have hI := (tailPower_integrable hM x (c/2)).add (tailPower_integrable hM (P x) (c/2))
  unfold physicalTailMoment
  calc
    _ ≤ ∫ q,(2:ℝ)^(3/2:ℝ)*(tailPower (c/2) (x q)+tailPower (c/2) (P x q))∂surfaceMeasure M :=
      integral_mono_ae (tailPower_integrable hM (R x) c) (hI.const_mul _) hAE
    _ = (2:ℝ)^(3/2:ℝ)*(physicalTailMoment (surfaceMeasure M) (c/2) x+
        physicalTailMoment (surfaceMeasure M) (c/2) (P x)) := by
      rw [integral_const_mul,integral_add (tailPower_integrable hM x _) (tailPower_integrable hM (P x) _)]
      rfl
    _ ≤ (2:ℝ)^(3/2:ℝ)*(physicalTailMoment (surfaceMeasure M) (c/4) x+
        (2:ℝ)^(3/2:ℝ)*physicalTailMoment (surfaceMeasure M) (c/4) x) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hP := fullP_truncated_moment hM ht x (show 0<c/2 by positivity)
      rw [show c/2/2=c/4 by ring] at hP
      exact add_le_add (physicalTailMoment_antitone hM (by linarith) x) hP
    _ = _ := by unfold physicalTailMoment; ring

theorem tailPower_pos_scale {a : ℝ} (ha : 0<a) (c x : ℝ) :
    tailPower c (a*x)=a^(3/2:ℝ)*tailPower (c/a) x := by
  unfold tailPower
  rw [abs_mul,abs_of_pos ha]
  have he : c<a*|x|↔c/a< |x| := by rw [div_lt_iff₀ ha,mul_comm]
  by_cases h : c/a< |x|
  · rw [if_pos (he.mpr h),if_pos h,Real.mul_rpow ha.le (abs_nonneg _)]
  · rw [if_neg (fun hh=>h (he.mp hh)),if_neg h,mul_zero]

theorem physicalTailMoment_scale {a : ℝ} (ha : 0<a) (x : ScalarL2 M) (c : ℝ) :
    physicalTailMoment (surfaceMeasure M) c (a • x : ScalarL2 M)=
      a^(3/2:ℝ)*physicalTailMoment (surfaceMeasure M) (c/a) x := by
  unfold physicalTailMoment
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul a x] with q hq
  rw [hq,Pi.smul_apply,smul_eq_mul,tailPower_pos_scale ha]

theorem physicalTailMoment_scaled_measure (κ : ℝ) (hκ : 0≤κ) (x : ScalarL2 M) (c : ℝ) :
    physicalTailMoment (ENNReal.ofReal κ•surfaceMeasure M) c x=
      κ*physicalTailMoment (surfaceMeasure M) c x := by
  unfold physicalTailMoment
  rw [integral_smul_measure,ENNReal.toReal_ofReal hκ,smul_eq_mul]

/-- Every fixed positive threshold admits one uniform tail bound along
the sequence, without a global 3/2 moment hypothesis. -/
def UniformPhysicalTail (M : ℕ→Set (E (n+2))) (κ : ℕ→ℝ)
    (x : ∀ i,ScalarL2 (M i)) : Prop :=
  ∀ c : ℝ,0<c→∃ C:ℝ,0<C∧∀ i,
    physicalTailMoment (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) c (x i)≤C

theorem uniformPhysicalTail_P (M : ℕ→Set (E (n+2))) (hM : ∀i,Hypersurface (M i))
    (t κ : ℕ→ℝ) (ht : ∀i,0<t i) (hκ : ∀i,0≤κ i)
    (x : ∀ i,ScalarL2 (M i)) (h : UniformPhysicalTail M κ x) :
    UniformPhysicalTail M κ (fun i=>fullP (hM i) (t i) (x i)) := by
  intro c hc
  obtain ⟨C,hC,hB⟩ := h (c/2) (by positivity)
  refine ⟨(2:ℝ)^(3/2:ℝ)*C,by positivity,fun i=>?_⟩
  rw [physicalTailMoment_scaled_measure (κ i) (hκ i)]
  have htP := mul_le_mul_of_nonneg_left (fullP_truncated_moment (hM i) (ht i) (x i) hc) (hκ i)
  have hi := hB i
  rw [physicalTailMoment_scaled_measure (κ i) (hκ i)] at hi
  calc
    _ ≤ (2:ℝ)^(3/2:ℝ)*(κ i*physicalTailMoment (surfaceMeasure (M i)) (c/2) (x i)) := by
      convert htP using 1 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)

theorem uniformPhysicalTail_R (M : ℕ→Set (E (n+2))) (hM : ∀i,Hypersurface (M i))
    (t κ : ℕ→ℝ) (ht : ∀i,0<t i) (hκ : ∀i,0≤κ i)
    (x : ∀ i,ScalarL2 (M i)) (h : UniformPhysicalTail M κ x) :
    UniformPhysicalTail M κ (fun i=>fullR (hM i) (t i) (x i)) := by
  intro c hc
  obtain ⟨C,hC,hB⟩ := h (c/4) (by positivity)
  let D := (2:ℝ)^(3/2:ℝ)*(1+(2:ℝ)^(3/2:ℝ))
  refine ⟨D*C,by dsimp [D]; positivity,fun i=>?_⟩
  rw [physicalTailMoment_scaled_measure (κ i) (hκ i)]
  have htR := mul_le_mul_of_nonneg_left (fullR_truncated_moment (hM i) (ht i) (x i) hc) (hκ i)
  have hi := hB i
  rw [physicalTailMoment_scaled_measure (κ i) (hκ i)] at hi
  calc
    _ ≤ D*(κ i*physicalTailMoment (surfaceMeasure (M i)) (c/4) (x i)) := by
      dsimp [D]
      convert htR using 1 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (by dsimp [D]; positivity)

theorem uniformPhysicalTail_scale (M : ℕ→Set (E (n+2))) (κ : ℕ→ℝ)
    (hκ : ∀i,0≤κ i) (x : ∀ i,ScalarL2 (M i)) (h : UniformPhysicalTail M κ x)
    {a : ℝ} (ha : 0<a) :
    UniformPhysicalTail M κ (fun i=>a • x i) := by
  intro c hc
  obtain ⟨C,hC,hB⟩ := h (c/a) (div_pos hc ha)
  refine ⟨a^(3/2:ℝ)*C,by positivity,fun i=>?_⟩
  change physicalTailMoment (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) c (a • x i : ScalarL2 (M i))≤_
  rw [physicalTailMoment_scaled_measure (κ i) (hκ i),physicalTailMoment_scale ha]
  have hi := hB i
  rw [physicalTailMoment_scaled_measure (κ i) (hκ i)] at hi
  have h := mul_le_mul_of_nonneg_left hi (show 0≤a^(3/2:ℝ) by positivity)
  convert h using 1 <;> ring

theorem uniformPhysicalTail_P_iterate (M : ℕ→Set (E (n+2))) (hM : ∀i,Hypersurface (M i))
    (t κ : ℕ→ℝ) (ht : ∀i,0<t i) (hκ : ∀i,0≤κ i)
    (x : ∀ i,ScalarL2 (M i)) (h : UniformPhysicalTail M κ x) (a : ℕ) :
    UniformPhysicalTail M κ (fun i=>(fullP (hM i) (t i))^[a] (x i)) := by
  induction a with
  | zero => exact h
  | succ a ih =>
    simp only [Function.iterate_succ_apply']
    exact uniformPhysicalTail_P M hM t κ ht hκ _ ih

theorem uniformPhysicalTail_R_iterate (M : ℕ→Set (E (n+2))) (hM : ∀i,Hypersurface (M i))
    (t κ : ℕ→ℝ) (ht : ∀i,0<t i) (hκ : ∀i,0≤κ i)
    (x : ∀ i,ScalarL2 (M i)) (h : UniformPhysicalTail M κ x) (b : ℕ) :
    UniformPhysicalTail M κ (fun i=>(fullR (hM i) (t i))^[b] (x i)) := by
  induction b with
  | zero => exact h
  | succ b ih =>
    simp only [Function.iterate_succ_apply']
    exact uniformPhysicalTail_R M hM t κ ht hκ _ ih

theorem uniformPhysicalTail_filter (M : ℕ→Set (E (n+2))) (hM : ∀i,Hypersurface (M i))
    (t κ : ℕ→ℝ) (ht : ∀i,0<t i) (hκ : ∀i,0≤κ i)
    (x : ∀ i,ScalarL2 (M i)) (h : UniformPhysicalTail M κ x) (p a b : ℕ) :
    UniformPhysicalTail M κ (fun i=>physicalFilterVec (hM i) (t i) p a b (x i)) := by
  unfold physicalFilterVec
  exact uniformPhysicalTail_scale M κ hκ _ (uniformPhysicalTail_P_iterate M hM t κ ht hκ _
    (uniformPhysicalTail_R_iterate M hM t κ ht hκ x h b) a)
    (show 0<(4:ℝ)^p by positivity)

/-- Transfer between the actual surface class and the smooth representative
on precisely the same scaled area measure. -/
theorem actual_smoothTail_eq (hM : Hypersurface M) (κ c : ℝ) (u : SmoothPhysicalTrace n) :
    physicalTailMoment (ENNReal.ofReal κ•surfaceMeasure M) c (u.vec hM)=
      ∫ q in {q | c< |u.value q|},|u.value q|^(3/2:ℝ)∂(ENNReal.ofReal κ•surfaceMeasure M) := by
  rw [←physicalTailMoment_eq_setIntegral _ c u.smooth.continuous.measurable]
  unfold physicalTailMoment
  apply integral_congr_ae
  filter_upwards [Measure.ae_smul_measure (surfaceL2_ae hM u.value u.smooth.continuous) (ENNReal.ofReal κ)] with q hq
  change tailPower c (surfaceL2 hM u.value u.smooth.continuous q)=tailPower c (u.value q)
  rw [hq]

/-- Literal original selected 3/2 tail conclusion for the true smooth
filtered traces, for any fixed powers (in particular the five original
symbols and positive resolvent powers). -/
theorem physicalFilter_uniform_tail (hn : 0<n) (M : ℕ→Set (E (n+2)))
    (hM : ∀ i,Hypersurface (M i)) (t κ : ℕ→ℝ) (ht : ∀i,0<t i) (hκ : ∀i,0≤κ i)
    (u : ℕ→SmoothPhysicalTrace n)
    (h : ∀ c : ℝ,0<c→∃ C:ℝ,0<C∧∀ i,
      (∫ q in {q | c< |(u i).value q|},|(u i).value q|^(3/2:ℝ)
          ∂(ENNReal.ofReal (κ i)•surfaceMeasure (M i)))≤C)
    (p a b : ℕ) :
    ∀ c : ℝ,0<c→∃ C:ℝ,0<C∧∀ i,
      let v := physicalFilter (hM i) hn (ht i) p a b (u i)
      (∫ q in {q | c< |v.value q|},|v.value q|^(3/2:ℝ)
          ∂(ENNReal.ofReal (κ i)•surfaceMeasure (M i)))≤C := by
  have hU : UniformPhysicalTail M κ (fun i=>(u i).vec (hM i)) := by
    intro c hc
    obtain ⟨C,hC,hBd⟩ := h c hc
    refine ⟨C,hC,fun i=>?_⟩
    rw [actual_smoothTail_eq]
    exact hBd i
  have hF := uniformPhysicalTail_filter M hM t κ ht hκ _ hU p a b
  intro c hc
  obtain ⟨C,hC,hB⟩ := hF c hc
  refine ⟨C,hC,fun i=>?_⟩
  dsimp only
  rw [←actual_smoothTail_eq (hM i),physicalFilter_vec]
  exact hB i

end YauGap.Frequency
