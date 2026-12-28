module
public import YauGap.Rotation.IncrementWeakPoissonTensorScale
public import YauGap.Rotation.IncrementGroupedSequence

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Sampling YauGap.Limit
namespace YauGap.Rotation

/-- The genuine physical support mass required in the compensated source
terms follows by applying the proved trace-scale to the constant test. -/
theorem increment_physical_support_mass (n:ℕ):
    ∃ C:ℝ,0<C∧∀ (μ:Measure (LocalAmbient n))[IsFiniteMeasure μ]
      (P:Set (LocalAmbient n)),MeasurableSet P→P⊆unitSphere n→
      ∀ (r κ : ℝ), 0 < r → r ≤ 1/8 → 0 ≤ κ →
      (∀q∈P,∀s,0<s→s≤6*r→μ (ball q s)≤ENNReal.ofReal (κ*s^n))→
      μ.real P≤C*κ/r:=by
  obtain ⟨C,hC,hTr⟩:=angularScale_trace_global_scalar_real n
  let : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
  let A:ℝ:=(sphereVolume n).real univ
  refine ⟨C*A,mul_pos hC (sphereVolume_mass_pos n),?_⟩
  intro μ _ P hP hPS r κ hr hr8 hκ hGrowth
  have h:=hTr hP MeasurableSet.univ hPS μ hr hr8 hκ (fun _ _=>subset_univ _) hGrowth
    (Z:=fun _=>(1:ℝ)) contDiff_const
  have hgrad:(fun q:LocalAmbient n=>‖sphereVolumeGradient (fun _=>(1:ℝ)) q‖^2)=fun _=>0:=by
    funext q
    have hz : gradient (fun _ : LocalAmbient n => (1:ℝ)) q = 0 := gradient_const q 1
    simp [sphereVolumeGradient,hz]
  rw [hgrad,setIntegral_univ,setIntegral_univ] at h
  simp only [Real.norm_eq_abs,abs_one,one_pow,integral_zero,mul_zero,add_zero,setIntegral_const,integral_const,smul_eq_mul,mul_one] at h
  rw [measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter] at h
  change μ.real P≤C*κ/r*A at h
  dsimp [A]
  convert h using 1 <;> ring

/-- Same physical measure, exact constant compensation and no dependence
on the number of radii or profiles. -/
theorem increment_physical_compensation (n:ℕ):
    ∃ C:ℝ,0<C∧∀ (μ:Measure (LocalAmbient n))[IsFiniteMeasure μ]
      (P:Set (LocalAmbient n)),MeasurableSet P→P⊆unitSphere n→
      ∀ (r κ : ℝ), 0 < r → r ≤ 1/8 → 0 ≤ κ →
      (∀q∈P,∀s,0<s→s≤6*r→μ (ball q s)≤ENNReal.ofReal (κ*s^n))→
      ∀ (G : LocalAmbient n → ℝ), MemLp G 2 μ → (∀ q ∉ P, G q = 0) →
      (∫q,G q∂μ)^2≤C*κ/r*(∫q,G q^2∂μ):=by
  obtain ⟨C,hC,hMass⟩:=increment_physical_support_mass n
  refine ⟨C,hC,?_⟩
  intro μ _ P hP hPS r κ hr hr8 hκ hGrowth G hG hSupp
  have h1:MemLp (fun _:LocalAmbient n=>(1:ℝ)) 2 (μ.restrict P):=memLp_const _
  have hG':MemLp G 2 (μ.restrict P):=hG.mono_measure Measure.restrict_le_self
  have h:=increment_integral_mul_Cauchy hG' h1
  have hGInt:(∫q in P,G q∂μ)=∫q,G q∂μ:=
    setIntegral_eq_integral_of_forall_compl_eq_zero hSupp
  have hGSq:(∫q in P,G q^2∂μ)=∫q,G q^2∂μ:=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq=>by rw [hSupp q hq];norm_num)
  simp only [mul_one,one_pow,setIntegral_const,smul_eq_mul,mul_one,hGInt,hGSq] at h
  change ‖∫q,G q∂μ‖≤Real.sqrt (∫q,G q^2∂μ)*Real.sqrt (μ.real P) at h
  have hsq:=pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun q=>sq_nonneg _),Real.sq_sqrt (show 0≤μ.real P from ENNReal.toReal_nonneg),Real.norm_eq_abs,sq_abs] at hsq
  exact hsq.trans (by rw [mul_comm (C*κ/r)]; exact mul_le_mul_of_nonneg_left (hMass μ P hP hPS r κ hr hr8 hκ hGrowth) (integral_nonneg fun q=>sq_nonneg _))

end YauGap.Rotation
