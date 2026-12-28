module
public import YauGap.Rotation.ProfileTangentialDualListBudget

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Actual compact scalar Green profile vector, with the signed kernel.
Its pointwise Euclidean norm is bounded by the positive absolute row,
without multiplying by the number of profiles. -/
theorem profilePotentialList_bound {M U:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D κ A:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hκ:0≤κ)(hA:0≤A)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (χ f:V→ℝ)(hχ:Continuous χ)(hf:Continuous f)
    {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ)(hΦ:∀m,Continuous (Φ m))
    (hList:∀s,(∑m∈J,(Φ m s)^2)≤1)
    (hχA:∀y∈M,|χ y|≤A)(hSupp:∀y∈M,y∉U→χ y=0)
    {x:V}(hx:‖x‖=1)
    (hRow:∀s,0<s→s≤t→((surfaceMeasure M).restrict U) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    Real.sqrt (∑m∈J,(wedgeActualPotential M weight t k (fun y=>χ y*Φ m (f y)) x)^2)≤
      A*D*(2*(2:ℝ)^(n-1)*κ*t):=by
  let μ:Measure V:=(surfaceMeasure M).restrict U
  let K:=wedgeActualGreen weight t k x
  let a (m:ι):ℝ:=wedgeActualPotential M weight t k (fun y=>χ y*Φ m (f y)) x
  let S₀:ℝ:=∑m∈J,(a m)^2
  have hS₀:0≤S₀:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hKI:Integrable K μ:=surface_divergence_kernel_integrable hM hn hw ht htπ hD hκ hI hK x hx hRow
  have hMe:∀ᵐ y∂μ,y∈M:=ae_restrict_of_ae
    (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)
  have hne:∀ᵐ y∂μ,y≠x:=ae_restrict_of_ae (μ:=surfaceMeasure M) (by
    rw [ae_iff];simpa using Absorption.surfaceMeasure_singleton (by omega:0<n) M x)
  have hRowI:(∫ y,|K y|∂μ)≤D*(2*(2:ℝ)^(n-1)*κ*t):=by
    have hR:=surfaceDivergence_order_row_real μ (n-1) ht hκ x (fun s hs hst=>by
      simpa only [Nat.sub_add_cancel (by omega:1≤n)] using hRow s hs hst)
    have hRi:=surfaceDivergence_order_row_integrable μ (n-1) ht hκ x (fun s hs hst=>by
      simpa only [Nat.sub_add_cancel (by omega:1≤n)] using hRow s hs hst)
    calc
      _≤∫ y,D*(rootWedgeMetricTruncated (n-1) t x y).toReal∂μ:=by
        apply integral_mono_ae hKI.abs (hRi.const_mul D)
        filter_upwards [hMe,hne] with y hy hxy
        exact surfaceDivergence_kernel_metric_bound hM hn hD hK hx hy hxy.symm
      _=_* (∫ y,(rootWedgeMetricTruncated (n-1) t x y).toReal∂μ):=by rw [integral_const_mul]
      _≤_:=mul_le_mul_of_nonneg_left hR hD
  have hEq(m:ι):a m=∫y,χ y*Φ m (f y)*K y∂μ:=by
    unfold a wedgeActualPotential
    rw [←setIntegral_eq_integral_of_ae_compl_eq_zero (s:=U)]
    · apply integral_congr_ae
      exact ae_of_all _ fun y=>by
        change χ y*Φ m (f y)*wedgeActualGreen weight t k y x=_
        rw [show wedgeActualGreen weight t k y x=K y by unfold K wedgeActualGreen;rw [real_inner_comm]]
    · filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy hU
      simp [hSupp y hy hU]
  have hWint(g:V→ℝ)(hg:Continuous g):Integrable (fun y=>g y*K y) μ:=by
    obtain ⟨B,hB⟩:=(hM.1.image_of_continuousOn hg.continuousOn.norm).bddAbove
    apply Integrable.mono' (hKI.norm.const_mul (max 0 B)) (hg.aestronglyMeasurable.mul hKI.aestronglyMeasurable)
    filter_upwards [hMe] with y hy
    change ‖g y*K y‖≤max 0 B*‖K y‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hB ⟨y,hy,rfl⟩).trans (le_max_right _ _)) (norm_nonneg _)
  have hInt(m:ι):Integrable (fun y=>a m*(χ y*Φ m (f y)*K y)) μ:=by
    exact (hWint _ (hχ.mul ((hΦ m).comp hf))).const_mul _
  have hSInt:S₀=∫ y,∑m∈J,a m*(χ y*Φ m (f y)*K y)∂μ:=by
    rw [integral_finsetSum _ (fun m _=>hInt m)]
    unfold S₀
    apply Finset.sum_congr rfl
    intro m _
    rw [pow_two,integral_const_mul,←hEq m]
  have hpt(y:V)(hy:y∈M):(∑m∈J,a m*(χ y*Φ m (f y)*K y))≤Real.sqrt S₀*A*|K y|:=by
    calc
      _≤∑m∈J,|a m| * (|χ y| * |Φ m (f y)| * |K y|):=Finset.sum_le_sum fun m _=>by
        rw [←abs_mul,←abs_mul,←abs_mul];exact le_abs_self _
      _=|χ y| * |K y| * (∑m∈J,|a m| * |Φ m (f y)|):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _;ring
      _≤|χ y| * |K y| * (Real.sqrt S₀*1):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hC:=Real.sum_mul_le_sqrt_mul_sqrt J (fun m=>|a m|) (fun m=>|Φ m (f y)|)
        simp_rw [sq_abs] at hC
        exact hC.trans (mul_le_mul_of_nonneg_left (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hList (f y))) (Real.sqrt_nonneg _))
      _≤_:=by
        rw [mul_one]
        nlinarith only [mul_le_mul_of_nonneg_right (hχA y hy) (mul_nonneg (abs_nonneg (K y)) (Real.sqrt_nonneg S₀))]
  have hSbd:S₀≤Real.sqrt S₀*(A*D*(2*(2:ℝ)^(n-1)*κ*t)):=by
    calc
      S₀=∫ y,∑m∈J,a m*(χ y*Φ m (f y)*K y)∂μ:=hSInt
      _≤∫ y,Real.sqrt S₀*A*|K y|∂μ:=integral_mono_ae
        (integrable_finsetSum J (fun m _=>hInt m)) (hKI.abs.const_mul _) (hMe.mono hpt)
      _=Real.sqrt S₀*A*(∫ y,|K y|∂μ):=by rw [integral_const_mul]
      _≤_:= (mul_le_mul_of_nonneg_left hRowI (by positivity)).trans_eq (by ring)
  change Real.sqrt S₀≤_
  by_cases hS:S₀=0
  · rw [hS,Real.sqrt_zero];positivity
  · have hp:0<Real.sqrt S₀:=Real.sqrt_pos.2 (lt_of_le_of_ne hS₀ (Ne.symm hS))
    apply (mul_le_mul_iff_left₀ hp).mp
    calc
      Real.sqrt S₀*Real.sqrt S₀=S₀:=by rw [←pow_two,Real.sq_sqrt hS₀]
      _≤_:=hSbd.trans_eq (mul_comm _ _)

/-- Actual positive physical area scale and local row κ=Rσ/r
give the exact third profile estimate, uniformly at every sphere pole. -/
theorem profilePotentialList_physical_bound {M U:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c weight r b D R σ A:ℝ}{k:ℝ→ℝ}(hc:0<c)(hw:0<weight)(hr:0<r)(hb:0<b)(htπ:b*r≤π/2)
    (hD:0≤D)(hR:0≤R)(hσ:0<σ)(hA:0≤A)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 (b*r)))
    (hK:∀ l∈Ioo 0 (b*r),|radialCompactGreen n weight (b*r) k l|≤D*l^(1-(n:ℝ)))
    (χ f:V→ℝ)(hχ:Continuous χ)(hf:Continuous f)
    {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ)(hΦ:∀m,Continuous (Φ m))
    (hList:∀s,(∑m∈J,(Φ m s)^2)≤1)
    (hχA:∀y∈M,|χ y|≤A)(hSupp:∀y∈M,y∉U→χ y=0)
    (hRow:∀x s,0<s→s≤b*r→((ENNReal.ofReal c•surfaceMeasure M).restrict U) (ball x s)≤
      ENNReal.ofReal (((R*σ)/r)*s^n)):
    ∀x:V,‖x‖=1→
      Real.sqrt (∑m∈J,(c*wedgeActualPotential M weight (b*r) k (fun y=>χ y*Φ m (f y)) x)^2)≤
        (A*D*2*(2:ℝ)^(n-1)*R)*b*σ:=by
  intro x hx
  have hκ:0≤(R*σ/r)/c:=by positivity
  have hRow₀ s (hs:0<s)(hst:s≤b*r):((surfaceMeasure M).restrict U) (ball x s)≤
      ENNReal.ofReal (((R*σ/r)/c)*s^n):=by
    have hh:=hRow x s hs hst
    rw [Measure.restrict_smul,Measure.smul_apply] at hh
    have he:ENNReal.ofReal c*ENNReal.ofReal (((R*σ/r)/c)*s^n)=ENNReal.ofReal (((R*σ)/r)*s^n):=by
      rw [←ENNReal.ofReal_mul hc.le];congr 1;field_simp [hc.ne',hr.ne']
    rw [←he] at hh
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp hh
  have h:=profilePotentialList_bound hM hn hw (mul_pos hb hr) htπ hD hκ hA hI hK
    χ f hχ hf J Φ hΦ hList hχA hSupp hx hRow₀
  simp_rw [mul_pow,←Finset.mul_sum,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le]
  refine (mul_le_mul_of_nonneg_left h hc.le).trans_eq ?_
  field_simp [hc.ne',hr.ne'] <;> ring

end YauGap.Rotation
