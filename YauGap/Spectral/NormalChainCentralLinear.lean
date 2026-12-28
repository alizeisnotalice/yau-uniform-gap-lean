module

public import YauGap.Spectral.NormalChainCentralData
public import YauGap.Spectral.NormalChainTests

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent YauGap.Hodge

namespace YauGap.Spectral

variable {n : ℕ}
local notation "S" => BesselTraceSphere (E (n+2))

/-- Both literal limiting linear tests. The shared cross term is obtained
from the same physical two neighboring continuous chamber solutions,
not assumed to be the limiting identity. -/
theorem normal_chain_central_linear_tests (hn : 0<n)
    (M : ℕ → Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (c : ∀ i,Separation.Round n → Bool) (hc : ∀ i,Separation.GlobalSides (Separation.wall (M i)) (c i))
    (r : ℕ → ℝ) (hr : ∀ i,0<r i)
    (g q u : ∀ i,testSpace (hM i))
    (P : ∀ i,NormalChainPhysicalPair (hM i) (hc i) (r i) (g i) (q i))
    (Q : ∀ i,NormalChainPhysicalPair (hM i) (hc i) (r i) (q i) (u i))
    (F : Lp ℝ 2 (sideMeasure (unitSphere n))) (G : Lp (E (n+2)) 2 (sideMeasure (unitSphere n)))
    (hF : Tendsto (fun i=>normalChainFullValue (normalChainBulkJet (hM i) (r i) (u i)) (Q i).d) atTop (𝓝 F))
    (hG : ∀ z : Lp (E (n+2)) 2 (sideMeasure (unitSphere n)),
      Tendsto (fun i=>⟪sideGradientL2 (unitSphere n) (normalChainBulkJet (hM i) (r i) (q i)).val,z⟫_ℝ) atTop (𝓝 ⟪G,z⟫_ℝ))
    (hH : Tendsto (fun i=>2*B (hM i) (g i) (q i)) atTop (𝓝 0))
    (hA : Tendsto (fun i=>B (hM i) (q i) (q i)) atTop (𝓝 0))
    (K L J : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hK' : ∀ i,‖sideGradientL2 (unitSphere n) (normalChainBulkJet (hM i) (r i) (q i)).val‖ ≤ K)
    (hL' : ∀ i,(∫ y,((Q i).v y)^2 ∂sphereVolume n)+(Q i).bulkEnergy.real univ ≤ L)
    (hJ : ∀ i,dirichletEnergy (M i) (Q i).a+∫ y,((Q i).a y)^2 ∂surfaceMeasure (M i) ≤ J)
    (z om : Measure S) [IsFiniteMeasure z] [IsFiniteMeasure om]
    (m : SignedMeasure S)
    (hz : NormalChainWeakMeasure (fun i=>normalChainPhysicalArea (Q i)) z)
    (hom : NormalChainWeakMeasure (fun i=>normalChainPhysicalAreaGradient (Q i)) om)
    (hm : ∀ f:S → ℝ,Continuous f → (∃ C:ℝ,∀ y,|f y| ≤ C) → 
      Tendsto (fun i=>∫ᵛ y,f y ∂•normalChainPhysicalMixedMeasure (P i) (Q i)) atTop (𝓝 (∫ᵛ y,f y ∂•m))) :
    ∀ φ:E (n+2) → ℝ,ContDiff ℝ ∞ φ → ∃ cross:ℝ,
      (∫ᵛ y:S,φ y.val ∂•m)=(∫ y:S,φ y.val ∂z)-cross ∧
      (∫ y:S,φ y.val ∂om)=(n:ℝ)/2*(∫ y:S,φ y.val ∂z)-(n:ℝ)*cross := by
  intro φ hφ
  let Y := roundGradient φ
  have hY := normal_chain_round_gradient_smooth φ hφ
  have hYt (y:E (n+2)) (hy:‖y‖=1) : ⟪y,Y y⟫_ℝ=0 := inner_sphereProjectedGradient_position hy
  obtain ⟨Cφ,hCφ⟩ := (isCompact_sphere (0:E (n+2)) 1).exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hGradC : Continuous (gradient φ) := continuous_iff_continuousAt.mpr fun y=>
    (contDiffAt_sphereGradient_of_contDiffAt (hφ.contDiffAt (x:=y))).continuousAt
  obtain ⟨Dφ,hDφ⟩ := (isCompact_sphere (0:E (n+2)) 1).exists_bound_of_continuousOn hGradC.continuousOn
  obtain ⟨CY,hCY⟩ := (isCompact_sphere (0:E (n+2)) 1).exists_bound_of_continuousOn hY.continuous.continuousOn
  let C := max 0 (max Cφ Dφ)
  have hφB (i:ℕ) : ∀ᵐ y ∂surfaceMeasure (M i), |φ y| ≤ C :=
    (normal_chain_surface_support (hM i)).mono fun y hy=>
      (by simpa only [Real.norm_eq_abs] using (hCφ y hy).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hgradB (i:ℕ) : ∀ᵐ y ∂surfaceMeasure (M i),‖surfaceGradient (M i) φ y‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure (E (n+2)))) (hM i).1.measurableSet] with y hy
    have hyS : y ∈ sphere (0:E (n+2)) 1 := by simpa only [mem_sphere,dist_zero_right] using (hM i).2.2.1 y hy
    exact (surfaceTangent_norm_le (hM i) hy (gradient φ y)).trans
      ((hDφ y hyS).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let φS : S → ℝ := fun y=>φ y.val
  have hφS : Continuous φS := hφ.continuous.comp continuous_subtypeVal
  have hφSB : ∀ y:S,|φS y| ≤ Cφ := fun y=>by simpa only [Real.norm_eq_abs] using hCφ y y.property
  have hZ := hz φS hφS ⟨Cφ,hφSB⟩
  have hO := hom φS hφS ⟨Cφ,hφSB⟩
  have hM' := hm φS hφS ⟨Cφ,hφSB⟩
  let cross := ∫ y,F y*⟪G y,Y y⟫_ℝ ∂sphereVolume n
  let ci i := ∫ y,(Q i).v y*⟪(P i).bulkGradient y,Y y⟫_ℝ ∂sphereVolume n
  have hYB : ∀ᵐ y ∂sideMeasure (unitSphere n),‖Y y‖ ≤ max 0 CY := by
    rw [sideMeasure_unitSphere,bessel_trace_sphere_volume_eq]
    exact (ae_restrict_mem isClosed_sphere.measurableSet).mono fun y hy=>(hCY y hy).trans (le_max_right _ _)
  have hC' := normal_chain_strong_weak_product (sideMeasure (unitSphere n)) _ F _ G Y
    hY.continuous.aestronglyMeasurable (max 0 CY) K (le_max_left _ _) hK hYB hF hG hK'
  have hCi : Tendsto ci atTop (𝓝 cross) := by
    have he (i:ℕ) : ci i = ∫ y,normalChainFullValue (normalChainBulkJet (hM i) (r i) (u i)) (Q i).d y*
        ⟪sideGradientL2 (unitSphere n) (normalChainBulkJet (hM i) (r i) (q i)).val y,Y y⟫_ℝ ∂sideMeasure (unitSphere n) := by
      change (∫ y,(Q i).v y*⟪(P i).bulkGradient y,Y y⟫_ℝ ∂sphereVolume n)=_
      let T y := normalChainFullValue (normalChainBulkJet (hM i) (r i) (u i)) (Q i).d y*
        ⟪sideGradientL2 (unitSphere n) (normalChainBulkJet (hM i) (r i) (q i)).val y,Y y⟫_ℝ
      calc
        _ = ∫ y,T y ∂sphereVolume n := by
          apply integral_congr_ae
          filter_upwards [normal_chain_physical_full_value_ae (Q i),(P i).gradientRep] with y hy hgy
          dsimp [T]
          rw [hy,hgy]
          rfl
        _ = _ := congrArg (fun ν=>∫ y,T y ∂ν) (sideMeasure_unitSphere n).symm
    have hCross : (∫ y,F y*⟪G y,Y y⟫_ℝ ∂sideMeasure (unitSphere n))=cross :=
      congrArg (fun ν=>∫ y,F y*⟪G y,Y y⟫_ℝ ∂ν) (sideMeasure_unitSphere n)
    exact hCross ▸ (hC'.congr fun i=>(he i).symm)
  have hCP := normal_chain_chainpair_limit M hM c hc r hr g q q u P Q Y hY hYt F G hF hG hH K L hK hL hK' hL'
  let bi i := ∫ y,(Q i).a y*⟪surfaceGradient (M i) (Q i).a y,surfaceGradient (M i) φ y⟫_ℝ ∂surfaceMeasure (M i)
  have hBi : Tendsto bi atTop (𝓝 ((n:ℝ)*cross)) := by
    apply hCP.congr
    intro i
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure (E (n+2)))) (hM i).1.measurableSet] with y hy
    have hGrad := surfaceGradient_congr (hM i).2.2.2.1 ((P i).hb.differentiable (by simp)) ((Q i).ha.differentiable (by simp))
      (normal_chain_shared_trace (P i) (Q i))
    change (Q i).a y*⟪surfaceGradient (M i) (P i).b y,Y y⟫_ℝ=_
    rw [hGrad hy]
    exact congrArg (fun t:ℝ=>(Q i).a y*t) (normal_chain_surface_round_test (hM i) (Q i).a φ hy).symm
  have hRes := normal_chain_actual_intrinsic_residual hn M hM q (fun i=>(Q i).a) (fun i=>(Q i).ha)
    (fun i=>(Q i).aRep) hA J hJ φ hφ C hφB hgradB
  have hBulk (i:ℕ) : (∫ᵛ y:S,φS y ∂•normalChainPhysicalMixedMeasure (P i) (Q i))+ci i =
      ∫ y:S,φS y ∂normalChainPhysicalArea (Q i) := by
    rw [normal_chain_physical_mixed_test (P i) (Q i) φ hφ.continuous.measurable Cφ hφSB,
      normal_chain_physical_area_test (Q i) φ hφ.continuous.measurable]
    have h := normal_chain_physical_product_test (P i) (Q i) (hr i) φ hφ
    have he : (∫ y,φ y*(P i).b y*(Q i).a y ∂surfaceMeasure (M i))=
      ∫ y,φ y*((Q i).a y)^2 ∂surfaceMeasure (M i) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure (E (n+2)))) (hM i).1.measurableSet] with y hy
      change φ y*(P i).b y*(Q i).a y=_
      rw [normal_chain_shared_trace (P i) (Q i) hy,pow_two,mul_assoc]
    rw [he] at h
    have hCross : (∫ y,(Q i).v y*⟪(P i).bulkGradient y,gradient φ y⟫_ℝ ∂sphereVolume n)=ci i :=
      integral_congr_ae ((normal_chain_bulk_round_test (P i) φ).mono fun y hy=>congrArg (fun t:ℝ=>(Q i).v y*t) hy)
    have hI₁ : Integrable (fun y=>φ y*⟪(P i).bulkGradient y,(Q i).bulkGradient y⟫_ℝ) (sphereVolume n) := by
      have hh := normal_chain_physical_gradient_inner_integrable (P i) (Q i)
      apply (hh.norm.const_mul Cφ).mono' (hφ.continuous.aestronglyMeasurable.mul hh.aestronglyMeasurable)
      have hAE : ∀ᵐ y ∂sphereVolume n,y ∈ sphere (0:E (n+2)) 1 := by
        rw [bessel_trace_sphere_volume_eq];exact ae_restrict_mem isClosed_sphere.measurableSet
      filter_upwards [hAE] with y hy
      change ‖φ y*⟪(P i).bulkGradient y,(Q i).bulkGradient y⟫_ℝ‖ ≤ _
      rw [norm_mul];exact mul_le_mul_of_nonneg_right (hCφ y hy) (norm_nonneg _)
    have hV : MemLp (Q i).v 2 (sphereVolume n) :=
      (normal_chain_full_value_memLp _ _).ae_eq (normal_chain_physical_full_value_ae (Q i))
    have hMul := (hV.norm.integrable_mul (P i).bulk_gradient_memLp.norm).const_mul Dφ
    have hI₂ : Integrable (fun y=>(Q i).v y*⟪(P i).bulkGradient y,gradient φ y⟫_ℝ) (sphereVolume n) := by
      refine hMul.mono' ((Q i).vContinuous.aestronglyMeasurable.mul ((P i).bulkGradient_measurable.inner hGradC.aestronglyMeasurable)) ?_
      have hAE : ∀ᵐ y ∂sphereVolume n,y ∈ sphere (0:E (n+2)) 1 := by
        rw [bessel_trace_sphere_volume_eq];exact ae_restrict_mem isClosed_sphere.measurableSet
      filter_upwards [hAE] with y hy
      change ‖(Q i).v y*⟪(P i).bulkGradient y,gradient φ y⟫_ℝ‖ ≤ Dφ*(‖(Q i).v y‖*‖(P i).bulkGradient y‖)
      rw [norm_mul]
      calc
        _  ≤  ‖(Q i).v y‖*(‖(P i).bulkGradient y‖*‖gradient φ y‖) :=
          mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm ((P i).bulkGradient y) (gradient φ y)) (norm_nonneg _)
        _  ≤  _ := by rw [← mul_assoc,mul_comm Dφ];exact mul_le_mul_of_nonneg_left (hDφ y hy) (by positivity)
    rw [integral_add hI₁ hI₂,hCross] at h
    exact h
  have hmEq := tendsto_nhds_unique ((hM'.add hCi).congr hBulk) hZ
  refine ⟨cross,by linarith only [hmEq],?_⟩
  have hRes' := (hO.add hBi).sub ((tendsto_const_nhds (x:=(n:ℝ)/2)).mul hZ)
  have he (i:ℕ) :
      (∫ y:S,φS y ∂normalChainPhysicalAreaGradient (Q i))+bi i-
      (n:ℝ)/2*(∫ y:S,φS y ∂normalChainPhysicalArea (Q i)) =
      thresholdForm (M i) (fun y=>φ y*(Q i).a y) (Q i).a := by
    rw [normal_chain_physical_area_gradient_test (Q i) φ hφ.continuous.measurable,
      normal_chain_physical_area_test (Q i) φ hφ.continuous.measurable,
      normal_chain_intrinsic_product_identity (hM i) (Q i).a φ (Q i).ha hφ]
    congr 1
    have hI₁ : Integrable (fun y=>φ y*‖surfaceGradient (M i) (Q i).a y‖^2) (surfaceMeasure (M i)) :=
      surface_integrable_of_continuousOn (hM i) (hφ.continuous.continuousOn.mul
        ((continuousOn_surfaceGradient (hM i).2.2.2.1 ((Q i).ha.of_le (by simp))).norm.pow 2))
    have hI₂ : Integrable (fun y=>(Q i).a y*⟪surfaceGradient (M i) (Q i).a y,surfaceGradient (M i) φ y⟫_ℝ) (surfaceMeasure (M i)) :=
      surface_integrable_of_continuousOn (hM i) ((Q i).ha.continuous.continuousOn.mul
        ((continuousOn_surfaceGradient (hM i).2.2.2.1 ((Q i).ha.of_le (by simp))).inner
          (continuousOn_surfaceGradient (hM i).2.2.2.1 (hφ.of_le (by simp)))))
    exact (integral_add hI₁ hI₂).symm
  have hEq := tendsto_nhds_unique (hRes'.congr he) hRes
  linarith only [hEq]

end YauGap.Spectral
