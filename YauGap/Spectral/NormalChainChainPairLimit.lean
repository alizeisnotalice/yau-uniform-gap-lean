module

public import YauGap.Spectral.NormalChainFullValue

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent YauGap.Hodge

namespace YauGap.Spectral

variable {n : ℕ}

theorem normal_chain_smooth_field_energy_bound (Y : E (n+2)→E (n+2)) (hY : ContDiff ℝ ∞ Y) :
    ∃ C : ℝ,0≤C ∧ ∀ y,‖y‖=1→covariantEnergy Y y≤C ∧ ‖radialTangentField Y y‖^2≤C := by
  let S := sphere (0:E (n+2)) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hCont (y : E (n+2)) (hy : y∈S) : ContDiffAt ℝ ∞ (radialTangentField Y) y := by
    have hy₁ : ‖y‖=1 := by simpa [S] using hy
    apply contDiffAt_radialTangentField (by intro h; simp [h] at hy₁)
    exact hY.contDiffAt
  have hCov : ContinuousOn (covariantEnergy Y) S := by
    intro y hy
    have hEq : covariantEnergy Y = fun y=>‖covariantCoordinates (covariantDerivative Y y)‖^2 :=
      funext fun y=>(covariantCoordinates_norm_sq _).symm
    rw [hEq]
    exact ((continuousAt_covariantCoordinates_local (hCont y hy)).norm.pow 2).continuousWithinAt
  have hRad : ContinuousOn (fun y=>‖radialTangentField Y y‖^2) S :=
    fun y hy=>((hCont y hy).continuousAt.norm.pow 2).continuousWithinAt
  obtain ⟨C₁,hC₁⟩ := hS.exists_bound_of_continuousOn hCov
  obtain ⟨C₂,hC₂⟩ := hS.exists_bound_of_continuousOn hRad
  refine ⟨max 0 (max C₁ C₂),le_max_left _ _,fun y hy=>?_⟩
  have hy' : y∈S := by simpa [S] using hy
  exact ⟨(le_abs_self _).trans ((hC₁ y hy').trans ((le_max_left _ _).trans (le_max_right _ _))),
    (le_abs_self _).trans ((hC₂ y hy').trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

/-- The exact chainpair passes to the actual weak bulk gradients and
strong scalar values. The regular Hessian goes to zero by its real
Reilly energy, and the product-test bound is on actual chambers. -/
theorem normal_chain_chainpair_limit
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (c : ∀ i,Separation.Round n→Bool)
    (hc : ∀ i,Separation.GlobalSides (Separation.wall (M i)) (c i))
    (r : ℕ→ℝ) (hr : ∀ i,0<r i)
    (g q u v : ∀ i,testSpace (hM i))
    (P : ∀ i,NormalChainPhysicalPair (hM i) (hc i) (r i) (g i) (q i))
    (Q : ∀ i,NormalChainPhysicalPair (hM i) (hc i) (r i) (u i) (v i))
    (Y : E (n+2)→E (n+2)) (hY : ContDiff ℝ ∞ Y)
    (hYt : ∀ y,‖y‖=1→⟪y,Y y⟫_ℝ=0)
    (F : Lp ℝ 2 (sideMeasure (unitSphere n))) (G : Lp (E (n+2)) 2 (sideMeasure (unitSphere n)))
    (hF : Tendsto (fun i=>normalChainFullValue (normalChainBulkJet (hM i) (r i) (v i)) (Q i).d) atTop (𝓝 F))
    (hG : ∀ z : Lp (E (n+2)) 2 (sideMeasure (unitSphere n)),
      Tendsto (fun i=>⟪sideGradientL2 (unitSphere n) (normalChainBulkJet (hM i) (r i) (q i)).val,z⟫_ℝ) atTop (𝓝 ⟪G,z⟫_ℝ))
    (hH : Tendsto (fun i=>2*B (hM i) (g i) (q i)) atTop (𝓝 0))
    (K L : ℝ) (hK : 0≤K) (hL : 0≤L)
    (hK' : ∀ i,‖sideGradientL2 (unitSphere n) (normalChainBulkJet (hM i) (r i) (q i)).val‖≤K)
    (hL' : ∀ i,(∫ y,((Q i).v y)^2 ∂sphereVolume n)+(Q i).bulkEnergy.real univ≤L) :
    Tendsto (fun i=>∫ y,(Q i).a y*⟪surfaceGradient (M i) (P i).b y,Y y⟫_ℝ ∂surfaceMeasure (M i))
      atTop (𝓝 ((n:ℝ)*(∫ y,F y*⟪G y,Y y⟫_ℝ ∂sphereVolume n))) := by
  obtain ⟨C,hC,hCY⟩ := normal_chain_smooth_field_energy_bound Y hY
  let T (i : ℕ) := ∫ y,glueSphereRegions (M i) (c i)
    (fun s z=>covariantTensorPair (gradient ((P i).f s)) (fun p=>(Q i).f s p • Y p) z) y ∂sphereVolume n
  have hT : Tendsto T atTop (𝓝 0) := by
    have hS := Real.continuous_sqrt.continuousAt.tendsto.comp hH
    have hU : Tendsto (fun i=>Real.sqrt (2*B (hM i) (g i) (q i))*Real.sqrt (2*C*L)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Real.sqrt_zero,zero_mul] using hS.mul tendsto_const_nhds
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _=>norm_nonneg _) (fun i=>?_) hU
    rw [Real.norm_eq_abs]
    exact ((P i).chainpair_error_budget (Q i) Y hY C hC hCY).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hL' i) (by positivity)))
        (Real.sqrt_nonneg _))
  obtain ⟨A,hA⟩ := (isCompact_sphere (0:E (n+2)) 1).exists_bound_of_continuousOn hY.continuous.continuousOn
  let K' := max 0 A
  have hYB : ∀ᵐ y ∂sideMeasure (unitSphere n),‖Y y‖≤K' := by
    rw [sideMeasure_unitSphere,bessel_trace_sphere_volume_eq]
    exact (ae_restrict_mem isClosed_sphere.measurableSet).mono fun y hy=>(hA y hy).trans (le_max_right _ _)
  have hSW := normal_chain_strong_weak_product (sideMeasure (unitSphere n))
    _ F _ G Y hY.continuous.aestronglyMeasurable K' K (le_max_left _ _) hK hYB hF hG hK'
  have he (i : ℕ) :
      (∫ y,normalChainFullValue (normalChainBulkJet (hM i) (r i) (v i)) (Q i).d y *
        ⟪sideGradientL2 (unitSphere n) (normalChainBulkJet (hM i) (r i) (q i)).val y,Y y⟫_ℝ
          ∂sideMeasure (unitSphere n)) =
      ∫ y,(Q i).v y*⟪sideGradientL2 (unitSphere n) (normalChainBulkJet (hM i) (r i) (q i)).val y,Y y⟫_ℝ
          ∂sphereVolume n := by
    calc
      _ = ∫ y,(Q i).v y*⟪sideGradientL2 (unitSphere n) (normalChainBulkJet (hM i) (r i) (q i)).val y,Y y⟫_ℝ
          ∂sideMeasure (unitSphere n) :=
        integral_congr_ae (((normal_chain_physical_full_value_ae (Q i)).filter_mono (ae_mono (le_of_eq (sideMeasure_unitSphere n)))).mono
          fun y hy=>by change _*⟪_,Y y⟫_ℝ=_*⟪_,Y y⟫_ℝ; rw [hy])
      _ = _ := congrArg (fun μ=>∫ y,(Q i).v y*
        ⟪sideGradientL2 (unitSphere n) (normalChainBulkJet (hM i) (r i) (q i)).val y,Y y⟫_ℝ ∂μ)
        (sideMeasure_unitSphere n)
  have he' : (∫ y,F y*⟪G y,Y y⟫_ℝ ∂sideMeasure (unitSphere n)) =
      ∫ y,F y*⟪G y,Y y⟫_ℝ ∂sphereVolume n :=
    congrArg (fun μ=>∫ y,F y*⟪G y,Y y⟫_ℝ ∂μ) (sideMeasure_unitSphere n)
  simp_rw [he,he'] at hSW
  have h := hT.add ((tendsto_const_nhds (x:=(n:ℝ))).mul hSW)
  simpa only [zero_add,← normal_chain_physical_chainpair (hM _) (hc _) (hr _) (P _) (Q _) Y hY hYt,T] using h

end YauGap.Spectral
