module

public import YauGap.Spectral.NormalChainCentralLinear
public import YauGap.Spectral.NormalChainCubic
public import YauGap.Spectral.NormalChainMovingFull

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ}
local notation "S" => BesselTraceSphere (E (n+2))

theorem normal_chain_density_pull_supported (μ:Measure (E (n+2)))
    (hSup : ∀ᵐ y ∂μ,y ∈ sphere 0 1) (f:E (n+2) → ℝ) :
    normalChainDensity (normalChainSphericalMeasure μ) (fun y:S=>f y.val)=
      normalChainSphericalMeasure (normalChainDensity μ f) := by
  let e : S → E (n+2) := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet
  have hPres : MeasurePreserving e (normalChainSphericalMeasure μ) μ :=
    ⟨he.measurable,normal_chain_spherical_measure_map μ hSup⟩
  ext A hA
  change (normalChainDensity (normalChainSphericalMeasure μ) (fun y:S=>f y.val)) A=
    (Measure.comap e (normalChainDensity μ f)) A
  rw [Measure.comap_apply _ he.injective (fun s hs=>he.measurableSet_image' hs) _ hA,
    normalChainDensity,normalChainDensity,withDensity_apply _ hA,withDensity_apply _ (he.measurableSet_image' hA)]
  exact hPres.setLIntegral_comp_emb he (fun y=>ENNReal.ofReal (f y)) A

/-- Both physical cubic tests pass to the actual weak measures using
moving-measure convergence on the true sphere. All the multipliers
are bounded smooth/continuous truncations of the cubic. -/
theorem normal_chain_central_zero_moments (hn : 0<n)
    (M : ℕ → Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (c : ∀ i,Separation.Round n → Bool) (hc : ∀ i,Separation.GlobalSides (Separation.wall (M i)) (c i))
    (r : ℕ → ℝ) (hr : ∀ i,0<r i)
    (g q u : ∀ i,testSpace (hM i))
    (P : ∀ i,NormalChainPhysicalPair (hM i) (hc i) (r i) (g i) (q i))
    (Q : ∀ i,NormalChainPhysicalPair (hM i) (hc i) (r i) (q i) (u i))
    (z om η : Measure S) [IsFiniteMeasure z] [IsFiniteMeasure om] [IsFiniteMeasure η]
    (m : SignedMeasure S) [IsFiniteMeasure m.variation]
    (hz : NormalChainWeakMeasure (fun i=>normalChainPhysicalArea (Q i)) z)
    (hη : NormalChainWeakMeasure (fun i=>normalChainSphericalMeasure (Q i).bulkEnergy) η)
    (hm : ∀ f:S → ℝ,Continuous f  →  (∃  C:ℝ,∀ y,|f y| ≤ C)  → 
      Tendsto (fun i=>∫ᵛ y,f y ∂•normalChainPhysicalMixedMeasure (P i) (Q i)) atTop (𝓝 (∫ᵛ y,f y ∂•m)))
    (A L B : ℝ≥0∞) (hA : A≠⊤) (hL:L≠⊤) (hB:B≠⊤)
    (hMassA : ∀ i,(normalChainSphericalMeasure (P i).bulkEnergy+normalChainSphericalMeasure (Q i).bulkEnergy) univ  ≤  A)
    (hMassL : ∀ i,normalChainSphericalMeasure (Q i).bulkEnergy univ  ≤  L)
    (hMassB : ∀ i,normalChainPhysicalArea (Q i) univ  ≤  B)
    (K:ℝ) (hK : ∀ i,‖embed (hM i) (u i)‖  ≤  K)
    (W:E (n+2) → ℝ) (hW:Continuous W)
    (hMoveP : MovingInMeasure (fun i=>normalChainSphericalMeasure (P i).bulkEnergy)
      (fun i (y:S)=>(Q i).v y.val) (fun y=>W y.val))
    (hMoveQ : MovingInMeasure (fun i=>normalChainSphericalMeasure (Q i).bulkEnergy)
      (fun i (y:S)=>(Q i).v y.val) (fun y=>W y.val))
    (hMoveZ : MovingInMeasure (fun i=>normalChainPhysicalArea (Q i))
      (fun i (y:S)=>(Q i).v y.val) (fun y=>W y.val))
    (hLinear : ∀ φ:E (n+2) → ℝ,ContDiff ℝ ∞ φ  →  ∃  cross:ℝ,
      (∫ᵛ y:S,φ y.val ∂•m)=(∫ y:S,φ y.val ∂z)-cross ∧
      (∫ y:S,φ y.val ∂om)=(n:ℝ)/2*(∫ y:S,φ y.val ∂z)-(n:ℝ)*cross) :
    (∫ y:S,(W y.val)^2 ∂η)=0 := by
  let W' : S → ℝ := fun y=>W y.val
  let w i (y:S) := (Q i).v y.val
  have hW' : Continuous W' := hW.comp continuous_subtypeVal
  have hw (i:ℕ) : Measurable (w i) := ((Q i).vContinuous.comp continuous_subtypeVal).measurable
  obtain ⟨R,hR0⟩ := isCompact_univ.exists_bound_of_continuousOn hW'.continuousOn
  let R' := max 0 R
  have hR : ∀ y:S,|W' y| ≤ R' := fun y=>by simpa only [Real.norm_eq_abs] using (hR0 y (mem_univ y)).trans (le_max_right _ _)
  obtain ⟨F,H,hF,hFc,hH,hHc,hDF,hDFc,hFactor,hDiv,hMatch,⟨CF,hCF⟩,⟨CH,hCH⟩⟩ :=
    exists_normal_chain_cubic_cutoff R' (le_max_left _ _)
  have hPMatch (y:S) : deriv F (W' y)=3*(W' y)^2 :=
    (hMatch _ (by linarith only [hR y])).2.1
  have hQMatch (y:S) : H (W' y)=(W' y)^2 :=
    (hMatch _ (by linarith only [hR y])).2.2
  have hFinite (i:ℕ) : (∫ᵛ y:S,deriv F (w i y) ∂•normalChainPhysicalMixedMeasure (P i) (Q i)) =
      ∫ y:S,H (w i y) ∂normalChainPhysicalArea (Q i) := by
    have hp := normal_chain_physical_composition_test (P i) (Q i) (hr i) F H hF hFactor
    rw [normal_chain_physical_mixed_test (P i) (Q i) (fun y=>deriv F ((Q i).v y))
      (hDF.comp (Q i).vContinuous).measurable CF (fun _=>hCF _),
      normal_chain_physical_area_test (Q i) (fun y=>H ((Q i).v y)) (hH.comp (Q i).vContinuous).measurable]
    refine hp.trans ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure (E (n+2)))) (hM i).1.measurableSet] with y hy
    change H ((Q i).v y)*(P i).b y*(Q i).a y=H ((Q i).v y)*((Q i).a y)^2
    rw [normal_chain_shared_trace (P i) (Q i) hy,pow_two,mul_assoc]
  have hCubic := normal_chain_pass_cubic_test
    (fun i=>normalChainSphericalMeasure (P i).bulkEnergy+normalChainSphericalMeasure (Q i).bulkEnergy)
    (fun i=>normalChainPhysicalArea (Q i)) z
    (fun i=>normalChainPhysicalMixedMeasure (P i) (Q i)) m A B hA hB hMassA hMassB
    (fun i=>normal_chain_physical_mixed_variation (P i) (Q i)) hz hm w W' hw hW'
    (normal_chain_moving_add_measure _ _ _ _ hMoveP hMoveQ) hMoveZ R' hR
    (deriv F) H hDF hH CF CH hCF hCH hPMatch hQMatch hFinite
  let Wc : C(S,ℝ) := ⟨W',hW'⟩
  obtain ⟨hSquare,hZero,hFourth⟩ := normal_chain_smooth_tests_zero_boundary
    (isCompact_sphere (0:E (n+2)) 1) (n:ℝ) (by exact_mod_cast hn) om z m Wc hLinear hCubic
  let τ i := normalChainSphericalMeasure (surfaceMeasure (M i))
  let a i (y:S) := (Q i).a y.val
  let b i (y:S) := (Q i).b y.val
  have hPull (i:ℕ) : (τ i).withDensity (fun y=>ENNReal.ofReal ((a i y)^2))=normalChainPhysicalArea (Q i) :=
    normal_chain_density_pull_supported _ (normal_chain_surface_support (hM i)) (fun y=>((Q i).a y)^2)
  have hMap (i:ℕ) : (τ i).map Subtype.val=surfaceMeasure (M i) :=
    normal_chain_spherical_measure_map _ (normal_chain_surface_support (hM i))
  have ha (i:ℕ) : MemLp (a i) 2 (τ i) := by
    have h := memLp_surface (hM i) (Q i).ha.continuous
    rw [← hMap i] at h
    exact h.comp_of_map measurable_subtypeVal.aemeasurable
  have hb (i:ℕ) : MemLp (b i) 2 (τ i) := by
    have h := memLp_surface (hM i) (Q i).hb.continuous
    rw [← hMap i] at h
    exact h.comp_of_map measurable_subtypeVal.aemeasurable
  have hbB (i:ℕ) : Real.sqrt (∫ y,(b i y)^2 ∂τ i)  ≤  K := by
    have he : (∫ y,(b i y)^2 ∂τ i)=∫ y,((Q i).b y)^2 ∂surfaceMeasure (M i) := by
      rw [← hMap i]
      exact (integral_map measurable_subtypeVal.aemeasurable ((Q i).hb.continuous.pow 2).aestronglyMeasurable).symm
    rw [he,(Q i).area_next_energy,Real.sqrt_sq (norm_nonneg _)]
    exact hK i
  have hSecond (i:ℕ) :
      (∫ y:S,deriv F (w i y) ∂normalChainSphericalMeasure (Q i).bulkEnergy)=
      ∫ y:S,H (w i y)*a i y*b i y ∂τ i := by
    rw [normal_chain_physical_energy_test (Q i) (fun y=>deriv F ((Q i).v y)) (hDF.comp (Q i).vContinuous).measurable]
    have h := normal_chain_physical_composition_test (Q i) (Q i) (hr i) F H hF hFactor
    simp only [real_inner_self_eq_norm_sq] at h
    refine h.trans ?_
    calc
      _ = ∫ y,H ((Q i).v y)*(Q i).a y*(Q i).b y ∂surfaceMeasure (M i) :=
        integral_congr_ae (ae_of_all _ fun y=>by ring)
      _ = _ := by
        rw [← hMap i]
        exact integral_map measurable_subtypeVal.aemeasurable
          (((hH.comp (Q i).vContinuous).mul (Q i).ha.continuous).mul (Q i).hb.continuous).aestronglyMeasurable
  exact normal_chain_zero_bulk_moment (fun i=>normalChainSphericalMeasure (Q i).bulkEnergy) τ η z L B hL hB hMassL
    a b (fun i=>((Q i).ha.continuous.comp continuous_subtypeVal).measurable) ha hb K hbB
    (fun i=>by rw [hPull];exact hMassB i) hη
    (by simpa only [hPull] using hz) w W' hw hW' hMoveQ (by simpa only [hPull] using hMoveZ)
    R' hR hZero (deriv F) H hDF hH CF CH hCF hCH hPMatch hQMatch hSecond

end YauGap.Spectral
