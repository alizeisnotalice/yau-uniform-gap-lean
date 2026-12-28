module
public import YauGap.Limit.ActualPoissonH1LipTest
public import YauGap.Limit.ActualPoissonLipProductApprox
public import YauGap.Rotation.IncrementWeakExteriorNormalized

@[expose] public noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal NNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent

namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

/-- The two arguments of the real Hilbert pairing may both vary:
the physical fields converge strongly, and the actual test functions
converge pointwise with a uniform bound on the fixed finite measure. -/
theorem actualL2_bounded_variable_pair_tendsto {Ω H F:Type*}[MeasurableSpace Ω]
    [NormedAddCommGroup H][InnerProductSpace ℝ H]
    [NormedAddCommGroup F][InnerProductSpace ℝ F][CompleteSpace F]
    {μ:Measure Ω}[IsFiniteMeasure μ](A:H→L[ℝ]F)
    {U:ℕ→Lp H 2 μ}{u:Lp H 2 μ}(hU:Tendsto U atTop (𝓝 u))
    {g:ℕ→Ω→F}{v:Ω→F}{C:ℝ}
    (hg:∀j,AEStronglyMeasurable (g j) μ)
    (hBound:∀j,∀ᵐ x∂μ,‖g j x‖≤C)
    (hLim:∀ᵐ x∂μ,Tendsto (fun j=>g j x) atTop (𝓝 (v x))):
    Tendsto (fun j=>∫x,⟪A (U j x),g j x⟫_ℝ∂μ) atTop (𝓝 (∫x,⟪A (u x),v x⟫_ℝ∂μ)):=by
  have hp(j:ℕ):MemLp (g j) 2 μ:=MemLp.of_bound (hg j) C (hBound j)
  let q(j:ℕ):Lp F 2 μ:=(hp j).toLp _
  have hq:∀ᵐ x∂μ,∀j,q j x=g j x:=ae_all_iff.mpr fun j=>(hp j).coeFn_toLp
  obtain ⟨r,hr,hR⟩:=actualProduct_L2_of_uniform_ae q v
    (by filter_upwards [hq,hLim] with x hx hv;exact hv.congr fun j=>(hx j).symm)
    (C:=C) (by intro j;filter_upwards [hq,hBound j] with x hx hy;rw [hx];exact hy)
  have hAU:Tendsto (fun j=>A.compLpL 2 μ (U j)) atTop (𝓝 (A.compLpL 2 μ u)):=
    ((A.compLpL 2 μ).continuous.tendsto _).comp hU
  have hInner:=hAU.inner (𝕜:=ℝ) hR
  have hEq(j:ℕ):⟪A.compLpL 2 μ (U j),q j⟫_ℝ=∫x,⟪A (U j x),g j x⟫_ℝ∂μ:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [A.coeFn_compLpL (U j),(hp j).coeFn_toLp] with x hx hy
    change ⟪(A.compLpL 2 μ (U j)) x,q j x⟫_ℝ=_
    rw [hx,hy]
  have hEq' : ⟪A.compLpL 2 μ u,r⟫_ℝ=∫x,⟪A (u x),v x⟫_ℝ∂μ:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [A.coeFn_compLpL u,hr] with x hx hy
    rw [hx,hy]
  rw [←hEq']
  exact hInner.congr hEq

theorem actual_normalized_surface_ae_transfer (hM:Hypersurface M){P:V→Prop}
    (h:∀ᵐ x∂surfaceMeasure M,P x):∀ᵐ x:S ∂sphericalSurfaceMeasure M,P x:=
  (show MeasurePreserving (Subtype.val:S→V) (sphericalSurfaceMeasure M) (((roundVolume n) univ)⁻¹•surfaceMeasure M) from
    ⟨measurable_subtypeVal,sphericalSurfaceMeasure_map hM⟩).quasiMeasurePreserving.ae (ae_smul_measure h _)

/-- On the actual sphere the normalized radial derivative of the smooth
approximants is exactly the spherical gradient. -/
theorem actualProductScalarData_roundGradient_limit (hM:Hypersurface M)
    {ξ:V→ℝ}(P:ActualProductScalarData M ξ):
    (∀ (j:ℕ)(x:S),‖roundGradient (P.u j) x‖≤P.B) ∧
      ∀ᵐ x:S ∂ρ,Tendsto (fun j=>roundGradient (P.u j) x) atTop
        (𝓝 (gradient (radialExtension ξ) x)):=by
  have he(j:ℕ)(x:S):roundGradient (P.u j) x=gradient (radialExtension (P.u j)) x:=by
    rw [gradient_radialExtension_eq_sphereProjectedGradient (mem_sphere_zero_iff_norm.mp x.property)
      ((P.smooth j).differentiable (by simp) _)];rfl
  refine ⟨fun j x=>by rw [he];exact P.radial_bound j x (mem_sphere_zero_iff_norm.mp x.property),?_⟩
  filter_upwards [actual_normalized_ae_transfer P.radial_limit] with x hx
  exact hx.congr fun j=>(he j x).symm

end YauGap.Limit
