module

public import YauGap.Hodge.BulkPairBound
public import YauGap.Hodge.TraceField

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Separation YauGap.Resolvent

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n → Bool}

/-- The actual tangential trace pairing equals the pairing with the ambient
radial tangent representative, because the intrinsic gradient is tangential. -/
theorem inner_surfaceGradient_traceField (hM : Hypersurface M)
    {b : LocalAmbient n → ℝ} (hb : ContDiff ℝ ∞ b)
    {V : LocalAmbient n → LocalAmbient n} (hV : ContDiff ℝ ∞ V) :
    ⟪surfaceGradientL2 hM b (hb.of_le (by simp : (1:ℕ∞ω) ≤ ∞)),
      surfaceTangentFieldL2 hM V hV⟫_ℝ =
      ∫ q in M, ⟪surfaceGradient M b q,radialTangentField V q⟫_ℝ ∂μHE[n] := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [surfaceGradientL2_ae hM b (hb.of_le (by simp : (1:ℕ∞ω) ≤ ∞)),
    surfaceTangentFieldL2_ae hM V hV,
    ae_restrict_mem (μ := (μHE[n] : Measure (LocalAmbient n))) hM.1.measurableSet] with q h₁ h₂ hq
  rw [h₁,h₂]
  obtain ⟨U,X,hP,x,hx,rfl⟩ := hM.2.2.2.1 q hq
  rw [surfaceGradient,surfaceTangent_eq_chart hP hx]
  change ⟪tangentProjection X x (gradient b (X x)),tangentProjection X x (radialTangentField V (X x))⟫_ℝ =
    ⟪tangentProjection X x (gradient b (X x)),radialTangentField V (X x)⟫_ℝ
  rw [tangentProjection,Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]
  exact (Submodule.inner_starProjection_left_eq_right _ _ _).symm

/-- The true H⁻¹ gradient-charge bound of §2. The regular Hessian stress
and the volume potential, not a global surface gradient bound, control it. -/
theorem weak_gradientCharge_H1_bound (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {f : Bool → LocalAmbient n → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (hE : ∀ s q, q ∈ closure (region M c s) → ∀ᶠ y in 𝓝 q, fderiv ℝ (f s) y y=0)
    (hL : ∀ s q, q ∈ region M c s → Laplacian.laplacian (f s) q=0)
    {a b : LocalAmbient n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hTrace : ∀ s, EqOn (f s) a M) (hCharge : EqOn b (sphereTraceCharge M c f) M)
    {V : LocalAmbient n → LocalAmbient n} (hV : ContDiff ℝ ∞ V) :
    |⟪surfaceGradientL2 hM b (hb.of_le (by simp : (1:ℕ∞ω) ≤ ∞)),
       surfaceTangentFieldL2 hM V hV⟫_ℝ| ≤
      (Real.sqrt (∫ q in sphere 0 1 \ M, glueSphereRegions M c (sphereHessianSquared ∘ f) q ∂μHE[n+1])+
        (n:ℝ)*Real.sqrt (n+2)*Real.sqrt (∫ q in sphere 0 1 \ M, (glueSphereRegions M c f q)^2 ∂μHE[n+1]))*
        ‖oneFormJetL2 V hV‖ := by
  let Ω := sphere (0 : LocalAmbient n) 1 \ M
  let S (s : Bool) (q : LocalAmbient n) := covariantTensorPair (gradient (f s)) V q
  let A (s : Bool) (q : LocalAmbient n) :=
    ⟪radialTangentField (gradient (f s)) q,radialTangentField V q⟫_ℝ
  have hSq (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (region M c s)) : ‖q‖=1 := by
    have hh := closure_minimal ((region_subset M c s).trans sdiff_subset) isClosed_sphere hq
    simpa only [mem_sphere,dist_zero_right] using hh
  have hW (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (region M c s)) :
      ContDiffAt ℝ ∞ (radialTangentField (gradient (f s))) q := by
    have hq₁ := hSq s q hq
    have hq₀ : q≠0 := by intro h; simp [h] at hq₁
    apply contDiffAt_radialTangentField hq₀
    rw [radialRetraction_eq_self_of_norm_eq_one hq₁]
    exact contDiffAt_sphereGradient_of_contDiffAt (hf s q hq)
  have hZ (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (region M c s)) :
      ContDiffAt ℝ ∞ (radialTangentField V) q := by
    have hq₁ := hSq s q hq
    have hq₀ : q≠0 := by intro h; simp [h] at hq₁
    exact contDiffAt_radialTangentField hq₀ hV.contDiffAt
  have hSI : IntegrableOn (glueSphereRegions M c S) Ω μHE[n+1] := by
    apply integrableOn_glueSphereRegions hM hc
    intro s q hq
    have hh : ContinuousAt (fun y => ⟪covariantCoordinates (covariantDerivative (gradient (f s)) y),
        covariantCoordinates (covariantDerivative V y)⟫_ℝ) q :=
      (continuousAt_covariantCoordinates_local (hW s q hq)).inner
        (continuousAt_covariantCoordinates_local (hZ s q hq))
    simp only [← covariantTensorPair_eq_inner] at hh
    exact hh.continuousWithinAt
  have hAI : IntegrableOn (glueSphereRegions M c A) Ω μHE[n+1] := by
    apply integrableOn_glueSphereRegions hM hc
    intro s q hq
    exact ((hW s q hq).continuousAt.inner (hZ s q hq).continuousAt).continuousWithinAt
  have hh := weak_regularHessian_gradientCharge hM hc hf hE hL ha hb hTrace hCharge
    (Y := fun _ => V) (fun _ _ _ => hV.contDiffAt) (fun _ _ => rfl)
  have hEqs : EqOn (glueSphereRegions M c (fun s q => S s q + (n:ℝ)*A s q))
      (fun q => glueSphereRegions M c S q+(n:ℝ)*glueSphereRegions M c A q) Ω := by
    intro q hq
    have hq' : q ∈ region M c false ∪ region M c true := by rwa [region_union]
    have hOne (s : Bool) (hs : q ∈ region M c s) :
      glueSphereRegions M c (fun s q => S s q + (n:ℝ)*A s q) q =
        glueSphereRegions M c S q+(n:ℝ)*glueSphereRegions M c A q := by
      rw [eqOn_glueSphereRegions (fun s q => S s q + (n:ℝ)*A s q) s hs,
        eqOn_glueSphereRegions S s hs,eqOn_glueSphereRegions A s hs]
    exact hq'.elim (hOne false) (hOne true)
  change (∫ q in Ω, glueSphereRegions M c (fun s q => S s q+(n:ℝ)*A s q) q ∂μHE[n+1])=_ at hh
  rw [setIntegral_congr_fun (isClosed_sphere.measurableSet.diff hM.1.measurableSet) hEqs,
    integral_add hSI (hAI.const_mul _),integral_const_mul] at hh
  rw [inner_surfaceGradient_traceField hM hb hV,← hh]
  have hS := regularHessianPair_bound hM hc hf hE hV
  have hA := continuousChamber_gradient_pair_value_bound hM hc hf
    ((hTrace false).trans (hTrace true).symm) hV
  change |(∫ q in Ω, glueSphereRegions M c S q ∂μHE[n+1])+
      (n:ℝ)*(∫ q in Ω, glueSphereRegions M c A q ∂μHE[n+1])| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ))]
  refine (add_le_add hS (mul_le_mul_of_nonneg_left hA (by positivity))).trans_eq ?_
  ring


/-- The same actual H⁻¹ bound in terms of the regular gradient energy,
used for the normal mismatch charge in the Hodge penalty. -/
theorem weak_gradientCharge_H1_energy_bound (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {f : Bool → LocalAmbient n → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (hE : ∀ s q, q ∈ closure (region M c s) → ∀ᶠ y in 𝓝 q, fderiv ℝ (f s) y y=0)
    (hL : ∀ s q, q ∈ region M c s → Laplacian.laplacian (f s) q=0)
    {a b : LocalAmbient n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hTrace : ∀ s, EqOn (f s) a M) (hCharge : EqOn b (sphereTraceCharge M c f) M)
    {V : LocalAmbient n → LocalAmbient n} (hV : ContDiff ℝ ∞ V) :
    |⟪surfaceGradientL2 hM b (hb.of_le (by simp : (1:ℕ∞ω) ≤ ∞)),
       surfaceTangentFieldL2 hM V hV⟫_ℝ| ≤
      (Real.sqrt (∫ q in sphere 0 1 \ M, glueSphereRegions M c (sphereHessianSquared ∘ f) q ∂μHE[n+1])+
        (n:ℝ)*Real.sqrt (∫ q in sphere 0 1 \ M, glueSphereRegions M c
          (fun s q => ‖radialTangentField (gradient (f s)) q‖^2) q ∂μHE[n+1]))*
        ‖oneFormJetL2 V hV‖ := by
  let Ω := sphere (0 : LocalAmbient n) 1 \ M
  let S (s : Bool) (q : LocalAmbient n) := covariantTensorPair (gradient (f s)) V q
  let A (s : Bool) (q : LocalAmbient n) :=
    ⟪radialTangentField (gradient (f s)) q,radialTangentField V q⟫_ℝ
  have hSq (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (region M c s)) : ‖q‖=1 := by
    have hh := closure_minimal ((region_subset M c s).trans sdiff_subset) isClosed_sphere hq
    simpa only [mem_sphere,dist_zero_right] using hh
  have hW (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (region M c s)) :
      ContDiffAt ℝ ∞ (radialTangentField (gradient (f s))) q := by
    have hq₁ := hSq s q hq
    have hq₀ : q≠0 := by intro h; simp [h] at hq₁
    apply contDiffAt_radialTangentField hq₀
    rw [radialRetraction_eq_self_of_norm_eq_one hq₁]
    exact contDiffAt_sphereGradient_of_contDiffAt (hf s q hq)
  have hZ (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (region M c s)) :
      ContDiffAt ℝ ∞ (radialTangentField V) q := by
    have hq₁ := hSq s q hq
    have hq₀ : q≠0 := by intro h; simp [h] at hq₁
    exact contDiffAt_radialTangentField hq₀ hV.contDiffAt
  have hSI : IntegrableOn (glueSphereRegions M c S) Ω μHE[n+1] := by
    apply integrableOn_glueSphereRegions hM hc
    intro s q hq
    have hh : ContinuousAt (fun y => ⟪covariantCoordinates (covariantDerivative (gradient (f s)) y),
        covariantCoordinates (covariantDerivative V y)⟫_ℝ) q :=
      (continuousAt_covariantCoordinates_local (hW s q hq)).inner
        (continuousAt_covariantCoordinates_local (hZ s q hq))
    simp only [← covariantTensorPair_eq_inner] at hh
    exact hh.continuousWithinAt
  have hAI : IntegrableOn (glueSphereRegions M c A) Ω μHE[n+1] := by
    apply integrableOn_glueSphereRegions hM hc
    intro s q hq
    exact ((hW s q hq).continuousAt.inner (hZ s q hq).continuousAt).continuousWithinAt
  have hh := weak_regularHessian_gradientCharge hM hc hf hE hL ha hb hTrace hCharge
    (Y := fun _ => V) (fun _ _ _ => hV.contDiffAt) (fun _ _ => rfl)
  have hEqs : EqOn (glueSphereRegions M c (fun s q => S s q + (n:ℝ)*A s q))
      (fun q => glueSphereRegions M c S q+(n:ℝ)*glueSphereRegions M c A q) Ω := by
    intro q hq
    have hq' : q ∈ region M c false ∪ region M c true := by rwa [region_union]
    have hOne (s : Bool) (hs : q ∈ region M c s) :
      glueSphereRegions M c (fun s q => S s q + (n:ℝ)*A s q) q =
        glueSphereRegions M c S q+(n:ℝ)*glueSphereRegions M c A q := by
      rw [eqOn_glueSphereRegions (fun s q => S s q + (n:ℝ)*A s q) s hs,
        eqOn_glueSphereRegions S s hs,eqOn_glueSphereRegions A s hs]
    exact hq'.elim (hOne false) (hOne true)
  change (∫ q in Ω, glueSphereRegions M c (fun s q => S s q+(n:ℝ)*A s q) q ∂μHE[n+1])=_ at hh
  rw [setIntegral_congr_fun (isClosed_sphere.measurableSet.diff hM.1.measurableSet) hEqs,
    integral_add hSI (hAI.const_mul _),integral_const_mul] at hh
  rw [inner_surfaceGradient_traceField hM hb hV,← hh]
  have hS := regularHessianPair_bound hM hc hf hE hV
  have hA := chamber_gradient_pair_energy_bound hM hc hf hV
  change |(∫ q in Ω, glueSphereRegions M c S q ∂μHE[n+1])+
      (n:ℝ)*(∫ q in Ω, glueSphereRegions M c A q ∂μHE[n+1])| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ))]
  refine (add_le_add hS (mul_le_mul_of_nonneg_left hA (by positivity))).trans_eq ?_
  ring

end

end YauGap.Hodge
