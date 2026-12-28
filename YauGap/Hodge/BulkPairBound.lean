module

public import YauGap.Hodge.StressPairBound

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology ENNReal
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Separation

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n → Bool}

theorem sphereDivergence_radial_eq_traceCovariant (V : LocalAmbient n → LocalAmbient n)
    (q : LocalAmbient n) :
    sphereDivergence (radialTangentField V) q = traceCLM n (covariantDerivative V q) := by
  let P := sphereTangentProjection q
  let D := fderiv ℝ (radialTangentField V) q
  have hDP : D.comp P=D := by
    apply ContinuousLinearMap.ext
    intro w
    change D (sphereTangentProjection q w)=D w
    rw [sphereTangentProjection_apply,map_sub,map_smul,
      show D q=0 from fderiv_radialTangentField_self V q,smul_zero,sub_zero]
  rw [sphereDivergence_eq_ambient_sub,fderiv_radialTangentField_self,inner_zero_left,sub_zero]
  change traceCLM n D=traceCLM n (P.comp D)
  calc
    traceCLM n D = traceCLM n (D.comp P) := congrArg (traceCLM n) hDP.symm
    _ = traceCLM n (P.comp D) := by
      simp only [traceCLM_apply,ContinuousLinearMap.toLinearMap_comp]
      exact (LinearMap.trace_comp_comm' D.toLinearMap P.toLinearMap).symm

theorem sphereDivergence_radial_sq_le (V : LocalAmbient n → LocalAmbient n)
    (q : LocalAmbient n) :
    (sphereDivergence (radialTangentField V) q)^2 ≤ (n+2)*covariantEnergy V q := by
  let D := covariantDerivative V q
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [sphereDivergence_radial_eq_traceCovariant,traceCLM_apply,LinearMap.trace_eq_sum_inner _ b]
  change (∑ i,⟪b i,D (b i)⟫_ℝ)^2 ≤ (n+2)*covariantEnergy V q
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n+2)))
    (fun _ => (1:ℝ)) (fun i => ⟪b i,D (b i)⟫_ℝ)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_fin,Nat.cast_add] at h
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold covariantEnergy tensorNormSquared
  apply Finset.sum_le_sum
  intro i _
  exact Finset.single_le_sum (f := fun j => ⟪b i,D (b j)⟫_ℝ^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- Integration by parts on the separated sphere for a continuous scalar
with piecewise smooth representatives. The interface flux cancels exactly. -/
theorem continuousChamber_gradient_pair (hM : Hypersurface M)
    (hc : GlobalSides (wall M) c) {f : Bool → LocalAmbient n → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (hTrace : EqOn (f false) (f true) M)
    {V : LocalAmbient n → LocalAmbient n} (hV : ContDiff ℝ ∞ V) :
    (∫ q in sphere 0 1 \ M, glueSphereRegions M c
      (fun s q => ⟪radialTangentField (gradient (f s)) q,radialTangentField V q⟫_ℝ) q ∂μHE[n+1]) =
      -(∫ q in sphere 0 1 \ M, glueSphereRegions M c f q *
        sphereDivergence (radialTangentField V) q ∂μHE[n+1]) := by
  let W := radialTangentField V
  let F (s : Bool) (q : LocalAmbient n) := f s q • W q
  let Ω := sphere (0 : LocalAmbient n) 1 \ M
  have hSq (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (region M c s)) : ‖q‖=1 := by
    have hh := closure_minimal ((region_subset M c s).trans sdiff_subset) isClosed_sphere hq
    simpa only [mem_sphere,dist_zero_right] using hh
  have hW (q : LocalAmbient n) (hq : q ≠ 0) : ContDiffAt ℝ ∞ W q :=
    contDiffAt_radialTangentField hq hV.contDiffAt
  have hF (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (region M c s)) :
      ContDiffAt ℝ ∞ (F s) q := by
    have hq₁ := hSq s q hq
    have hq₀ : q≠0 := by intro h; simp [h] at hq₁
    exact (hf s q hq).smul (hW q hq₀)
  have hFt (s : Bool) (q : LocalAmbient n) (hq : ‖q‖=1) : ⟪q,F s q⟫_ℝ=0 := by
    simp [F,W,real_inner_smul_right,inner_radialTangentField_position]
  have hSt := integral_sphereRegions_stokes hM hc hF hFt (g := fun _ => (1:ℝ)) contDiff_const
  have hConst : fderiv ℝ (fun _ : LocalAmbient n => (1:ℝ))=0 := by
    funext q
    exact (hasFDerivAt_const (𝕜 := ℝ) 1 q).fderiv
  simp only [sphereDivergenceTest,hConst,Pi.zero_apply,zero_apply,add_zero,one_mul] at hSt
  have hFlux : EqOn (sphereRegionJump M c F) (fun _ => (0:ℝ)) M := by
    intro q hq
    change ⟪f false q • W q-f true q • W q,outwardSphereNormal M c q⟫_ℝ=0
    rw [hTrace hq,sub_self,inner_zero_left]
  rw [setIntegral_congr_fun hM.1.measurableSet hFlux,integral_zero] at hSt
  let A (s : Bool) (q : LocalAmbient n) := ⟪radialTangentField (gradient (f s)) q,W q⟫_ℝ
  let B (s : Bool) (q : LocalAmbient n) := f s q * sphereDivergence W q
  have hEq (s : Bool) (q : LocalAmbient n) (hq : q ∈ region M c s) :
      sphereDivergence (F s) q=A s q+B s q := by
    have hq₁ := hSq s q (subset_closure hq)
    have hq₀ : q≠0 := by intro h; simp [h] at hq₁
    change sphereDivergence (fun y => f s y • W y) q=_
    rw [sphereDivergence_smul ((hW q hq₀).differentiableAt (by simp))
      ((hf s q (subset_closure hq)).differentiableAt (by simp))
      (real_inner_comm _ _ |>.trans (inner_radialTangentField_position V q))]
    dsimp [A,B]
    rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq₁,
      show roundProjection q (gradient (f s) q)=roundGradient (f s) q from rfl,
      inner_roundGradient_of_tangent _ (inner_radialTangentField_position V q)]
    ring
  have hBulk : EqOn (glueSphereRegions M c (sphereDivergence ∘ F))
      (fun q => glueSphereRegions M c A q+glueSphereRegions M c B q) Ω := by
    intro q hq
    have hq' : q ∈ region M c false ∪ region M c true := by rwa [region_union]
    have hOne (s : Bool) (hqs : q ∈ region M c s) :
        glueSphereRegions M c (sphereDivergence ∘ F) q =
          glueSphereRegions M c A q+glueSphereRegions M c B q := by
      rw [eqOn_glueSphereRegions (sphereDivergence ∘ F) s hqs,eqOn_glueSphereRegions A s hqs,
        eqOn_glueSphereRegions B s hqs]
      exact hEq s q hqs
    exact hq'.elim (hOne false) (hOne true)
  have hA : IntegrableOn (glueSphereRegions M c A) Ω μHE[n+1] := by
    apply integrableOn_glueSphereRegions hM hc
    intro s q hq
    have hq₁ := hSq s q hq
    have hq₀ : q≠0 := by intro h; simp [h] at hq₁
    have hG : ContDiffAt ℝ ∞ (radialTangentField (gradient (f s))) q := by
      apply contDiffAt_radialTangentField hq₀
      rw [radialRetraction_eq_self_of_norm_eq_one hq₁]
      exact contDiffAt_sphereGradient_of_contDiffAt (hf s q hq)
    exact (hG.continuousAt.inner (hW q hq₀).continuousAt).continuousWithinAt
  have hB : IntegrableOn (glueSphereRegions M c B) Ω μHE[n+1] := by
    apply integrableOn_glueSphereRegions hM hc
    intro s q hq
    have hq₁ := hSq s q hq
    have hq₀ : q≠0 := by intro h; simp [h] at hq₁
    exact ((hf s q hq).continuousAt.mul
      (continuousAt_sphereDivergence_of_contDiffAt ((hW q hq₀).of_le (by simp)))).continuousWithinAt
  have hΩ : MeasurableSet Ω := isClosed_sphere.measurableSet.diff hM.1.measurableSet
  rw [setIntegral_congr_fun hΩ hBulk,integral_add hA hB] at hSt
  have hBE : EqOn (glueSphereRegions M c B)
      (fun q => glueSphereRegions M c f q*sphereDivergence W q) Ω := by
    intro q hq
    have hq' : q ∈ region M c false ∪ region M c true := by rwa [region_union]
    have hOne (s : Bool) (hqs : q ∈ region M c s) :
        glueSphereRegions M c B q=glueSphereRegions M c f q*sphereDivergence W q := by
      rw [eqOn_glueSphereRegions B s hqs,eqOn_glueSphereRegions f s hqs]
    exact hq'.elim (hOne false) (hOne true)
  rw [setIntegral_congr_fun hΩ hBE] at hSt
  exact eq_neg_of_add_eq_zero_left hSt


/-- The lower order gradient pairing is controlled by the potential's volume L²
norm, with no need to bound the unrestricted volume gradient of the potential. -/
theorem continuousChamber_gradient_pair_value_bound (hM : Hypersurface M)
    (hc : GlobalSides (wall M) c) {f : Bool → LocalAmbient n → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (hTrace : EqOn (f false) (f true) M)
    {V : LocalAmbient n → LocalAmbient n} (hV : ContDiff ℝ ∞ V) :
    |∫ q in sphere 0 1 \ M, glueSphereRegions M c
      (fun s q => ⟪radialTangentField (gradient (f s)) q,radialTangentField V q⟫_ℝ) q ∂μHE[n+1]| ≤
      Real.sqrt (∫ q in sphere 0 1 \ M, (glueSphereRegions M c f q)^2 ∂μHE[n+1])*
        (Real.sqrt (n+2)*‖oneFormJetL2 V hV‖) := by
  rw [continuousChamber_gradient_pair hM hc hf hTrace hV,abs_neg]
  let Ω := sphere (0 : LocalAmbient n) 1 \ M
  let μ := (μHE[n+1] : Measure (LocalAmbient n)).restrict Ω
  have hμ : μ=sphereVolume n := (sphereVolume_eq_chamberVolume hM).symm
  let F := glueSphereRegions M c f
  let D := sphereDivergence (radialTangentField V)
  have hF : MemLp F 2 μ := memLp_glueSphereRegions hM hc
    (fun s q hq => (hf s q hq).continuousAt.continuousWithinAt)
  have hD : MemLp D 2 μ := by
    have h : MemLp (glueSphereRegions M c (fun _ => D)) 2 μ := by
      apply memLp_glueSphereRegions hM hc
      intro s q hq
      have hq₁ : ‖q‖=1 := by
        have hh := closure_minimal ((region_subset M c s).trans sdiff_subset) isClosed_sphere hq
        simpa only [mem_sphere,dist_zero_right] using hh
      have hq₀ : q≠0 := by intro h; simp [h] at hq₁
      exact (continuousAt_sphereDivergence_of_contDiffAt
        ((contDiffAt_radialTangentField hq₀ (hV.contDiffAt : ContDiffAt ℝ ∞ V _)).of_le
          (by simp))).continuousWithinAt
    have he : glueSphereRegions M c (fun _ => D)=D := by
      funext q
      by_cases hq : q ∈ region M c false <;> simp [glueSphereRegions,Set.piecewise,hq]
    rwa [he] at h
  have hDNorm : (∫ q, (D q)^2 ∂μ) ≤ (n+2)*‖oneFormJetL2 V hV‖^2 := by
    rw [hμ]
    -- Bound the integral of the squared divergence by the derivative component.
    have hI := (memLp_two_iff_integrable_sq_norm (memLp_oneFormJetRep hV).aestronglyMeasurable).mp
      (memLp_oneFormJetRep hV)
    have hI' := hI.congr (Eventually.of_forall (oneFormJetRep_norm_sq V))
    have hD' : Integrable (fun q => (D q)^2) (sphereVolume n) := by
      rw [← hμ]
      exact (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mp hD
    have he : (∫ q, (D q)^2 ∂sphereVolume n) ≤ (n+2)*‖oneFormJetL2 V hV‖^2 := by
      rw [oneFormJetL2_norm_sq hV,← integral_const_mul]
      apply integral_mono hD' (hI'.const_mul _)
      intro q
      change (D q)^2 ≤ ((n:ℝ)+2)*(‖radialTangentField V q‖^2+covariantEnergy V q)
      have hh := sphereDivergence_radial_sq_le V q
      exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))
    exact he
  have hh := abs_integral_inner_le_sq hF hD
  simp only [Real.inner_apply,Real.norm_eq_abs,sq_abs] at hh
  change |∫ q, F q*D q ∂μ| ≤ _
  have hh' : |∫ q, F q*D q ∂μ| ≤
      Real.sqrt (∫ q, (F q)^2 ∂μ)*Real.sqrt (∫ q, (D q)^2 ∂μ) := by
    simpa only [mul_comm] using hh
  refine hh'.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have he := Real.sqrt_le_sqrt hDNorm
  rw [Real.sqrt_mul (by positivity : 0 ≤ (n:ℝ)+2),Real.sqrt_sq (norm_nonneg _)] at he
  exact he


/-- The alternative bulk term estimate uses the actual gradient energy. It is
appropriate for the penalty charge when the potential has not been selected
to be small in L². -/
theorem chamber_gradient_pair_energy_bound (hM : Hypersurface M)
    (hc : GlobalSides (wall M) c) {f : Bool → LocalAmbient n → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q)
    {V : LocalAmbient n → LocalAmbient n} (hV : ContDiff ℝ ∞ V) :
    |∫ q in sphere 0 1 \ M, glueSphereRegions M c
      (fun s q => ⟪radialTangentField (gradient (f s)) q,radialTangentField V q⟫_ℝ) q ∂μHE[n+1]| ≤
      Real.sqrt (∫ q in sphere 0 1 \ M, glueSphereRegions M c
        (fun s q => ‖radialTangentField (gradient (f s)) q‖^2) q ∂μHE[n+1])*
        ‖oneFormJetL2 V hV‖ := by
  let Ω := sphere (0 : LocalAmbient n) 1 \ M
  let μ := (μHE[n+1] : Measure (LocalAmbient n)).restrict Ω
  have hμ : μ=sphereVolume n := (sphereVolume_eq_chamberVolume hM).symm
  let A s := radialTangentField (gradient (f s))
  let F := glueSphereRegions M c A
  let Z := radialTangentField V
  have hF : MemLp F 2 μ := by
    apply memLp_glueSphereRegions hM hc
    intro s q hq
    have hq₁ : ‖q‖=1 := by
      have hh := closure_minimal ((region_subset M c s).trans sdiff_subset) isClosed_sphere hq
      simpa only [mem_sphere,dist_zero_right] using hh
    have hq₀ : q≠0 := by intro h; simp [h] at hq₁
    have hW : ContDiffAt ℝ ∞ (A s) q := by
      apply contDiffAt_radialTangentField hq₀
      rw [radialRetraction_eq_self_of_norm_eq_one hq₁]
      exact contDiffAt_sphereGradient_of_contDiffAt (hf s q hq)
    exact hW.continuousAt.continuousWithinAt
  have hZ : MemLp Z 2 μ := by
    rw [hμ]
    let L := WithLp.fstL 2 ℝ (LocalAmbient n) (CovariantTensor n)
    exact L.comp_memLp' (memLp_oneFormJetRep hV)
  have hS : ∀ᵐ q ∂μ, q ∈ Ω := ae_restrict_mem (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
  have hFNorm : (∫ q, ‖F q‖^2 ∂μ)=∫ q, glueSphereRegions M c
      (fun s q => ‖A s q‖^2) q ∂μ := by
    apply integral_congr_ae
    filter_upwards [hS] with q hq
    have hq' : q ∈ region M c false ∪ region M c true := by rwa [region_union]
    have hOne (s : Bool) (hs : q ∈ region M c s) : ‖F q‖^2=glueSphereRegions M c
        (fun s q => ‖A s q‖^2) q := by
      dsimp [F]
      rw [eqOn_glueSphereRegions A s hs,eqOn_glueSphereRegions (fun s q => ‖A s q‖^2) s hs]
    exact hq'.elim (hOne false) (hOne true)
  have hPair : (∫ q, glueSphereRegions M c (fun s q => ⟪A s q,Z q⟫_ℝ) q ∂μ)=
      ∫ q, ⟪F q,Z q⟫_ℝ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hS] with q hq
    have hq' : q ∈ region M c false ∪ region M c true := by rwa [region_union]
    have hOne (s : Bool) (hs : q ∈ region M c s) :
        glueSphereRegions M c (fun s q => ⟪A s q,Z q⟫_ℝ) q=⟪F q,Z q⟫_ℝ := by
      dsimp [F]
      rw [eqOn_glueSphereRegions A s hs,eqOn_glueSphereRegions (fun s q => ⟪A s q,Z q⟫_ℝ) s hs]
    exact hq'.elim (hOne false) (hOne true)
  have hZNorm : (∫ q, ‖Z q‖^2 ∂μ) ≤ ‖oneFormJetL2 V hV‖^2 := by
    rw [hμ,oneFormJetL2_norm_sq hV]
    have hI := (memLp_two_iff_integrable_sq_norm (memLp_oneFormJetRep hV).aestronglyMeasurable).mp
      (memLp_oneFormJetRep hV)
    have hI' := hI.congr (Eventually.of_forall (oneFormJetRep_norm_sq V))
    have hZ' : MemLp Z 2 (sphereVolume n) := hμ ▸ hZ
    have hI₁ := (memLp_two_iff_integrable_sq_norm hZ'.aestronglyMeasurable).mp hZ'
    apply integral_mono hI₁ hI'
    intro q
    exact le_add_of_nonneg_right (tensorNormSquared_nonneg _)
  change |∫ q, glueSphereRegions M c (fun s q => ⟪A s q,Z q⟫_ℝ) q ∂μ| ≤ _
  rw [hPair]
  have hh := abs_integral_inner_le_sq hF hZ
  rw [hFNorm] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have he := Real.sqrt_le_sqrt hZNorm
  rwa [Real.sqrt_sq (norm_nonneg _)] at he

end

end YauGap.Hodge
