module

public import YauGap.Definitions
public import YauGap.Geometry.PatchTransitions
public import YauGap.Geometry.ProjectionCoordinates
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Instances.Matrix

@[expose] public noncomputable section

open scoped ContDiff ENNReal InnerProductSpace MeasureTheory NNReal Topology
open Filter MeasureTheory Set

namespace YauGap

variable {n : ℕ}

/-- Induced area, normalized to agree with Lebesgue measure on Euclidean (n)-planes. -/
def surfaceMeasure (M : Set (E (n + 2))) : Measure (E (n + 2)) :=
  (μHE[n] : Measure (E (n + 2))).restrict M

private theorem euclideanHausdorffMeasure_image_le
    {D F : Type*} [EMetricSpace D] [MeasurableSpace D] [BorelSpace D]
    [EMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {K : ℝ≥0} {f : D → F} {S : Set D} (hf : LipschitzOnWith K f S) :
    μHE[n] (f '' S) ≤ (K : ℝ≥0∞) ^ n * μHE[n] S := by
  have h := hf.hausdorffMeasure_image_le (d := (n : ℝ)) (by positivity)
  simp only [ENNReal.rpow_natCast] at h
  simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
  calc
    _ ≤ _ * ((K : ℝ≥0∞) ^ n * μH[n] S) := mul_le_mul_right h _
    _ = _ := by ac_rfl

set_option maxHeartbeats 800000 in
/-- Compactness and regular charts imply finite induced area. -/
theorem surfaceMeasure_finite {M : Set (E (n + 2))}
    (hcompact : IsCompact M)
    (hcharts : ∀ x ∈ M, ∃ U X, Patch M U X ∧ x ∈ X '' U) :
    IsFiniteMeasure (surfaceMeasure M) := by
  refine ⟨?_⟩
  rw [surfaceMeasure, Measure.restrict_apply_univ]
  apply hcompact.measure_lt_top_of_nhdsWithin
  intro x hx
  obtain ⟨U, X, ⟨hU, hX, _, hEmb, V, hV, himage⟩, u, hu, rfl⟩ := hcharts x hx
  have hX1 : ContDiffAt ℝ 1 X u := (hX.contDiffAt (hU.mem_nhds hu)).of_le (by simp)
  obtain ⟨K, t, ht, hLip⟩ := hX1.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem ht (hU.mem_nhds hu))
  have hsub : IsOpen ((Subtype.val : U → E n) ⁻¹' Metric.ball u r) :=
    Metric.isOpen_ball.preimage continuous_subtypeVal
  obtain ⟨O, hO, hOeq⟩ := hEmb.isInducing.isOpen_iff.mp hsub
  have huO : X u ∈ O := by
    have h : (⟨u, hu⟩ : U) ∈ (U.domRestrict X) ⁻¹' O := by
      rw [hOeq]
      change u ∈ Metric.ball u r
      exact Metric.mem_ball_self hr
    change (U.domRestrict X) ⟨u, hu⟩ ∈ O
    exact h
  have huV : X u ∈ V := by
    have h : X u ∈ X '' U := ⟨u, hu, rfl⟩
    rw [himage] at h
    exact h.2
  refine ⟨(O ∩ V) ∩ M, inter_mem (nhdsWithin_le_nhds ((hO.inter hV).mem_nhds ⟨huO, huV⟩))
    self_mem_nhdsWithin, ?_⟩
  have hs : (O ∩ V) ∩ M ⊆ X '' Metric.ball u r := by
    rintro y ⟨⟨hyO, hyV⟩, hyM⟩
    have hy : y ∈ X '' U := himage.symm ▸ (show y ∈ M ∩ V from ⟨hyM, hyV⟩)
    obtain ⟨v, hv, rfl⟩ := hy
    have hpre : (⟨v, hv⟩ : U) ∈ (U.domRestrict X) ⁻¹' O := hyO
    rw [hOeq] at hpre
    exact ⟨v, hpre, rfl⟩
  have hLipBall : LipschitzOnWith K X (Metric.ball u r) :=
    hLip.mono (hball.trans inter_subset_left)
  have hfin : μHE[n] (Metric.ball u r) < ⊤ := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    exact Metric.isBounded_ball.measure_lt_top
  calc
    μHE[n] ((O ∩ V) ∩ M) ≤ μHE[n] (X '' Metric.ball u r) := measure_mono hs
    _ ≤ (K : ℝ≥0∞) ^ n * μHE[n] (Metric.ball u r) := euclideanHausdorffMeasure_image_le hLipBall
    _ < ⊤ := ENNReal.mul_lt_top (by rw [← ENNReal.coe_pow]; exact ENNReal.coe_lt_top) hfin

/-- Every ambient open neighborhood of a point of a regularly charted set has positive area
for the restricted measure. -/
theorem surfaceMeasure_pos_of_mem_open {M O : Set (E (n + 2))} {x : E (n + 2)}
    (hcharts : ∀ p ∈ M, ∃ U X, Patch M U X ∧ p ∈ X '' U)
    (hO : IsOpen O) (hx : x ∈ M) (hxO : x ∈ O) :
    0 < surfaceMeasure M O := by
  obtain ⟨U, X, ⟨hU, hX, hImm, _, V, _, himage⟩, u, hu, rfl⟩ := hcharts x hx
  have hXs : ContDiffAt ℝ ∞ X u := hX.contDiffAt (hU.mem_nhds hu)
  obtain ⟨Y, hYs, hleft⟩ := Geometry.exists_smoothLocalLeftInverse hXs (hImm u hu)
  have hY1 : ContDiffAt ℝ 1 Y (X u) := hYs.of_le (by simp)
  obtain ⟨K, t, ht, hLip⟩ := hY1.exists_lipschitzOnWith
  have hnear : ∀ᶠ v in 𝓝 u, v ∈ U ∧ X v ∈ O ∩ t ∧ Y (X v) = v := by
    filter_upwards [hU.mem_nhds hu, hXs.continuousAt.eventually_mem (inter_mem (hO.mem_nhds hxO) ht), hleft]
      with v hv hout hinv
    exact ⟨hv, hout, hinv⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hYX : Y '' (X '' Metric.ball u r) = Metric.ball u r := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rwa [(hball hv).2.2]
    · intro v hv
      exact ⟨X v, ⟨v, hv, rfl⟩, (hball hv).2.2⟩
  have hXt : X '' Metric.ball u r ⊆ t := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hball hv).2.1.2
  have hpos : 0 < μHE[n] (X '' Metric.ball u r) := by
    by_contra! h
    have hh := euclideanHausdorffMeasure_image_le (n := n) (hLip.mono hXt)
    rw [hYX, nonpos_iff_eq_zero.mp h, mul_zero, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hh
    exact (Metric.isOpen_ball.measure_pos volume ⟨u, Metric.mem_ball_self hr⟩).not_ge hh
  have hs : X '' Metric.ball u r ⊆ O ∩ M := by
    rintro _ ⟨v, hv, rfl⟩
    have h : X v ∈ X '' U := ⟨v, (hball hv).1, rfl⟩
    rw [himage] at h
    exact ⟨(hball hv).2.1.1, h.1⟩
  rw [surfaceMeasure, Measure.restrict_apply hO.measurableSet]
  exact hpos.trans_le (measure_mono hs)

theorem surfaceMeasure_pos {M : Set (E (n + 2))} (hM : Hypersurface M) :
    0 < surfaceMeasure M univ := by
  obtain ⟨x, hx⟩ := hM.2.1.nonempty
  exact surfaceMeasure_pos_of_mem_open hM.2.2.2.1 isOpen_univ hx (mem_univ x)

private theorem patch_tangent_le {M : Set (E (n + 2))} {U V : Set (E n)}
    {X Y : E n → E (n + 2)} {u v : E n}
    (hX : Patch M U X) (hY : Patch M V Y) (hu : u ∈ U) (hv : v ∈ V) (h : X u = Y v) :
    LinearMap.range (fderiv ℝ X u).toLinearMap ≤ LinearMap.range (fderiv ℝ Y v).toLinearMap := by
  obtain ⟨t, hts, htv, hcomp⟩ := Geometry.exists_smoothPatchTransition hX hY hu hv h
  have ht : DifferentiableAt ℝ t u := hts.differentiableAt (by simp)
  have hd : DifferentiableAt ℝ Y (t u) := by
    rw [htv]
    exact (hY.2.1.contDiffAt (hY.1.mem_nhds hv)).differentiableAt (by simp)
  have he : (Y ∘ t) =ᶠ[𝓝 u] X := hcomp.mono fun _ hz => hz.2
  have hh := (hd.hasFDerivAt.comp u ht.hasFDerivAt).fderiv
  rw [he.fderiv_eq, htv] at hh
  rintro _ ⟨a, rfl⟩
  exact ⟨fderiv ℝ t u a, (DFunLike.congr_fun hh a).symm⟩

/-- The orthogonal tangent projection agrees in any two regular charts. -/
theorem patch_tangent_eq {M : Set (E (n + 2))} {U V : Set (E n)}
    {X Y : E n → E (n + 2)} {u v : E n}
    (hX : Patch M U X) (hY : Patch M V Y) (hu : u ∈ U) (hv : v ∈ V) (h : X u = Y v) :
    tangent X u = tangent Y v := by
  exact congrArg (fun W : Submodule ℝ (E (n + 2)) => W.starProjection)
    (le_antisymm (patch_tangent_le hX hY hu hv h) (patch_tangent_le hY hX hv hu h.symm))

/-- The ambient orthogonal projection onto the tangent space supplied by a regular chart. -/
def surfaceTangent (M : Set (E (n + 2))) (x : E (n + 2)) :
    E (n + 2) →L[ℝ] E (n + 2) := by
  classical
  exact if h : ∃ P, ∃ U X u, Patch M U X ∧ u ∈ U ∧ X u = x ∧ P = tangent X u
    then h.choose else 0

theorem surfaceTangent_eq_chart {M : Set (E (n + 2))} {U : Set (E n)}
    {X : E n → E (n + 2)} {u : E n} (hX : Patch M U X) (hu : u ∈ U) :
    surfaceTangent M (X u) = tangent X u := by
  have h : ∃ P, ∃ V Y v, Patch M V Y ∧ v ∈ V ∧ Y v = X u ∧ P = tangent Y v :=
    ⟨tangent X u, U, X, u, hX, hu, rfl, rfl⟩
  unfold surfaceTangent
  rw [dite_eq_left h]
  obtain ⟨V, Y, v, hY, hv, he, hP⟩ := h.choose_spec
  exact hP.trans (patch_tangent_eq hY hX hv hu he)

/-- Tangential gradient of a smooth ambient representative. On a chart it represents
the differential of the restricted function with respect to the induced metric. -/
def surfaceGradient (M : Set (E (n + 2))) (f : E (n + 2) → ℝ) (x : E (n + 2)) : E (n + 2) :=
  surfaceTangent M x (gradient f x)

theorem inner_surfaceGradient_chartDiff {M : Set (E (n + 2))} {U : Set (E n)}
    {X : E n → E (n + 2)} {u : E n} {f : E (n + 2) → ℝ}
    (hX : Patch M U X) (hu : u ∈ U) (hf : DifferentiableAt ℝ f (X u)) (a : E n) :
    ⟪surfaceGradient M f (X u), fderiv ℝ X u a⟫_ℝ = fderiv ℝ (f ∘ X) u a := by
  have hd : DifferentiableAt ℝ X u := (hX.2.1.contDiffAt (hX.1.mem_nhds hu)).differentiableAt (by simp)
  rw [surfaceGradient, surfaceTangent_eq_chart hX hu]
  change ⟪Geometry.tangentProjection X u (gradient f (X u)), fderiv ℝ X u a⟫_ℝ = _
  rw [Geometry.tangentProjection, Submodule.inner_starProjection_left_eq_right]
  change ⟪gradient f (X u), Geometry.tangentProjection X u (fderiv ℝ X u a)⟫_ℝ = _
  rw [Geometry.tangentProjection_tangent, inner_gradient_left, fderiv_comp u hf hd,
    ContinuousLinearMap.comp_apply]

/-- The gradient of an ambient representative depends only on its restriction to the surface. -/
theorem surfaceGradient_congr {M : Set (E (n + 2))} {f g : E (n + 2) → ℝ}
    (hcharts : ∀ p ∈ M, ∃ U X, Patch M U X ∧ p ∈ X '' U)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (heq : EqOn f g M) :
    EqOn (surfaceGradient M f) (surfaceGradient M g) M := by
  intro x hx
  obtain ⟨U, X, hpatch, u, hu, rfl⟩ := hcharts x hx
  have hpull : f ∘ X =ᶠ[𝓝 u] g ∘ X := by
    obtain ⟨hU, _, _, _, V, _, himage⟩ := hpatch
    filter_upwards [hU.mem_nhds hu] with v hv
    have h : X v ∈ X '' U := ⟨v, hv, rfl⟩
    rw [himage] at h
    exact heq h.1
  let R := LinearMap.range (fderiv ℝ X u).toLinearMap
  let z := surfaceGradient M f (X u) - surfaceGradient M g (X u)
  have hz : z ∈ R := by
    change surfaceGradient M f (X u) - surfaceGradient M g (X u) ∈ R
    rw [surfaceGradient, surfaceGradient, surfaceTangent_eq_chart hpatch hu]
    exact R.sub_mem (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _)
  obtain ⟨a, ha⟩ := hz
  have hza : ⟪z, fderiv ℝ X u a⟫_ℝ = 0 := by
    change ⟪surfaceGradient M f (X u) - surfaceGradient M g (X u), fderiv ℝ X u a⟫_ℝ = 0
    rw [inner_sub_left, inner_surfaceGradient_chartDiff hpatch hu (hf _) a,
      inner_surfaceGradient_chartDiff hpatch hu (hg _) a, hpull.fderiv_eq, sub_self]
  have hzz : ⟪z, z⟫_ℝ = 0 := (congrArg (fun w => ⟪z, w⟫_ℝ) ha.symm).trans hza
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzz)

/-- The bilinear Dirichlet form of two smooth representatives. -/
def dirichletForm (M : Set (E (n + 2))) (f g : E (n + 2) → ℝ) : ℝ :=
  ∫ x, ⟪surfaceGradient M f x, surfaceGradient M g x⟫_ℝ ∂surfaceMeasure M

/-- The total Dirichlet energy of a smooth representative. -/
def dirichletEnergy (M : Set (E (n + 2))) (f : E (n + 2) → ℝ) : ℝ :=
  ∫ x, ‖surfaceGradient M f x‖ ^ 2 ∂surfaceMeasure M

theorem dirichletForm_self (M : Set (E (n + 2))) (f : E (n + 2) → ℝ) :
    dirichletForm M f f = dirichletEnergy M f := by
  simp only [dirichletForm, dirichletEnergy, real_inner_self_eq_norm_sq]

/-- The squared (L^2) norm of the restriction of a smooth representative. -/
def surfaceMass (M : Set (E (n + 2))) (f : E (n + 2) → ℝ) : ℝ :=
  ∫ x, (f x) ^ 2 ∂surfaceMeasure M

/-- Mean-zero Rayleigh quotient of a nonzero smooth test function. -/
def rayleighQuotient (M : Set (E (n + 2))) (f : E (n + 2) → ℝ) : ℝ :=
  dirichletEnergy M f / surfaceMass M f

/-- The Rayleigh quotient is independent of the chosen smooth ambient extension. -/
theorem rayleighQuotient_congr {M : Set (E (n + 2))} {f g : E (n + 2) → ℝ}
    (hM : Hypersurface M) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (heq : EqOn f g M) : rayleighQuotient M f = rayleighQuotient M g := by
  have hmem : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
  have hgrad := surfaceGradient_congr hM.2.2.2.1 hf hg heq
  have henergy : dirichletEnergy M f = dirichletEnergy M g :=
    integral_congr_ae (hmem.mono fun x hx => congrArg (fun w => ‖w‖ ^ 2) (hgrad hx))
  have hmass : surfaceMass M f = surfaceMass M g :=
    integral_congr_ae (hmem.mono fun x hx => congrArg (fun r : ℝ => r ^ 2) (heq hx))
  rw [rayleighQuotient, rayleighQuotient, henergy, hmass]

/-- Ambient smooth functions whose restrictions have zero mean and positive squared norm. -/
def RayleighTest (M : Set (E (n + 2))) (f : E (n + 2) → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ (∫ x, f x ∂surfaceMeasure M) = 0 ∧ 0 < surfaceMass M f

theorem dirichletEnergy_nonneg (M : Set (E (n + 2))) (f : E (n + 2) → ℝ) :
    0 ≤ dirichletEnergy M f :=
  integral_nonneg fun _ => sq_nonneg _

theorem rayleighQuotient_nonneg (M : Set (E (n + 2))) (f : E (n + 2) → ℝ) :
    0 ≤ rayleighQuotient M f :=
  div_nonneg (dirichletEnergy_nonneg M f) (integral_nonneg fun _ => sq_nonneg _)

private theorem continuousOn_gramProjection {M : Set (E (n + 2))} {U : Set (E n)}
    {X : E n → E (n + 2)} (hX : Patch M U X) {w : E n → E (n + 2)}
    (hw : ContinuousOn w U) : ContinuousOn (fun u => Geometry.gramProjection X u (w u)) U := by
  let v (i : Fin n) (u : E n) := fderiv ℝ X u (Geometry.coordinateVector i)
  have hd := hX.2.1.continuousOn_fderiv_of_isOpen hX.1 (by simp)
  have hv (i : Fin n) : ContinuousOn (v i) U := hd.clm_apply continuousOn_const
  have hg : ContinuousOn (Geometry.localGram X) U := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (hv i).inner (hv j)
  have hgi : ContinuousOn (fun u => (Geometry.localGram X u)⁻¹) U := by
    intro u hu
    have hi : ContinuousAt Ring.inverse (Geometry.localGram X u).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (Geometry.localGram_det_ne_zero (hX.2.2.1 u hu))
    exact (continuousAt_matrix_inv _ hi).comp_continuousWithinAt (hg u hu)
  have hentry (i j : Fin n) :
      ContinuousOn (fun u => (Geometry.localGram X u)⁻¹ i j) U :=
    (continuousOn_pi.mp (continuousOn_pi.mp hgi i)) j
  unfold Geometry.gramProjection
  apply continuousOn_finsetSum
  intro i _
  have hcoeff : ContinuousOn
      (fun u => ((Geometry.localGram X u)⁻¹.mulVec (fun j => ⟪v j u, w u⟫_ℝ)) i) U := by
    simp only [Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun j _ => (hentry i j).mul ((hv j).inner hw)
  exact hcoeff.smul (hv i)

/-- Smooth ambient representatives give continuous tangential gradients on the hypersurface. -/
theorem continuousOn_surfaceGradient {M : Set (E (n + 2))} {f : E (n + 2) → ℝ}
    (hcharts : ∀ p ∈ M, ∃ U X, Patch M U X ∧ p ∈ X '' U) (hf : ContDiff ℝ 1 f) :
    ContinuousOn (surfaceGradient M f) M := by
  apply continuousOn_of_locally_continuousOn
  intro p hp
  obtain ⟨U, X, hpatch, u, hu, rfl⟩ := hcharts p hp
  have hfull := hpatch
  obtain ⟨hU, hSmooth, hImm, hEmb, V, hV, himage⟩ := hpatch
  refine ⟨V, hV, ?_, ?_⟩
  · have h : X u ∈ X '' U := ⟨u, hu, rfl⟩
    rw [himage] at h
    exact h.2
  · have hg : Continuous (gradient f) :=
      (InnerProductSpace.toDual ℝ (E (n + 2))).symm.continuous.comp (hf.continuous_fderiv (by simp))
    have hpull : ContinuousOn (surfaceGradient M f ∘ X) U := by
      refine (continuousOn_gramProjection hfull (hg.comp_continuousOn hSmooth.continuousOn)).congr ?_
      intro v hv
      change surfaceGradient M f (X v) = _
      rw [surfaceGradient, surfaceTangent_eq_chart hfull hv]
      exact Geometry.tangentProjection_eq_gramProjection (hImm v hv) _
    rw [← himage, continuousOn_iff_continuous_domRestrict]
    let hRange : Set.range (U.domRestrict X) = X '' U := by
      ext y
      exact ⟨fun ⟨v, hv⟩ => ⟨v, v.property, hv⟩, fun ⟨v, hv, he⟩ => ⟨⟨v, hv⟩, he⟩⟩
    let e := hEmb.toHomeomorph.trans (Homeomorph.setCongr hRange)
    have he : ((X '' U).domRestrict (surfaceGradient M f)) =
        (U.domRestrict (surfaceGradient M f ∘ X)) ∘ e.symm := by
      funext y
      have hy := congrArg Subtype.val (e.apply_symm_apply y)
      exact (congrArg (surfaceGradient M f) hy).symm
    rw [he]
    exact (continuousOn_iff_continuous_domRestrict.mp hpull).comp e.symm.continuous

private theorem surfaceIntegrable_of_continuousOn {M : Set (E (n + 2))} {g : E (n + 2) → ℝ}
    (hM : Hypersurface M) (hg : ContinuousOn g M) : Integrable g (surfaceMeasure M) := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have h := hg.integrableOn_compact (μ := surfaceMeasure M) hM.1
  change Integrable g ((surfaceMeasure M).restrict M) at h
  simpa only [surfaceMeasure, Measure.restrict_restrict hM.1.measurableSet, inter_self] using h

/-- The energy density of a smooth representative is integrable for the induced area. -/
theorem integrable_surfaceGradient_sq {M : Set (E (n + 2))} {f : E (n + 2) → ℝ}
    (hM : Hypersurface M) (hf : ContDiff ℝ 1 f) :
    Integrable (fun x => ‖surfaceGradient M f x‖ ^ 2) (surfaceMeasure M) :=
  surfaceIntegrable_of_continuousOn hM ((continuousOn_surfaceGradient hM.2.2.2.1 hf).norm.pow 2)

theorem integrable_surfaceGradient_inner {M : Set (E (n + 2))} {f g : E (n + 2) → ℝ}
    (hM : Hypersurface M) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Integrable (fun x => ⟪surfaceGradient M f x, surfaceGradient M g x⟫_ℝ) (surfaceMeasure M) :=
  surfaceIntegrable_of_continuousOn hM
    ((continuousOn_surfaceGradient hM.2.2.2.1 hf).inner (continuousOn_surfaceGradient hM.2.2.2.1 hg))

/-- Positive area on all relatively open neighborhoods detects a nonzero restriction. -/
theorem surfaceMass_pos {M : Set (E (n + 2))} {f : E (n + 2) → ℝ} {x : E (n + 2)}
    (hM : Hypersurface M) (hf : Continuous f) (hx : x ∈ M) (hfx : f x ≠ 0) :
    0 < surfaceMass M f := by
  rw [surfaceMass, integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _)
    (surfaceIntegrable_of_continuousOn hM ((hf.pow 2).continuousOn))]
  let O : Set (E (n + 2)) := {y | f y ≠ 0}
  have hO : IsOpen O := isOpen_ne_fun hf continuous_const
  exact (surfaceMeasure_pos_of_mem_open hM.2.2.2.1 hO hx hfx).trans_le
    (measure_mono fun y hy => pow_ne_zero 2 hy)

private theorem exists_smooth_nonconstant {M : Set (E (n + 2))}
    (hM : Hypersurface M) (hn : 0 < n) :
    ∃ f : E (n + 2) → ℝ, ContDiff ℝ ∞ f ∧ ∀ c : ℝ, ∃ x ∈ M, f x ≠ c := by
  obtain ⟨x, hx⟩ := hM.2.1.nonempty
  obtain ⟨U, X, ⟨hU, hX, hImm, _, V, _, himage⟩, u, hu, rfl⟩ := hM.2.2.2.1 x hx
  let i : Fin n := ⟨0, hn⟩
  let a : E n := Geometry.coordinateVector i
  have ha : a ≠ 0 := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ne_zero i
  let w := fderiv ℝ X u a
  have hw : w ≠ 0 := by
    intro hw
    apply ha
    exact hImm u hu (hw.trans (map_zero _).symm)
  let L : E (n + 2) →L[ℝ] ℝ := innerSL ℝ w
  refine ⟨L, L.contDiff, ?_⟩
  intro c
  by_contra! hconst
  have heq : (L ∘ X) =ᶠ[𝓝 u] fun _ => c := by
    filter_upwards [hU.mem_nhds hu] with v hv
    have h : X v ∈ X '' U := ⟨v, hv, rfl⟩
    rw [himage] at h
    exact hconst (X v) h.1
  have hd := (hX.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)
  have he := (L.fderiv_comp_left hd).symm.trans (heq.fderiv_eq.trans (fderiv_const_apply c))
  have hz := DFunLike.congr_fun he a
  change ⟪w, w⟫_ℝ = 0 at hz
  exact hw (inner_self_eq_zero.mp hz)

/-- A positive-dimensional hypersurface has a smooth admissible Rayleigh test. -/
theorem exists_rayleighTest {M : Set (E (n + 2))} (hM : Hypersurface M) (hn : 0 < n) :
    ∃ f, RayleighTest M f := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  obtain ⟨g, hg, hnonconst⟩ := exists_smooth_nonconstant hM hn
  let c := (∫ x, g x ∂surfaceMeasure M) / (surfaceMeasure M).real univ
  let f (x : E (n + 2)) := g x - c
  have hf : ContDiff ℝ ∞ f := hg.sub contDiff_const
  obtain ⟨x, hx, hgx⟩ := hnonconst c
  refine ⟨f, hf, ?_, surfaceMass_pos hM hf.continuous hx (sub_ne_zero.mpr hgx)⟩
  have hdenom : 0 < (surfaceMeasure M).real univ :=
    ENNReal.toReal_pos (surfaceMeasure_pos hM).ne' (measure_ne_top _ _)
  change (∫ x, g x - c ∂surfaceMeasure M) = 0
  rw [integral_sub (surfaceIntegrable_of_continuousOn hM hg.continuous.continuousOn)
    (integrable_const c), integral_const, smul_eq_mul]
  dsimp only [c]
  field_simp
  ring

end YauGap
