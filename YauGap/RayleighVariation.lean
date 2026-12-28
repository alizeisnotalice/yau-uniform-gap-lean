module

public import YauGap.Rayleigh
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter MeasureTheory Set

namespace YauGap

variable {n : ℕ} {M : Set (E (n + 2))}

/-- The range of Rayleigh quotients over admissible smooth functions. -/
def rayleighValues (M : Set (E (n + 2))) : Set ℝ :=
  rayleighQuotient M '' {f | RayleighTest M f}

/-- The infimum over the smooth zero-mean Rayleigh tests. -/
def firstRayleighValue (M : Set (E (n + 2))) : ℝ :=
  sInf (rayleighValues M)

theorem rayleighValues_nonempty (hM : Hypersurface M) (hn : 0 < n) :
    (rayleighValues M).Nonempty := by
  obtain ⟨f, hf⟩ := exists_rayleighTest hM hn
  exact ⟨_, f, hf, rfl⟩

theorem bddBelow_rayleighValues (M : Set (E (n + 2))) :
    BddBelow (rayleighValues M) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨f, _, rfl⟩
  exact rayleighQuotient_nonneg M f

theorem isGLB_firstRayleighValue (hM : Hypersurface M) (hn : 0 < n) :
    IsGLB (rayleighValues M) (firstRayleighValue M) :=
  isGLB_csInf (rayleighValues_nonempty hM hn) (bddBelow_rayleighValues M)

theorem firstRayleighValue_nonneg (hM : Hypersurface M) (hn : 0 < n) :
    0 ≤ firstRayleighValue M := by
  apply le_csInf (rayleighValues_nonempty hM hn)
  rintro _ ⟨f, _, rfl⟩
  exact rayleighQuotient_nonneg M f

theorem firstRayleighValue_le {f : E (n + 2) → ℝ} (hf : RayleighTest M f) :
    firstRayleighValue M ≤ rayleighQuotient M f :=
  csInf_le (bddBelow_rayleighValues M) ⟨f, hf, rfl⟩

theorem exists_rayleighTest_lt_firstRayleighValue_add (hM : Hypersurface M) (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f, RayleighTest M f ∧ rayleighQuotient M f < firstRayleighValue M + ε := by
  obtain ⟨_, ⟨f, hf, rfl⟩, h⟩ := exists_lt_of_csInf_lt (rayleighValues_nonempty hM hn)
    (lt_add_of_pos_right (firstRayleighValue M) hε)
  exact ⟨f, hf, h⟩

/-- The (L^2) pairing formed with the induced surface area. -/
def surfaceInner (M : Set (E (n + 2))) (f g : E (n + 2) → ℝ) : ℝ :=
  ∫ x, f x * g x ∂surfaceMeasure M

theorem surfaceInner_self (f : E (n + 2) → ℝ) : surfaceInner M f f = surfaceMass M f := by
  simp only [surfaceInner, surfaceMass, pow_two]

private theorem integrable_surface_of_continuous (hM : Hypersurface M) {f : E (n + 2) → ℝ}
    (hf : Continuous f) : Integrable f (surfaceMeasure M) := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have h := hf.continuousOn.integrableOn_compact (μ := surfaceMeasure M) hM.1
  change Integrable f ((surfaceMeasure M).restrict M) at h
  simpa only [surfaceMeasure, Measure.restrict_restrict_of_subset (Subset.rfl : M ⊆ M)] using h

private theorem integral_quadratic_terms {a b c : E (n + 2) → ℝ}
    (ha : Integrable a (surfaceMeasure M)) (hb : Integrable b (surfaceMeasure M))
    (hc : Integrable c (surfaceMeasure M)) (t : ℝ) :
    (∫ x, a x + (2 * t) * b x + t ^ 2 * c x ∂surfaceMeasure M) =
      (∫ x, a x ∂surfaceMeasure M) + (2 * t) * (∫ x, b x ∂surfaceMeasure M) +
        t ^ 2 * (∫ x, c x ∂surfaceMeasure M) := by
  have hab : Integrable (fun x => a x + (2 * t) * b x) (surfaceMeasure M) :=
    ha.add (hb.const_mul (2 * t))
  rw [integral_add hab (hc.const_mul (t ^ 2)), integral_add ha (hb.const_mul (2 * t)),
    integral_const_mul, integral_const_mul]

theorem surfaceMass_add_mul (hM : Hypersurface M) {f g : E (n + 2) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    surfaceMass M (fun x => f x + t * g x) =
      surfaceMass M f + 2 * t * surfaceInner M f g + t ^ 2 * surfaceMass M g := by
  unfold surfaceMass surfaceInner
  calc
    _ = ∫ x, f x ^ 2 + (2 * t) * (f x * g x) + t ^ 2 * g x ^ 2 ∂surfaceMeasure M :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    _ = _ := integral_quadratic_terms (integrable_surface_of_continuous hM (hf.pow 2))
      (integrable_surface_of_continuous hM (hf.mul hg))
      (integrable_surface_of_continuous hM (hg.pow 2)) t

theorem surfaceGradient_add_mul {f g : E (n + 2) → ℝ} {x : E (n + 2)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (t : ℝ) :
    surfaceGradient M (fun y => f y + t * g y) x =
      surfaceGradient M f x + t • surfaceGradient M g x := by
  have hd : fderiv ℝ (fun y => f y + t * g y) x = fderiv ℝ f x + t • fderiv ℝ g x :=
    (hf.hasFDerivAt.add (hg.hasFDerivAt.const_mul t)).fderiv
  unfold surfaceGradient gradient
  rw [hd]
  simp

theorem surfaceGradient_sub_const (f : E (n + 2) → ℝ) (c : ℝ) (x : E (n + 2)) :
    surfaceGradient M (fun y => f y - c) x = surfaceGradient M f x := by
  unfold surfaceGradient gradient
  rw [fderiv_sub_const]

theorem dirichletEnergy_add_mul (hM : Hypersurface M) {f g : E (n + 2) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (t : ℝ) :
    dirichletEnergy M (fun x => f x + t * g x) =
      dirichletEnergy M f + 2 * t * dirichletForm M f g + t ^ 2 * dirichletEnergy M g := by
  unfold dirichletEnergy dirichletForm
  calc
    _ = ∫ x, ‖surfaceGradient M f x‖ ^ 2 +
        (2 * t) * ⟪surfaceGradient M f x, surfaceGradient M g x⟫_ℝ +
        t ^ 2 * ‖surfaceGradient M g x‖ ^ 2 ∂surfaceMeasure M := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change ‖surfaceGradient M (fun x => f x + t * g x) x‖ ^ 2 = _
        rw [surfaceGradient_add_mul (hf.differentiable_one x) (hg.differentiable_one x),
          norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs]
        rw [mul_pow, sq_abs]
        ring
    _ = _ := integral_quadratic_terms (integrable_surfaceGradient_sq hM hf)
      (integrable_surfaceGradient_inner hM hf hg) (integrable_surfaceGradient_sq hM hg) t

/-- The Rayleigh lower bound in homogeneous form also holds for a zero-mass function. -/
theorem firstRayleighValue_mul_surfaceMass_le {f : E (n + 2) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hmean : (∫ x, f x ∂surfaceMeasure M) = 0) :
    firstRayleighValue M * surfaceMass M f ≤ dirichletEnergy M f := by
  have hmass : 0 ≤ surfaceMass M f := integral_nonneg fun _ => sq_nonneg _
  rcases hmass.eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero]
    exact dirichletEnergy_nonneg M f
  · exact (le_div_iff₀ hpos).mp (firstRayleighValue_le ⟨hf, hmean, hpos⟩)

private theorem quadratic_linear_eq_zero {a b : ℝ}
    (h : ∀ t : ℝ, 0 ≤ (2 * a) * t + b * t ^ 2) : a = 0 := by
  let p (t : ℝ) := (2 * a) * t + b * t ^ 2
  have hmin : IsLocalMin p 0 := Eventually.of_forall fun t => by simpa [p] using h t
  have hd : HasDerivAt p (2 * a) 0 := by
    have hpoly := (((hasDerivAt_id' (x := (0 : ℝ))).const_mul (2 * a)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul b))
    change HasDerivAt p _ 0 at hpoly
    simpa using hpoly
  have hzero := hmin.hasDerivAt_eq_zero hd
  linarith

private theorem dirichletForm_eq_of_minimizer_mean_zero (hM : Hypersurface M)
    {f g : E (n + 2) → ℝ} (hf : RayleighTest M f)
    (hmin : rayleighQuotient M f = firstRayleighValue M)
    (hg : ContDiff ℝ ∞ g) (hmean : (∫ x, g x ∂surfaceMeasure M) = 0) :
    dirichletForm M f g = firstRayleighValue M * surfaceInner M f g := by
  have hstationary : dirichletEnergy M f = firstRayleighValue M * surfaceMass M f :=
    (div_eq_iff hf.2.2.ne').mp hmin
  have hpoly (t : ℝ) :
      0 ≤ (2 * (dirichletForm M f g - firstRayleighValue M * surfaceInner M f g)) * t +
        (dirichletEnergy M g - firstRayleighValue M * surfaceMass M g) * t ^ 2 := by
    have hsmooth : ContDiff ℝ ∞ (fun x => f x + t * g x) :=
      hf.1.add (contDiff_const.mul hg)
    have hz : (∫ x, f x + t * g x ∂surfaceMeasure M) = 0 := by
      have hfi := integrable_surface_of_continuous hM hf.1.continuous
      have hgi := integrable_surface_of_continuous hM hg.continuous
      rw [integral_add hfi (hgi.const_mul t), integral_const_mul, hf.2.1, hmean, mul_zero, add_zero]
    have hh := firstRayleighValue_mul_surfaceMass_le hsmooth hz
    rw [surfaceMass_add_mul hM hf.1.continuous hg.continuous,
      dirichletEnergy_add_mul hM (hf.1.of_le (by simp)) (hg.of_le (by simp)), hstationary] at hh
    linarith only [hh]
  exact sub_eq_zero.mp (quadratic_linear_eq_zero hpoly)

/-- An admissible smooth minimizer of the Rayleigh quotient satisfies the weak eigenvalue
equation against all smooth ambient representatives. -/
theorem dirichletForm_eq_of_rayleigh_minimizer (hM : Hypersurface M) {f : E (n + 2) → ℝ}
    (hf : RayleighTest M f) (hmin : rayleighQuotient M f = firstRayleighValue M)
    (g : E (n + 2) → ℝ) (hg : ContDiff ℝ ∞ g) :
    dirichletForm M f g = firstRayleighValue M * surfaceInner M f g := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  let c := (∫ x, g x ∂surfaceMeasure M) / (surfaceMeasure M).real univ
  let g₀ (x : E (n + 2)) := g x - c
  have hgi := integrable_surface_of_continuous hM hg.continuous
  have hfi := integrable_surface_of_continuous hM hf.1.continuous
  have hdenom : 0 < (surfaceMeasure M).real univ :=
    ENNReal.toReal_pos (surfaceMeasure_pos hM).ne' (measure_ne_top _ _)
  have hsmooth : ContDiff ℝ ∞ g₀ := hg.sub contDiff_const
  have hmean : (∫ x, g₀ x ∂surfaceMeasure M) = 0 := by
    change (∫ x, g x - c ∂surfaceMeasure M) = 0
    rw [integral_sub hgi (integrable_const c), integral_const, smul_eq_mul]
    dsimp only [c]
    field_simp
    ring
  have hform : dirichletForm M f g₀ = dirichletForm M f g := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change ⟪surfaceGradient M f x, surfaceGradient M (fun y => g y - c) x⟫_ℝ =
        ⟪surfaceGradient M f x, surfaceGradient M g x⟫_ℝ
      rw [surfaceGradient_sub_const]
  have hmass : surfaceInner M f g₀ = surfaceInner M f g := by
    unfold surfaceInner
    calc
      _ = ∫ x, f x * g x - c * f x ∂surfaceMeasure M :=
        integral_congr_ae (Eventually.of_forall fun x => by dsimp [g₀]; ring)
      _ = _ := by
        have hprod : Integrable (fun x => f x * g x) (surfaceMeasure M) :=
          integrable_surface_of_continuous hM (hf.1.continuous.mul hg.continuous)
        rw [integral_sub hprod (hfi.const_mul c), integral_const_mul, hf.2.1, mul_zero, sub_zero]
  simpa only [hform, hmass] using dirichletForm_eq_of_minimizer_mean_zero hM hf hmin hsmooth hmean

/-- For an admissible smooth function, the weak equation at the infimum also implies attainment. -/
theorem rayleigh_minimizer_iff_weak (hM : Hypersurface M) {f : E (n + 2) → ℝ}
    (hf : RayleighTest M f) :
    rayleighQuotient M f = firstRayleighValue M ↔
      ∀ g, ContDiff ℝ ∞ g → dirichletForm M f g = firstRayleighValue M * surfaceInner M f g := by
  constructor
  · intro hmin
    exact dirichletForm_eq_of_rayleigh_minimizer hM hf hmin
  · intro hweak
    have h := hweak f hf.1
    rw [dirichletForm_self, surfaceInner_self] at h
    exact (div_eq_iff hf.2.2.ne').mpr h

/-- A nonzero tangential gradient at a point of the surface gives positive total energy. -/
theorem dirichletEnergy_pos_of_gradient_ne_zero (hM : Hypersurface M)
    {f : E (n + 2) → ℝ} (hf : ContDiff ℝ 1 f) {x : E (n + 2)} (hx : x ∈ M)
    (hfx : surfaceGradient M f x ≠ 0) :
    0 < dirichletEnergy M f := by
  have hc := continuousOn_iff_continuous_domRestrict.mp (continuousOn_surfaceGradient hM.2.2.2.1 hf)
  let S : Set M := {y | surfaceGradient M f y ≠ 0}
  have hS : IsOpen S := isOpen_ne_fun hc continuous_const
  obtain ⟨O, hO, hOS⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hS
  have hxO : x ∈ O := by
    have h : (⟨x, hx⟩ : M) ∈ (Subtype.val : M → E (n + 2)) ⁻¹' O := by
      rw [hOS]
      exact hfx
    exact h
  have hpos := surfaceMeasure_pos_of_mem_open hM.2.2.2.1 hO hx hxO
  have hOms : surfaceMeasure M (O ∩ M) = surfaceMeasure M O := by
    rw [surfaceMeasure, Measure.restrict_apply (hO.measurableSet.inter hM.1.measurableSet),
      Measure.restrict_apply hO.measurableSet, inter_assoc, inter_self]
  have hsubset : O ∩ M ⊆ Function.support (fun y => ‖surfaceGradient M f y‖ ^ 2) := by
    rintro y ⟨hyO, hyM⟩
    have h : (⟨y, hyM⟩ : M) ∈ (Subtype.val : M → E (n + 2)) ⁻¹' O := hyO
    rw [hOS] at h
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
  rw [dirichletEnergy, integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _)
    (integrable_surfaceGradient_sq hM hf)]
  exact (hOms.symm ▸ hpos).trans_le (measure_mono hsubset)

private theorem locallyConstant_of_surfaceGradient_eq_zero (hM : Hypersurface M)
    {f : E (n + 2) → ℝ} (hf : ContDiff ℝ 1 f)
    (hgrad : ∀ x ∈ M, surfaceGradient M f x = 0) :
    IsLocallyConstant (M.domRestrict f) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  rintro ⟨x, hx⟩
  obtain ⟨U, X, hpatch, u, hu, rfl⟩ := hM.2.2.2.1 x hx
  have hp := hpatch
  obtain ⟨hU, hX, _, hEmb, V, hV, hImg⟩ := hpatch
  have hmem (v : E n) (hv : v ∈ U) : X v ∈ M := by
    have h : X v ∈ X '' U := ⟨v, hv, rfl⟩
    rw [hImg] at h
    exact h.1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hu)
  have hsu : IsOpen ((Subtype.val : U → E n) ⁻¹' Metric.ball u r) :=
    Metric.isOpen_ball.preimage continuous_subtypeVal
  obtain ⟨O, hO, hOeq⟩ := hEmb.isInducing.isOpen_iff.mp hsu
  have huO : X u ∈ O := by
    have h : (⟨u, hu⟩ : U) ∈ (U.domRestrict X) ⁻¹' O := by
      rw [hOeq]
      change u ∈ Metric.ball u r
      exact Metric.mem_ball_self hr
    exact h
  have huV : X u ∈ V := by
    have h : X u ∈ X '' U := ⟨u, hu, rfl⟩
    rw [hImg] at h
    exact h.2
  refine ⟨(Subtype.val : M → E (n + 2)) ⁻¹' (O ∩ V),
    (hO.inter hV).preimage continuous_subtypeVal, ⟨huO, huV⟩, ?_⟩
  rintro ⟨y, hy⟩ ⟨hyO, hyV⟩
  have hyImg : y ∈ X '' U := hImg.symm ▸ (show y ∈ M ∩ V from ⟨hy, hyV⟩)
  obtain ⟨v, hv, rfl⟩ := hyImg
  have hpre : (⟨v, hv⟩ : U) ∈ (U.domRestrict X) ⁻¹' O := hyO
  rw [hOeq] at hpre
  have hvball : v ∈ Metric.ball u r := hpre
  have hd (w : E n) (hw : w ∈ Metric.ball u r) : DifferentiableAt ℝ (f ∘ X) w :=
    (hf.differentiable_one (X w)).comp w
      ((hX.contDiffAt (hU.mem_nhds (hball hw))).differentiableAt (by simp))
  have hzero : EqOn (fderiv ℝ (f ∘ X)) 0 (Metric.ball u r) := by
    intro w hw
    ext a
    have h := inner_surfaceGradient_chartDiff hp (hball hw) (hf.differentiable_one (X w)) a
    rw [hgrad (X w) (hmem w (hball hw)), inner_zero_left] at h
    exact h.symm
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball u r).isPreconnected
    (fun w hw => (hd w hw).differentiableWithinAt) hzero hvball (Metric.mem_ball_self hr)

/-- A smooth representative has zero energy exactly when its restriction is constant
on the connected hypersurface. -/
theorem dirichletEnergy_eq_zero_iff (hM : Hypersurface M) {f : E (n + 2) → ℝ}
    (hf : ContDiff ℝ 1 f) :
    dirichletEnergy M f = 0 ↔ ∃ c : ℝ, EqOn f (fun _ => c) M := by
  constructor
  · intro hz
    have hgrad (x : E (n + 2)) (hx : x ∈ M) : surfaceGradient M f x = 0 := by
      by_contra hx'
      exact (dirichletEnergy_pos_of_gradient_ne_zero hM hf hx hx').ne' hz
    have hlocal := locallyConstant_of_surfaceGradient_eq_zero hM hf hgrad
    let : ConnectedSpace M := isConnected_iff_connectedSpace.mp hM.2.1
    obtain ⟨p, hp⟩ := hM.2.1.nonempty
    exact ⟨f p, fun x hx => hlocal.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨p, hp⟩⟩
  · rintro ⟨c, hc⟩
    have heq := surfaceGradient_congr hM.2.2.2.1 hf.differentiable_one (differentiable_const c) hc
    have hmem : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
    have hz (x : E (n + 2)) : surfaceGradient M (fun _ => c) x = 0 := by
      unfold surfaceGradient gradient
      rw [fderiv_const_apply, map_zero, map_zero]
    unfold dirichletEnergy
    calc
      _ = ∫ _ : E (n + 2), (0 : ℝ) ∂surfaceMeasure M := by
        apply integral_congr_ae
        exact hmem.mono fun x hx => by
          change ‖surfaceGradient M f x‖ ^ 2 = 0
          rw [heq hx, hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      _ = 0 := integral_zero _ _

/-- An admissible zero-mean test with positive mass has strictly positive energy. -/
theorem dirichletEnergy_pos_of_rayleighTest (hM : Hypersurface M) {f : E (n + 2) → ℝ}
    (hf : RayleighTest M f) : 0 < dirichletEnergy M f := by
  apply lt_of_le_of_ne (dirichletEnergy_nonneg M f)
  intro hz
  obtain ⟨c, hc⟩ := (dirichletEnergy_eq_zero_iff hM (hf.1.of_le (by simp))).mp hz.symm
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hmem : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
  have hdenom : 0 < (surfaceMeasure M).real univ :=
    ENNReal.toReal_pos (surfaceMeasure_pos hM).ne' (measure_ne_top _ _)
  have hmean_eq : (∫ x, f x ∂surfaceMeasure M) = ∫ _ : E (n + 2), c ∂surfaceMeasure M :=
    integral_congr_ae (hmem.mono fun _ hx => hc hx)
  rw [hf.2.1, integral_const, smul_eq_mul] at hmean_eq
  have hc0 : c = 0 := (mul_eq_zero.mp hmean_eq.symm).resolve_left hdenom.ne'
  have hnull : surfaceMass M f = 0 := by
    unfold surfaceMass
    calc
      _ = ∫ _ : E (n + 2), (0 : ℝ) ∂surfaceMeasure M := by
        apply integral_congr_ae
        exact hmem.mono fun x hx => by
          change f x ^ 2 = 0
          rw [hc hx, hc0, zero_pow (by decide : 2 ≠ 0)]
      _ = 0 := integral_zero _ _
  exact hf.2.2.ne' hnull

theorem rayleighQuotient_pos (hM : Hypersurface M) {f : E (n + 2) → ℝ}
    (hf : RayleighTest M f) : 0 < rayleighQuotient M f :=
  div_pos (dirichletEnergy_pos_of_rayleighTest hM hf) hf.2.2

/-- The infimum is positive whenever it is achieved by an admissible smooth test. -/
theorem firstRayleighValue_pos_of_attainment (hM : Hypersurface M) {f : E (n + 2) → ℝ}
    (hf : RayleighTest M f) (hmin : rayleighQuotient M f = firstRayleighValue M) :
    0 < firstRayleighValue M :=
  hmin ▸ rayleighQuotient_pos hM hf

end YauGap
