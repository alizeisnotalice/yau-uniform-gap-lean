module

public import YauGap.Hodge.ScalarGradient
public import YauGap.Limit.Poisson

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

def traceRadiusBump : ContDiffBump (1 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private theorem traceRadiusBump_eventually_zero :
    (traceRadiusBump : ℝ → ℝ) =ᶠ[𝓝 0] 0 := by
  apply notMem_tsupport_iff_eventuallyEq.mp
  rw [traceRadiusBump.tsupport_eq]
  norm_num [traceRadiusBump, mem_closedBall, Real.dist_eq]

/-- Smooth global extension equal to the radial tangent field near the unit sphere. -/
def traceRadialExtension (V : LocalAmbient n → LocalAmbient n) (q : LocalAmbient n) : LocalAmbient n :=
  traceRadiusBump (⟪q,q⟫_ℝ) • radialTangentField V q

theorem contDiff_traceRadialExtension {V : LocalAmbient n → LocalAmbient n}
    (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (traceRadialExtension V) := by
  let R := fun q : LocalAmbient n => ⟪q,q⟫_ℝ
  have hR : ContDiff ℝ ∞ R := contDiff_id.inner ℝ contDiff_id
  let g := traceRadiusBump ∘ R
  have hg : ContDiff ℝ ∞ g := traceRadiusBump.contDiff.comp hR
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q = 0
  · subst q
    have hNear := (hR.continuous.continuousAt (x := (0 : LocalAmbient n))).tendsto.eventually
      (show traceRadiusBump =ᶠ[𝓝 (R (0 : LocalAmbient n))] 0 by
        rw [show R (0 : LocalAmbient n) = 0 from inner_zero_left _]
        exact traceRadiusBump_eventually_zero)
    apply (contDiffAt_const (c := (0 : LocalAmbient n))).congr_of_eventuallyEq
    filter_upwards [hNear] with y hy
    change g y • radialTangentField V y = 0
    change g y = 0 at hy
    rw [hy,zero_smul]
  · exact hg.contDiffAt.smul (contDiffAt_radialTangentField hq hV.contDiffAt)

theorem traceRadialExtension_eventuallyEq (V : LocalAmbient n → LocalAmbient n)
    {q : LocalAmbient n} (hq : ‖q‖ = 1) :
    traceRadialExtension V =ᶠ[𝓝 q] radialTangentField V := by
  let R := fun q : LocalAmbient n => ⟪q,q⟫_ℝ
  have hR : Continuous R := continuous_id.inner continuous_id
  have hRq : R q = 1 := by simp [R,real_inner_self_eq_norm_sq,hq]
  have hG : (traceRadiusBump : ℝ → ℝ) =ᶠ[𝓝 (R q)] 1 := by
    rw [hRq]
    exact traceRadiusBump.eventuallyEq_one
  filter_upwards [hR.continuousAt.tendsto.eventually hG] with y hy
  change traceRadiusBump (⟪y,y⟫_ℝ) • radialTangentField V y = radialTangentField V y
  rw [show traceRadiusBump (⟪y,y⟫_ℝ) = 1 from hy,one_smul]

def tangentComponent (V : LocalAmbient n → LocalAmbient n) (i : Fin (n+2)) :
    LocalAmbient n → ℝ :=
  fun q => ⟪coordinateVector i,traceRadialExtension V q⟫_ℝ

theorem contDiff_tangentComponent {V : LocalAmbient n → LocalAmbient n}
    (hV : ContDiff ℝ ∞ V) (i : Fin (n+2)) : ContDiff ℝ ∞ (tangentComponent V i) :=
  contDiff_const.inner ℝ (contDiff_traceRadialExtension hV)

theorem tangentComponent_eq (V : LocalAmbient n → LocalAmbient n) (i : Fin (n+2))
    {q : LocalAmbient n} (hq : ‖q‖ = 1) :
    tangentComponent V i q = ⟪coordinateVector i,radialTangentField V q⟫_ℝ :=
  congrArg (fun z => ⟪coordinateVector i,z⟫_ℝ) (traceRadialExtension_eventuallyEq V hq).self_of_nhds

theorem tangentComponent_fderiv_apply {V : LocalAmbient n → LocalAmbient n}
    (hV : ContDiff ℝ ∞ V) (i : Fin (n+2)) {q : LocalAmbient n} (hq : ‖q‖=1)
    (z : LocalAmbient n) :
    fderiv ℝ (tangentComponent V i) q z =
      ⟪coordinateVector i, fderiv ℝ (radialTangentField V) q z⟫_ℝ := by
  have he : tangentComponent V i =ᶠ[𝓝 q]
      (fun x => ⟪coordinateVector i,radialTangentField V x⟫_ℝ) :=
    (traceRadialExtension_eventuallyEq V hq).mono (fun x hx => congrArg (fun y => ⟪coordinateVector i,y⟫_ℝ) hx)
  rw [he.fderiv_eq (𝕜 := ℝ)]
  have hq₀ : q ≠ 0 := by intro h; simp [h] at hq
  have hD := (contDiffAt_radialTangentField hq₀ (hV.contDiffAt : ContDiffAt ℝ ∞ V _)).differentiableAt (by simp)
  exact congrArg (fun L : LocalAmbient n →L[ℝ] ℝ => L z)
    (((innerSL ℝ (coordinateVector i)).hasFDerivAt.comp q hD.hasFDerivAt).fderiv)

theorem tangentComponent_roundGradient_pair {V : LocalAmbient n → LocalAmbient n}
    (hV : ContDiff ℝ ∞ V) (i : Fin (n+2)) {q : LocalAmbient n} (hq : ‖q‖=1)
    (z : LocalAmbient n) :
    ⟪roundGradient (tangentComponent V i) q,z⟫_ℝ =
      ⟪coordinateVector i, covariantDerivative V q z⟫_ℝ -
        ⟪coordinateVector i,q⟫_ℝ * ⟪z,radialTangentField V q⟫_ℝ := by
  have hRad : fderiv ℝ (tangentComponent V i) q q = 0 := by
    rw [tangentComponent_fderiv_apply hV i hq, fderiv_radialTangentField_self,inner_zero_right]
  have hq₀ : q ≠ 0 := by intro h; simp [h] at hq
  have hD := (contDiffAt_radialTangentField hq₀ (hV.contDiffAt : ContDiffAt ℝ ∞ V _)).differentiableAt (by simp)
  rw [roundGradient,roundProjection,inner_gradient_left,hRad,zero_smul,sub_zero,
    inner_gradient_left,tangentComponent_fderiv_apply hV i hq]
  unfold covariantDerivative
  simp only [ContinuousLinearMap.comp_apply,sphereTangentProjection_apply,
    inner_sub_right,real_inner_smul_right,inner_fderiv_radialTangentField V hD]
  ring


theorem tangentComponent_sq_le {V : LocalAmbient n → LocalAmbient n}
    (i : Fin (n+2)) {q : LocalAmbient n} (hq : ‖q‖=1) :
    (tangentComponent V i q)^2 ≤ ‖radialTangentField V q‖^2 := by
  rw [tangentComponent_eq V i hq, ← sq_abs]
  have hb : ‖coordinateVector i‖ = 1 :=
    (EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one i
  have hh := abs_real_inner_le_norm (coordinateVector i) (radialTangentField V q)
  rw [hb,one_mul] at hh
  exact pow_le_pow_left₀ (abs_nonneg _) hh 2

theorem norm_roundGradient_tangentComponent_sq_le
    {V : LocalAmbient n → LocalAmbient n} (hV : ContDiff ℝ ∞ V) (i : Fin (n+2))
    {q : LocalAmbient n} (hq : ‖q‖=1) :
    ‖roundGradient (tangentComponent V i) q‖^2 ≤
      2*(covariantEnergy V q + ‖radialTangentField V q‖^2) := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let W := radialTangentField V q
  let T := covariantDerivative V q
  let G := roundGradient (tangentComponent V i) q
  have hb : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have hqi : ⟪b i,q⟫_ℝ^2 ≤ 1 := by
    have hh := abs_real_inner_le_norm (b i) q
    rw [hb,hq,mul_one] at hh
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hrow : (∑ j, ⟪b i,T (b j)⟫_ℝ^2) ≤ covariantEnergy V q := by
    unfold covariantEnergy tensorNormSquared
    exact Finset.single_le_sum (f := fun k => ∑ j, ⟪b k,T (b j)⟫_ℝ^2)
      (fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hnorm : (∑ j, ⟪b j,W⟫_ℝ^2) = ‖W‖^2 := b.sum_sq_inner_right W
  calc
    ‖G‖^2 = ∑ j, ⟪b j,G⟫_ℝ^2 := (b.sum_sq_inner_right G).symm
    _ = ∑ j, (⟪b i,T (b j)⟫_ℝ - ⟪b i,q⟫_ℝ*⟪b j,W⟫_ℝ)^2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [real_inner_comm G (b j)]
      congr 1
      exact tangentComponent_roundGradient_pair hV i hq (b j)
    _ ≤ ∑ j, (2*⟪b i,T (b j)⟫_ℝ^2 + 2*(⟪b i,q⟫_ℝ*⟪b j,W⟫_ℝ)^2) := by
      apply Finset.sum_le_sum
      intro j _
      nlinarith only [sq_nonneg (⟪b i,T (b j)⟫_ℝ + ⟪b i,q⟫_ℝ*⟪b j,W⟫_ℝ)]
    _ = 2*(∑ j, ⟪b i,T (b j)⟫_ℝ^2) + 2*⟪b i,q⟫_ℝ^2*‖W‖^2 := by
      simp only [Finset.sum_add_distrib,mul_pow,← Finset.mul_sum,hnorm]
      ring
    _ ≤ _ := by nlinarith only [hrow,mul_le_mul_of_nonneg_right hqi (sq_nonneg ‖W‖)]


/-- Each actual scalar-coordinate H¹ jet is controlled by the covariant
one-form jet, with a uniform dimensional constant (here 3 suffices). -/
theorem norm_tangentComponent_sideJet_sq_le {V : LocalAmbient n → LocalAmbient n}
    (hV : ContDiff ℝ ∞ V) (i : Fin (n+2)) :
    ‖sideJetL2 (unitSphere n) (tangentComponent V i) (contDiff_tangentComponent hV i)‖^2 ≤
      3*‖oneFormJetL2 V hV‖^2 := by
  let f := tangentComponent V i
  have hf := contDiff_tangentComponent hV i
  rw [sideJetL2_norm_sq, sideMeasure_unitSphere, oneFormJetL2_norm_sq hV]
  have hI₁ : Integrable (fun x => (tangentComponent V i x)^2) (sphereVolume n) :=
    integrable_sphereVolume_of_continuous (hf.continuous.pow 2)
  have hI₂ : Integrable (fun x => ‖roundGradient (tangentComponent V i) x‖^2) (sphereVolume n) :=
    integrable_sphereVolume_of_continuous
    ((continuous_roundGradient (hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞))).norm.pow 2)
  have hI₃ : Integrable (fun q => ‖radialTangentField V q‖^2 + covariantEnergy V q) (sphereVolume n) := by
    have hh := (memLp_two_iff_integrable_sq_norm (memLp_oneFormJetRep hV).aestronglyMeasurable).mp
      (memLp_oneFormJetRep hV)
    exact hh.congr (Eventually.of_forall (oneFormJetRep_norm_sq V))
  rw [← integral_add hI₁ hI₂, ← integral_const_mul]
  apply integral_mono_ae (hI₁.add hI₂) (hI₃.const_mul 3)
  have hS : ∀ᵐ q ∂sphereVolume n, q ∈ sphere (0 : LocalAmbient n) 1 := by
    rw [sphereVolume_eq_hausdorff_restrict]
    exact ae_restrict_mem isClosed_sphere.measurableSet
  filter_upwards [hS] with q hq
  have hq₁ : ‖q‖=1 := by simpa only [mem_sphere,dist_zero_right] using hq
  change (tangentComponent V i q)^2 + ‖roundGradient (tangentComponent V i) q‖^2 ≤ _
  have h1 := tangentComponent_sq_le (V := V) i hq₁
  have h2 := norm_roundGradient_tangentComponent_sq_le hV i hq₁
  have h3 : 0 ≤ covariantEnergy V q := tensorNormSquared_nonneg _
  nlinarith only [h1,h2,h3]

/-- A fixed actual hypersurface gives a coordinate trace bound on the
one-form jet, hence strong jet convergence implies strong coordinate trace convergence. -/
theorem tangentComponent_trace_bound {M : Set (LocalAmbient n)} (hM : Hypersurface M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : LocalAmbient n → LocalAmbient n) (hV : ContDiff ℝ ∞ V)
      (i : Fin (n+2)),
      ‖surfaceL2 hM (tangentComponent V i) (contDiff_tangentComponent hV i).continuous‖ ≤
        C*‖oneFormJetL2 V hV‖ := by
  obtain ⟨C,hC⟩ := surfaceMass_le_sphereJet hM
  refine ⟨Real.sqrt (3*max C 0),Real.sqrt_nonneg _,fun V hV i => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [surfaceL2_norm_sq,mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ C*‖sideJetL2 (unitSphere n) (tangentComponent V i) (contDiff_tangentComponent hV i)‖^2 :=
      hC _ _
    _ ≤ max C 0 * ‖sideJetL2 (unitSphere n) (tangentComponent V i) (contDiff_tangentComponent hV i)‖^2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ ≤ max C 0*(3*‖oneFormJetL2 V hV‖^2) :=
      mul_le_mul_of_nonneg_left (norm_tangentComponent_sideJet_sq_le hV i) (le_max_right _ _)
    _ = _ := by ring

theorem tangentComponent_sub (V W : LocalAmbient n → LocalAmbient n) (i : Fin (n+2)) :
    tangentComponent (fun q => V q - W q) i = fun q => tangentComponent V i q - tangentComponent W i q := by
  funext q
  simp only [tangentComponent,traceRadialExtension,radialTangentField_sub,smul_sub,inner_sub_right]

theorem cauchy_tangentComponent_trace {M : Set (LocalAmbient n)} (hM : Hypersurface M)
    (V : ℕ → LocalAmbient n → LocalAmbient n) (hV : ∀ j, ContDiff ℝ ∞ (V j))
    (hC : CauchySeq (fun j => oneFormJetL2 (V j) (hV j))) (i : Fin (n+2)) :
    CauchySeq (fun j => surfaceL2 hM (tangentComponent (V j) i)
        (contDiff_tangentComponent (hV j) i).continuous) := by
  obtain ⟨C,hCp,hCb⟩ := tangentComponent_trace_bound hM
  let S := fun j => surfaceL2 hM (tangentComponent (V j) i) (contDiff_tangentComponent (hV j) i).continuous
  let Z := fun j => oneFormJetL2 (V j) (hV j)
  have hpair (j k : ℕ) : ‖S j - S k‖ ≤ C*‖Z j-Z k‖ := by
    have h := hCb (fun q => V j q-V k q) ((hV j).sub (hV k)) i
    rw [oneFormJetL2_sub (hV j) (hV k)] at h
    have he : surfaceL2 hM (tangentComponent (fun q => V j q-V k q) i)
        (contDiff_tangentComponent ((hV j).sub (hV k)) i).continuous = S j-S k := by
      apply Lp.ext
      filter_upwards [surfaceL2_ae hM _ (contDiff_tangentComponent ((hV j).sub (hV k)) i).continuous,
        surfaceL2_ae hM _ (contDiff_tangentComponent (hV j) i).continuous,
        surfaceL2_ae hM _ (contDiff_tangentComponent (hV k) i).continuous,
        Lp.coeFn_sub (S j) (S k)] with q h1 h2 h3 h4
      rw [h1,h4,Pi.sub_apply,tangentComponent_sub]
      change tangentComponent (V j) i q-tangentComponent (V k) i q = S j q-S k q
      rw [show S j q = tangentComponent (V j) i q from h2,show S k q = tangentComponent (V k) i q from h3]
    rw [he] at h
    exact h
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hC (ε/(C+1)) (by positivity)
  refine ⟨N,fun j hj k hk => ?_⟩
  rw [dist_eq_norm]
  have hh := hN j hj k hk
  rw [dist_eq_norm] at hh
  change ‖Z j-Z k‖ < ε/(C+1) at hh
  have hK : 0 < C+1 := by positivity
  have hb := (lt_div_iff₀ hK).mp hh
  exact (hpair j k).trans_lt (by nlinarith only [hb,norm_nonneg (Z j-Z k)])

end

end YauGap.Hodge
