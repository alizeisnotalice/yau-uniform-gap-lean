module

public import YauGap.Harmonic.JetDistribution
public import YauGap.Harmonic.NormalBootstrap
public import YauGap.Regularity.Family

/-! # Tangential differentiation of a smooth jet motion -/

@[expose] public noncomputable section

open scoped ContDiff Distributions MeasureTheory Topology
open Filter Function MeasureTheory Set TopologicalSpace

namespace YauGap.Harmonic

open Geometry Regularity Extension

variable {m n : ℕ} {K : Set (E n)} [CompactSpace K] {W : Opens (E n)}

def jetTestAgainst (L : Jet n →L[ℝ] ℝ) (p : JetSpace K) : C(K, ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ p).comp
    (((scaleComponent L).lpPairing (jetMeasure K) 2 2).comp (ContinuousMap.toLp 2 (jetMeasure K) ℝ))

def jetTestShift (A : E m →L[ℝ] E n) (φ : E n → ℝ) (h : E m) : C(K, ℝ) :=
  family K (fun z => φ (z.2 - A z.1)) h

private theorem jetTestShift_eq (A : E m →L[ℝ] E n) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (h : E m) :
    jetTestShift (K := K) A φ h = restrictC K (fun x => φ (x - A h)) := by
  ext x
  have hJoint : ContDiff ℝ ∞ (fun z : E m × E n => φ (z.2 - A z.1)) := by fun_prop
  have hc : ContinuousOn (fun x => φ (x - A h)) K :=
    (hφ.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  rw [jetTestShift, family_apply (fun y _ => hJoint.continuous.continuousAt), restrictC,
    ContinuousMap.mkD_apply_of_continuousOn hc]

private theorem hasFDerivAt_jetTestShift_apply (A : E m →L[ℝ] E n) {φ : E n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (h v : E m) (L : Jet n →L[ℝ] ℝ) (p : JetSpace K) :
    fderiv ℝ (fun a => jetTestAgainst L p (jetTestShift A φ a)) h v =
      -jetTestAgainst L p (jetTestShift A (directionalDerivative φ (A v)) h) := by
  let f : E m × E n → ℝ := fun z => φ (z.2 - A z.1)
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have hd := family_hasFDerivAt (K := K) (f := f) (p := h) isOpen_univ (mem_univ h)
    (fun q _ x _ => hf.contDiffAt)
  have he := ((jetTestAgainst L p).hasFDerivAt.comp h hd).fderiv
  change fderiv ℝ (fun a => jetTestAgainst L p (family K f a)) h =
    (jetTestAgainst L p).comp (applyFamily (family K (firstDerivative f) h)) at he
  change fderiv ℝ (fun a => jetTestAgainst L p (family K f a)) h v = _
  rw [he, ContinuousLinearMap.comp_apply, ← map_neg]
  congr 1
  ext x
  change family K (firstDerivative f) h x v = -(jetTestShift A (directionalDerivative φ (A v)) h x)
  rw [family_apply (fun y _ => (smooth_firstDerivative hf.contDiffAt).continuousAt),
    jetTestShift_eq A (continuousDiff_directionalDerivative hφ _), restrictC,
    ContinuousMap.mkD_apply_of_continuousOn (by
      exact ((continuousDiff_directionalDerivative hφ (A v)).continuous.comp
        (continuous_id.sub continuous_const)).continuousOn)]
  have hslice := hasFDerivAt_slice (p := h) (x := x.val) (hf.differentiable (by simp) _)
  have hg : HasFDerivAt (fun a : E m => x.val - A a) (-A) h := by
    exact A.hasFDerivAt.const_sub x.val
  have hh := ((hφ.differentiable (by simp) (x.val - A h)).hasFDerivAt.comp h hg).fderiv
  change fderiv ℝ (fun a => φ (x.val - A a)) h = _ at hh
  rw [← hslice.fderiv, show (fun a => f (a,x.val)) = (fun a => φ (x.val - A a)) from rfl, hh]
  change fderiv ℝ φ (x.val - A h) (-(A v)) = -(fderiv ℝ φ (x.val - A h) (A v))
  rw [map_neg]

/-- A jet motion in the sense of pairings with smooth compactly supported tests. -/
def JetTestMotion (W : Opens (E n)) (A : E m →L[ℝ] E n) (L : Jet n →L[ℝ] ℝ)
    (p : E m → JetSpace K) : Prop :=
  ContDiffAt ℝ ∞ p 0 ∧ ∀ φ : 𝓓(W, ℝ),
    (fun h => jetTestPairing L (restrictC K φ) (p h)) =ᶠ[𝓝 0]
      fun h => jetTestAgainst L (p 0) (jetTestShift A φ h)

private theorem exists_shifted_test (A : E m →L[ℝ] E n) (φ : 𝓓(W, ℝ)) :
    ∀ᶠ h in 𝓝 (0 : E m), ∃ ψ : 𝓓(W, ℝ), (ψ : E n → ℝ) = fun x => φ (x - A h) := by
  have hne : ∀ᶠ h in 𝓝 (0 : E m), ∀ x ∈ tsupport φ, x + A h ∈ W := by
    apply φ.hasCompactSupport.eventually_forall_of_forall_eventually
    intro x hx
    have hc : Continuous (fun z : E m × E n => z.2 + A z.1) := by fun_prop
    exact (hc.continuousAt (x := (0,x))).eventually_mem
      (W.isOpen.mem_nhds (by simpa using φ.tsupport_subset hx))
  filter_upwards [hne] with h hh
  let e : E n ≃ₜ E n := Homeomorph.addRight (-A h)
  have he : (fun x => φ (x - A h)) = φ ∘ e := by
    funext x
    simp [e, sub_eq_add_neg]
  have hc : ContDiff ℝ ∞ (fun x => φ (x - A h)) := by
    have := φ.contDiff
    fun_prop
  refine ⟨⟨_, hc, he.symm ▸ φ.hasCompactSupport.comp_homeomorph e, ?_⟩, rfl⟩
  rw [he, tsupport_comp_eq_preimage _ e]
  intro x hx
  have hu := hh (e x) hx
  simpa [e, add_assoc] using hu

def jetParameterDerivative (p : E m → JetSpace K) (v : E m) (h : E m) : JetSpace K :=
  fderiv ℝ p h v

private theorem jetTestAgainst_apply (L : Jet n →L[ℝ] ℝ) (p : JetSpace K) (f : C(K, ℝ)) :
    jetTestAgainst L p f = jetTestPairing L f p := rfl

private theorem differentiate_motion {A : E m →L[ℝ] E n} {L : Jet n →L[ℝ] ℝ}
    {p : E m → JetSpace K} (hp : JetTestMotion W A L p) (v : E m) (φ : 𝓓(W, ℝ)) :
    (fun h => jetTestPairing L (restrictC K φ) (jetParameterDerivative p v h)) =ᶠ[𝓝 0]
      fun h => -jetTestAgainst L (p 0) (jetTestShift A (testDerivative (A v) φ) h) := by
  have hd := (hp.2 φ).fderiv (𝕜 := ℝ)
  have hone : ContDiffAt ℝ 1 p 0 := hp.1.of_le (by simp)
  have hp' := hone.eventually (by simp)
  filter_upwards [hd, hp'] with h hh hp'
  have hclm := (jetTestPairing L (restrictC K φ)).hasFDerivAt.comp h
    ((hp'.differentiableAt one_ne_zero).hasFDerivAt)
  have he := DFunLike.congr_fun hh v
  change fderiv ℝ ((jetTestPairing L (restrictC K φ)) ∘ p) h v = _ at he
  rw [hclm.fderiv, hasFDerivAt_jetTestShift_apply A φ.contDiff] at he
  change jetTestPairing L (restrictC K φ) (jetParameterDerivative p v h) =
    -jetTestAgainst L (p 0) (jetTestShift A (directionalDerivative φ (A v)) h) at he
  have hψ : (testDerivative (A v) φ : E n → ℝ) = directionalDerivative φ (A v) :=
    funext (testDerivative_apply (A v) φ)
  simpa only [hψ] using he

theorem JetTestMotion.derivative {A : E m →L[ℝ] E n} {L : Jet n →L[ℝ] ℝ}
    {p : E m → JetSpace K} (hp : JetTestMotion W A L p) (v : E m) :
    JetTestMotion W A L (jetParameterDerivative p v) ∧
      distributionDerivative (A v) (jetDistribution (W := W) L (p 0)) =
        jetDistribution L (jetParameterDerivative p v 0) := by
  have hz (φ : 𝓓(W, ℝ)) :
      jetTestPairing L (restrictC K φ) (jetParameterDerivative p v 0) =
        -jetTestPairing L (restrictC K (testDerivative (A v) φ)) (p 0) := by
    have he := (differentiate_motion hp v φ).eq_of_nhds
    simpa only [jetTestShift_eq A (testDerivative (A v) φ).contDiff, map_zero, sub_zero, jetTestAgainst_apply]
      using he
  have hd : ContDiffAt ℝ ∞ (jetParameterDerivative p v) 0 := by
    change ContDiffAt ℝ ∞ ((ContinuousLinearMap.apply ℝ (JetSpace K) v) ∘ fderiv ℝ p) 0
    exact (ContinuousLinearMap.apply ℝ (JetSpace K) v).contDiff.contDiffAt.comp 0
      (hp.1.fderiv_right (m := ∞) (by simp))
  refine ⟨⟨hd, ?_⟩, ?_⟩
  · intro φ
    filter_upwards [differentiate_motion hp v φ, exists_shifted_test A φ] with h hh hshift
    obtain ⟨ψ, hψ⟩ := hshift
    have hψD : (testDerivative (A v) ψ : E n → ℝ) =
        fun x => testDerivative (A v) φ (x - A h) := by
      funext x
      rw [testDerivative_apply, hψ, testDerivative_apply]
      simp only [directionalDerivative, sub_eq_add_neg]
      have h := DFunLike.congr_fun (fderiv_comp_add_right (𝕜 := ℝ) (f := (φ : E n → ℝ)) (-A h) (x := x)) (A v)
      exact h
    have hz' := hz ψ
    rw [hψD, ← jetTestShift_eq A (testDerivative (A v) φ).contDiff, ← jetTestAgainst_apply,
      hψ, ← jetTestShift_eq A φ.contDiff, ← jetTestAgainst_apply] at hz'
    exact hh.trans hz'.symm
  · ext φ
    rw [Distribution.lineDerivCLM_apply, jetDistribution_apply, jetDistribution_apply]
    exact (hz φ).symm

/-- Tangential smoothness in the Hilbert space gives all tangential derivatives in L². -/
theorem JetTestMotion.tangentialL2 {A : E m →L[ℝ] E n} {L : Jet n →L[ℝ] ℝ}
    {p : E m → JetSpace K} (hp : JetTestMotion W A L p) :
    TangentialL2 volume (range A) (jetDistribution (W := W) L (p 0)) := by
  intro l
  induction l generalizing p with
  | nil =>
    intro _
    exact distributionL2_jetDistribution (isCompact_iff_compactSpace.mpr inferInstance).measurableSet L (p 0)
  | cons w l ih =>
    intro hl
    obtain ⟨v, rfl⟩ := hl w (List.mem_cons_self)
    have h := JetTestMotion.derivative hp v
    change DistributionL2 volume (distributionDerivativeWord l
      (distributionDerivative (A v) (jetDistribution L (p 0))))
    rw [h.2]
    exact ih h.1 fun y hy => hl y (List.mem_cons_of_mem _ hy)

theorem jetTestMotion_of_ae {A : E m →L[ℝ] E n} (L : Jet n →L[ℝ] ℝ)
    (hW : (W : Set (E n)) ⊆ K) {p : E m → JetSpace K} (hp : ContDiffAt ℝ ∞ p 0)
    (he : ∀ᶠ h in 𝓝 (0 : E m), ∀ᵐ x : K ∂jetMeasure K, x.val ∈ W →
      p h x = jetRep (p 0) (x.val + A h)) :
    JetTestMotion W A L p := by
  refine ⟨hp, fun φ => ?_⟩
  filter_upwards [he] with h hh
  rw [jetTestAgainst_apply, jetTestShift_eq A φ.contDiff,
    jetTestPairing_integral L φ.contDiff.continuous.continuousOn,
    jetTestPairing_integral L (by fun_prop)]
  rw [← integral_add_right_eq_self (fun x : E n => φ (x - A h) * L (jetRep (p 0) x)) (A h)]
  apply integral_congr_ae
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  filter_upwards [(ae_coordinateVolume_iff hK.measurableSet).mp hh] with x hx
  simp only [add_sub_cancel_right]
  by_cases hxW : x ∈ W
  · exact congrArg (fun q => φ x * L q)
      ((jetRep_coe (p h) ⟨x, hW hxW⟩).trans (hx (hW hxW) hxW))
  · rw [image_eq_zero_of_notMem_tsupport (fun hh => hxW (φ.tsupport_subset hh)), zero_mul, zero_mul]

end YauGap.Harmonic
