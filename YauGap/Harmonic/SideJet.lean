module

public import YauGap.Harmonic.DirichletPoincare
public import YauGap.Regularity.Jet

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function InnerProductSpace MeasureTheory Set

namespace YauGap.Harmonic

variable {n : ℕ} {D : Set (E (n + 2))}

abbrev SideJetSpace (D : Set (E (n + 2))) := Lp (Regularity.Jet (n + 2)) 2 (sideMeasure D)

/-- A smooth ambient function together with its round tangential gradient. -/
def roundJet (f : E (n + 2) → ℝ) (x : E (n + 2)) : Regularity.Jet (n + 2) :=
  WithLp.toLp 2 (f x, Geometry.roundGradient f x)

private theorem continuous_roundJet {f : E (n + 2) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (roundJet f) :=
  (WithLp.prod_continuous_toLp 2 ℝ (E (n + 2))).comp
    (hf.continuous.prodMk (continuous_roundGradient hf))

theorem memLp_roundJet {f : E (n + 2) → ℝ} (hf : ContDiff ℝ 1 f) :
    MemLp (roundJet f) 2 (sideMeasure D) :=
  (memLp_two_iff_integrable_sq_norm (continuous_roundJet hf).aestronglyMeasurable).2
    (integrable_sphereVolume_of_continuous ((continuous_roundJet hf).norm.pow 2)).integrableOn

def sideJetL2 (D : Set (E (n + 2))) (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    SideJetSpace D :=
  (memLp_roundJet (D := D) (hf.of_le (by simp))).toLp (roundJet f)

theorem sideJetL2_ae (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    (sideJetL2 D f hf : E (n + 2) → Regularity.Jet (n + 2)) =ᵐ[sideMeasure D] roundJet f :=
  MemLp.coeFn_toLp _

private def roundProjectionL (x : E (n + 2)) : E (n + 2) →L[ℝ] E (n + 2) :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ x).smulRight x

private theorem roundProjectionL_apply (x w : E (n + 2)) :
    roundProjectionL x w = Geometry.roundProjection x w := by
  change w - ⟪x, w⟫_ℝ • x = w - ⟪w, x⟫_ℝ • x
  rw [real_inner_comm x w]

private theorem roundJet_add {f g : E (n + 2) → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : E (n + 2)) :
    roundJet (fun y => f y + g y) x = roundJet f x + roundJet g x := by
  have hd : fderiv ℝ (fun y => f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
    (((hf x).hasFDerivAt).add ((hg x).hasFDerivAt)).fderiv
  simp only [roundJet, Geometry.roundGradient, ← roundProjectionL_apply, gradient, hd, map_add]
  rfl

private theorem roundJet_const_mul {f : E (n + 2) → ℝ} (hf : Differentiable ℝ f) (c : ℝ)
    (x : E (n + 2)) : roundJet (fun y => c * f y) x = c • roundJet f x := by
  have hd : fderiv ℝ (fun y => c * f y) x = c • fderiv ℝ f x :=
    (((hf x).hasFDerivAt).const_mul c).fderiv
  simp only [roundJet, Geometry.roundGradient, ← roundProjectionL_apply, gradient, hd,
    map_smulₛₗ, starRingEnd_apply, star_trivial]
  rfl

theorem sideJetL2_add {f g : E (n + 2) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    sideJetL2 D (fun y => f y + g y) (hf.add hg) = sideJetL2 D f hf + sideJetL2 D g hg := by
  apply Lp.ext
  filter_upwards [sideJetL2_ae (D := D) (fun y => f y + g y) (hf.add hg), sideJetL2_ae (D := D) f hf,
    sideJetL2_ae (D := D) g hg, Lp.coeFn_add (sideJetL2 D f hf) (sideJetL2 D g hg)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₄, Pi.add_apply, h₂, h₃, roundJet_add (hf.differentiable (by simp)) (hg.differentiable (by simp))]

theorem sideJetL2_const_mul {f : E (n + 2) → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    sideJetL2 D (fun y => c * f y) (contDiff_const.mul hf) = c • sideJetL2 D f hf := by
  apply Lp.ext
  filter_upwards [sideJetL2_ae (D := D) (fun y => c * f y) (contDiff_const.mul hf), sideJetL2_ae (D := D) f hf,
    Lp.coeFn_smul c (sideJetL2 D f hf)] with x h₁ h₂ h₃
  rw [h₁, h₃, Pi.smul_apply, h₂, roundJet_const_mul (hf.differentiable (by simp))]

/-- The tangential gradient projection of a jet in the side's volume `L²`. -/
def sideGradientL2 (D : Set (E (n + 2))) : SideJetSpace D →L[ℝ] Lp (E (n + 2)) 2 (sideMeasure D) :=
  (WithLp.sndL 2 ℝ ℝ (E (n + 2))).compLpL 2 (sideMeasure D)

theorem sideGradientL2_sideJetL2_ae (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    (sideGradientL2 D (sideJetL2 D f hf) : E (n + 2) → E (n + 2)) =ᵐ[sideMeasure D]
      Geometry.roundGradient f := by
  filter_upwards [(WithLp.sndL 2 ℝ ℝ (E (n + 2))).coeFn_compLpL (sideJetL2 D f hf),
    sideJetL2_ae (D := D) f hf] with x hx hy
  exact hx.trans (congrArg (WithLp.sndL 2 ℝ ℝ (E (n + 2))) hy)

theorem sideGradientL2_sideJetL2_norm_sq (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ‖sideGradientL2 D (sideJetL2 D f hf)‖ ^ 2 = ∫ x, ‖Geometry.roundGradient f x‖ ^ 2 ∂sideMeasure D := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sideGradientL2_sideJetL2_ae (D := D) f hf] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem sideJetL2_norm_sq (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ‖sideJetL2 D f hf‖ ^ 2 =
      (∫ x, f x ^ 2 ∂sideMeasure D) + ∫ x, ‖Geometry.roundGradient f x‖ ^ 2 ∂sideMeasure D := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_add]
  · apply integral_congr_ae
    filter_upwards [sideJetL2_ae (D := D) f hf] with x hx
    rw [hx, real_inner_self_eq_norm_sq, roundJet, WithLp.prod_norm_sq_eq_of_L2]
    change ‖f x‖ ^ 2 + ‖Geometry.roundGradient f x‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]
  · exact (integrable_sphereVolume_of_continuous (hf.continuous.pow 2)).integrableOn
  · exact (integrable_sphereVolume_of_continuous
      ((continuous_roundGradient (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))).norm.pow 2)).integrableOn

/-- Smooth variations whose spherical support lies inside the side. -/
def sideTestJets (D : Set (E (n + 2))) : Submodule ℝ (SideJetSpace D) where
  carrier := {p | ∃ f : E (n + 2) → ℝ, ∃ hf : ContDiff ℝ ∞ f, sideSupported D f ∧ p = sideJetL2 D f hf}
  zero_mem' := by
    refine ⟨fun _ => 0, contDiff_const, ?_, ?_⟩
    · simp [sideSupported]
    · have h := sideJetL2_const_mul (D := D) (f := fun _ => (0 : ℝ)) contDiff_const 0
      simpa only [zero_mul, zero_smul] using h.symm
  add_mem' := by
    rintro _ _ ⟨f, hf, hs, rfl⟩ ⟨g, hg, ht, rfl⟩
    refine ⟨fun x => f x + g x, hf.add hg, ?_, (sideJetL2_add hf hg).symm⟩
    rintro x ⟨hx, hxS⟩
    exact (tsupport_add f g hx).elim (fun hy => hs ⟨hy, hxS⟩) (fun hy => ht ⟨hy, hxS⟩)
  smul_mem' := by
    rintro c _ ⟨f, hf, hs, rfl⟩
    refine ⟨fun x => c * f x, contDiff_const.mul hf, ?_, (sideJetL2_const_mul hf c).symm⟩
    rintro x ⟨hx, hxS⟩
    exact hs ⟨tsupport_mul_subset_right (f := fun _ => c) (g := f) hx, hxS⟩

/-- Zero boundary values in the Sobolev sense, defined as the closure of interior tests
in the norm of values and gradients together. -/
def sideVariations (D : Set (E (n + 2))) : Submodule ℝ (SideJetSpace D) :=
  (sideTestJets D).topologicalClosure

instance sideVariations_complete (D : Set (E (n + 2))) : CompleteSpace (sideVariations D) :=
  (sideTestJets D).isClosed_topologicalClosure.isComplete.completeSpace_coe

theorem sideJetL2_mem_variations {f : E (n + 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : sideSupported D f) : sideJetL2 D f hf ∈ sideVariations D :=
  (sideTestJets D).le_topologicalClosure ⟨f, hf, h, rfl⟩

end YauGap.Harmonic
