module
public import YauGap.Sampling.LocalSphereCapAbsorb
public import YauGap.Sampling.RootCapIntegratedRow
public import YauGap.Sampling.LocalPositiveBackwardBudget

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation
open Metric Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace

variable {X : Type*} [MeasurableSpace X]

theorem localKernelAction_integrate_le (μ : Measure X) (η : Measure X) [SFinite μ] [SFinite η]
    (G : X→X→ℝ≥0∞) (hG : Measurable (Function.uncurry G)) (f : X→ℝ≥0∞) (hf : Measurable f)
    (z : X) (C : ℝ≥0∞) (hRow : ∀ᵐ w ∂η,(∫⁻ v,G v w ∂μ)≤C*G z w) :
    (∫⁻ v,localKernelAction η G f v ∂μ)≤C*localKernelAction η G f z := by
  have hGF : Measurable (fun q:X×X=>G q.1 q.2*f q.2) := hG.mul (hf.comp measurable_snd)
  unfold localKernelAction
  rw [lintegral_lintegral_swap hGF.aemeasurable]
  calc
    _=∫⁻ w,(∫⁻ v,G v w ∂μ)*f w ∂η := by
      congr 1
      funext w
      have hG' : Measurable (fun v=>G v w) := hG.comp (measurable_id.prodMk measurable_const)
      exact lintegral_mul_const _ hG'
    _≤∫⁻ w,C*(G z w*f w) ∂η := by
      apply lintegral_mono_ae
      filter_upwards [hRow] with w hw
      rw [←mul_assoc]
      exact mul_le_mul_left hw _
    _=_ := by
      have hGz : Measurable (G z) := hG.comp (measurable_const.prodMk measurable_id)
      exact lintegral_const_mul _ (hGz.mul hf)

variable {n : ℕ}

/-- True integrated positive majorant Harnack: the root's near, far and
Poisson row estimates act on the SAME positive cap majorant. -/
theorem localCapMajorant_mean (n : ℕ) (hn : 2≤n) :
    ∃ C>0,∀ {R : ℝ},0<R→R≤1/8→(p : sphere (0:E (n+2)) 1)→
      ∀ [Nontrivial (localCapTangent (n:=n) p)]
      (μ : Measure (E (n+2))) [IsFiniteMeasure μ] (hAtom : ∀ z,μ {z}=0)
      (u w : E (n+2)→ℝ≥0∞) (hu : Measurable u) (hw : Measurable w)
      (z : E (n+2)) (hz : z∈localSphereCapSet p.val (R/4)),
      (∫⁻ v in localSphereCapSet p.val (R/4),localCapMajorant n R p μ u w v ∂sphereVolume n)≤
        ENNReal.ofReal (C*R^(n+1))*localCapMajorant n R p μ u w z := by
  obtain ⟨C₁,hC₁,hG⟩:=capInnerRow_integrated_green n hn
  obtain ⟨C₂,hC₂,hP⟩:=capInnerRow_integrated_poisson n hn
  let C:=max C₁ C₂
  have hC : 0<C:=hC₁.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro R hR hR1 p _ μ _ hAtom u w hu hw z hz
  let D:=localSphereCapSet p.val R
  let D₀:=localSphereCapSet p.val (R/4)
  let ν:=sphereVolume n
  let : IsFiniteMeasure ν:=finite_sphereVolume n
  let η:=ν.restrict D₀
  let νD:=ν.restrict D
  let μD:=μ.restrict D
  let κ:=localSphereCapBoundaryMeasure n R p
  let : IsFiniteMeasure κ:=localSphereCapBoundaryMeasure_finite n R p
  let G:=localSphereCapKernel n R p.val
  let P:=localSphereCapPoissonKernel n R p.val
  let a:=ENNReal.ofReal (localConformalMass n)
  let b:=ENNReal.ofReal (C*R^(n+1))
  have hp:=mem_sphere_zero_iff_norm.mp p.property
  have hμD : ∀ᵐ w ∂μD,w∈D:=ae_restrict_mem (measurableSet_localSphereCapSet p.val R)
  have hνD : ∀ᵐ w ∂νD,w∈D:=ae_restrict_mem (measurableSet_localSphereCapSet p.val R)
  have hκ:=localSphereCapBoundaryMeasure_on_boundary n p hR (by linarith)
  have hμA : μD {z}=0 := (Measure.restrict_le_self {z}).trans_eq (hAtom z) |>.antisymm bot_le
  have hνA' : ν {z}=0 := by simpa [ν,sphereVolume] using Absorption.sphereMeasure_singleton z
  have hνA : νD {z}=0 := (Measure.restrict_le_self {z}).trans_eq hνA' |>.antisymm bot_le
  have hμOff : ∀ᵐ w ∂μD,w≠z := ae_iff.mpr (by simpa using hμA)
  have hνOff : ∀ᵐ w ∂νD,w≠z := ae_iff.mpr (by simpa using hνA)
  have hGRow (v:E (n+2)) (hv:v∈D) (hne:v≠z) : (∫⁻ y,G y v ∂η)≤b*G z v := by
    have h := hG p.val z v hp hz.2 hv.2 hR hR1 hz.1 hv.1 hne
    exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) _)
  have hGμ : ∀ᵐ v ∂μD,(∫⁻ y,G y v ∂η)≤b*G z v := by
    filter_upwards [hμD,hμOff] with v hv hne
    exact hGRow v hv hne
  have hGν : ∀ᵐ v ∂νD,(∫⁻ y,G y v ∂η)≤b*G z v := by
    filter_upwards [hνD,hνOff] with v hv hne
    exact hGRow v hv hne
  have hPκ : ∀ᵐ v ∂κ,(∫⁻ y,P y v ∂η)≤b*P z v := by
    filter_upwards [hκ] with v hv
    exact (hP p.val z v hp hz.2 hR hR1 hz.1 hv).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) _)
  have hGm:=measurable_localSphereCapKernel n hn R p.val
  have hPm:=measurable_localSphereCapPoissonKernel n hn R p.val
  have h₁:=localKernelAction_integrate_le η μD G hGm w hw z b hGμ
  have h₂:=localKernelAction_integrate_le η νD G hGm u hu z b hGν
  have h₃:=localKernelAction_integrate_le η κ P hPm u hu z b hPκ
  have hm₁:=measurable_localKernelAction μD G hGm w hw
  have hm₂:=measurable_localKernelAction νD G hGm u hu
  have hm₃:=measurable_localKernelAction κ P hPm u hu
  change (∫⁻ v,localKernelAction μD G w v+a*localKernelAction νD G u v+localKernelAction κ P u v ∂η)≤
      b*(localKernelAction μD G w z+a*localKernelAction νD G u z+localKernelAction κ P u z)
  have hma : Measurable (fun v=>a*localKernelAction νD G u v):=measurable_const.mul hm₂
  have hsum : Measurable (fun v=>localKernelAction μD G w v+a*localKernelAction νD G u v):=hm₁.add hma
  rw [lintegral_add_left hsum,lintegral_add_left hm₁,lintegral_const_mul _ hm₂]
  exact (add_le_add (add_le_add h₁ (mul_le_mul_right h₂ a)) h₃).trans_eq (by ring)

end YauGap.Sampling
