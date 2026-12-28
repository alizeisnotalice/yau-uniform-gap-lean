module

public import YauGap.Rotation.ProjectedGradientDistanceTransport

@[expose] public noncomputable section
open Filter Function MeasureTheory MeasureTheory.Measure Set Metric YauGap Geometry Sampling Hodge Harmonic
open scoped ContDiff Topology ENNReal NNReal InnerProductSpace
namespace YauGap.Rotation

variable {n:ℕ} {M:Set (E (n+2))} {v:E (n+2)→ℝ} {L:ℝ}
local notation "V" => E (n+2)

theorem rotated_cutoff_support (e:V≃ₗᵢ[ℝ]V) (η:V→ℝ) :
    closure (e '' M ∩ support (η∘e.symm))=e '' closure (M∩support η) := by
  have h : support (η∘e.symm)=e '' support η := by
    ext x
    constructor
    · intro hx;exact ⟨e.symm x,hx,e.apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_support,Function.comp_apply,e.symm_apply_apply] using hy
  rw [h,←image_inter e.injective]
  exact (e.toHomeomorph.image_closure _).symm

/-- Transport a true cutoff to the actual rotated minimal hypersurface,
apply the proved contact Caccioppoli inequality, and return both
right-hand integrals to the original area measure exactly. -/
theorem rotated_contact_cutoff_integral (e:V≃ₗᵢ[ℝ]V)
    (hM:Hypersurface M) (hn:0<n) (hv:ContinuousOn v M)
    (hBounds:∀ y∈M,0≤v y∧v y≤1)
    (hne:(Contacts.competitors M v).Nonempty) {C₃:ℝ} (hL:0<L) (hC:0≤C₃)
    (hSmooth:∀ (W:Set (E n)) (Y:E n→V),Patch M W Y→∀ b∈W,0<v (Y b)→ContDiffAt ℝ ∞ (v∘Y) b)
    (hLap:∀ (W:Set (E n)) (Y:E n→V),Patch M W Y→∀ b∈W,0<v (Y b)→ -C₃≤localLaplacian Y (v∘Y) b)
    {R:Set V} (hR:IsOpen R)
    (hD:∀ a∈(e '' M)∩R,0<Contacts.distance M v L a)
    (hContacts:∀ x∈(e '' M)∩R,∃ y∈M,1/4<v y ∧
          Contacts.distance M v L x=Contacts.cost v L x y ∧ dist x y≤1)
    {η:V→ℝ} {K:ℝ≥0} (hη:LipschitzWith K η)
    (hs:e '' closure (M∩support η)⊆R) (a:ℝ≥0∞) :
    let U:=weightedLogDistance M v L
    let c:=Contacts.contactCoercivity n L
    let μ:=a • surfaceMeasure M
    (∫ x,η x^2*‖intrinsicTraceGradient (e '' M) U (e x)‖^2∂μ)≤
      (2*(1+2*L*C₃)/c)*(∫ x,η x^2∂μ)+
      (4/c^2)*(∫ x,‖intrinsicTraceGradient M η x‖^2∂μ) := by
  let M' := e '' M
  let η' := η∘e.symm
  let μ := a•surfaceMeasure M
  let μ' := a•surfaceMeasure M'
  let U:=weightedLogDistance M v L
  have hM' := rotated_hypersurface e hM
  have hη' : LipschitzWith K η' := by simpa only [mul_one] using hη.comp e.symm.isometry.lipschitzWith
  have hs' : closure (M'∩support η')⊆R:=by
    change closure (e '' M∩support (η∘e.symm))⊆R
    rw [rotated_cutoff_support];exact hs
  have hLoc : LocallyLipschitzOn M' η' := by
    intro x hx; exact ⟨K,M',self_mem_nhdsWithin,hη'.lipschitzOnWith⟩
  have H:=contactGlobalCaccioppoli_trace hM hM' hn hv hBounds hne hL hC hSmooth hLap hR hD hContacts
    hLoc hs' a
  dsimp only at H
  have hMap:Measure.map e μ=μ':=by dsimp [μ,μ',M'];rw [Measure.map_smul a e.continuous.measurable.aemeasurable,rotated_area_map e hM]
  have hNorm (x:V) (hx:x∈M) : ‖intrinsicTraceGradient M' η' (e x)‖=‖intrinsicTraceGradient M η x‖:=by
    rw [rotated_trace_gradient e hM η' hx,e.norm_map]
    have he : η'∘e=η := by funext y; simp [η']
    rw [he]
  have hMapI {F:V→ℝ} (hF:Measurable F) : (∫ x,F x ∂μ')=∫ x,F (e x) ∂μ:=by
    rw [←hMap]
    exact integral_map e.continuous.measurable.aemeasurable hF.aestronglyMeasurable
  have hF1:Measurable (fun x=>η' x^2*‖intrinsicTraceGradient M' U x‖^2):=
    (hη'.continuous.measurable.pow_const _).mul ((intrinsicTraceGradient_measurable hM' U).norm.pow_const _)
  have hF2:Measurable (fun x=>η' x^2):=hη'.continuous.measurable.pow_const _
  have hF3:Measurable (fun x=>‖intrinsicTraceGradient M' η' x‖^2):=(intrinsicTraceGradient_measurable hM' η').norm.pow_const _
  change (∫ x,η' x^2*‖intrinsicTraceGradient M' U x‖^2∂μ')≤
    (2*(1+2*L*C₃)/Contacts.contactCoercivity n L)*(∫ x,η' x^2∂μ')+
    (4/(Contacts.contactCoercivity n L)^2)*(∫ x,‖intrinsicTraceGradient M' η' x‖^2∂μ') at H
  rw [hMapI hF1,hMapI hF2,hMapI hF3] at H
  have hI : (∫ x,‖intrinsicTraceGradient M' η' (e x)‖^2∂μ)=
      ∫ x,‖intrinsicTraceGradient M η x‖^2∂μ := by
    apply integral_congr_ae
    have hAE : ∀ᵐ x ∂surfaceMeasure M,x∈M:=ae_restrict_mem hM.1.measurableSet
    filter_upwards [ae_smul_measure hAE a] with x hx
    rw [hNorm x hx]
  rw [hI] at H
  simpa only [η',Function.comp_apply,e.symm_apply_apply,M',μ,U] using H

end YauGap.Rotation
