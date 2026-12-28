module
public import YauGap.Rotation.ContactGlobalCaccioppoli
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Arbitrary Lipschitz traces on the compact hypersurface can be
extended to actual compact supported ambient cutoffs without changing
their intrinsic gradient. This also removes the ambient-support
interpretation of the cutoff condition. -/
@[expose] public noncomputable section
open Set Filter Function MeasureTheory YauGap Geometry Metric Matrix
open scoped Topology ContDiff BigOperators NNReal Matrix InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ} {M M':Set (E (n+2))} {v:E (n+2)→ℝ} {L:ℝ}
 {R:Set (E (n+2))}

theorem intrinsicTraceGradient_congr_on (hM:Hypersurface M) {f g:E (n+2)→ℝ}
    (he:EqOn f g M) : intrinsicTraceGradient M f=intrinsicTraceGradient M g := by
  funext x
  by_cases hx:x∈M
  · obtain ⟨O,X,hX,a,ha,rfl⟩:=hM.2.2.2.1 x hx
    rw [intrinsicTraceGradient_eq_chart hX ha,intrinsicTraceGradient_eq_chart hX ha]
    have hEq:(f∘X)=ᶠ[𝓝 a](g∘X):=by
      filter_upwards [hX.1.mem_nhds ha] with y hy
      exact he (Area.patch_image_subset hX (Subset.rfl:O⊆O) ⟨y,hy,rfl⟩)
    unfold chartGradAlong chartGradCoeffs
    rw [hEq.fderiv_eq]
  · rw [intrinsicTraceGradient_zero_off hx,intrinsicTraceGradient_zero_off hx]

theorem ambient_cutoff_extension (hM:IsCompact M) {η:E (n+2)→ℝ}
    (hη:LocallyLipschitzOn M η) (hR:IsOpen R)
    (hs:closure (M∩support η)⊆R) :
    ∃ K:ℝ≥0,∃ g:E (n+2)→ℝ,LipschitzWith K g ∧ HasCompactSupport g ∧
      tsupport g⊆R ∧ EqOn g η M := by
  obtain ⟨K,hK⟩:=hη.exists_lipschitzOnWith_of_compact hM
  obtain ⟨g,hg,he⟩:=hK.extend_real
  let S:=closure (M∩support η)
  have hS:IsCompact S:=hM.of_isClosed_subset isClosed_closure
    (closure_minimal inter_subset_left hM.isClosed)
  obtain ⟨δ,hδ,hSR⟩:=hS.exists_cthickening_subset_open hR hs
  let V:=thickening δ S
  have hV:IsOpen V:=isOpen_thickening
  have hSV:S⊆V:=self_subset_thickening hδ _
  obtain ⟨χ,hχ,hχrange,hχsupport,hχone⟩:=exists_contDiff_support_eq_eq_one_iff (n:=(⊤:ℕ∞)) hV hS.isClosed hSV
  have hχS:tsupport χ⊆cthickening δ S:=by
    change closure (support χ)⊆_
    rw [hχsupport]
    exact closure_thickening_subset_cthickening _ _
  have hχc:HasCompactSupport χ:=hS.cthickening.of_isClosed_subset (isClosed_tsupport _) hχS
  obtain ⟨Kχ,hKχ⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hχc hχ (by simp)
  obtain ⟨B,hB⟩:=hM.exists_bound_of_continuousOn hg.continuous.continuousOn
  let b:ℝ≥0:=⟨max B 0,le_max_right _ _⟩
  let g₀ (x:E (n+2)):ℝ:=max (min (g x) (b:ℝ)) (-(b:ℝ))
  have hg₀:LipschitzWith K g₀:=(hg.min_const (b:ℝ)).max_const (-(b:ℝ))
  have hb (x:E (n+2)):‖g₀ x‖≤(b:ℝ):=by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_right _ _,max_le (min_le_right _ _) (by linarith [show (0:ℝ)≤(b:ℝ) by positivity])⟩
  have hχB (x:E (n+2)):‖χ x‖≤(1:ℝ≥0):=by
    obtain ⟨h₀,h₁⟩:=hχrange ⟨x,rfl⟩
    rw [Real.norm_of_nonneg h₀]
    exact h₁
  let F (x:E (n+2)):ℝ:=χ x*g₀ x
  have hF:LipschitzWith (1*K+b*Kχ) F:=lipschitz_bounded_product hKχ hg₀ hχB hb
  refine ⟨_,F,hF,hχc.mul_right, (tsupport_mul_subset_left.trans (hχS.trans hSR)),?_⟩
  intro x hx
  have hbound:|g x|≤(b:ℝ):=by rw [←Real.norm_eq_abs];exact (hB x hx).trans (le_max_left _ _)
  have h₀:g₀ x=g x:=by
    unfold g₀
    rw [min_eq_left (abs_le.mp hbound).2,max_eq_left (abs_le.mp hbound).1]
  have hgη:g x=η x:=(he hx).symm
  change χ x*g₀ x=η x
  rw [h₀,hgη]
  by_cases ht:x∈support η
  · rw [(hχone x).mp (subset_closure ⟨hx,ht⟩),one_mul]
  · rw [notMem_support.mp ht,mul_zero]

/-- The Caccioppoli conclusion in its exact trace-cutoff form. The
measure may be any finite positive constant multiple of area. -/
theorem contactGlobalCaccioppoli_trace (hM:Hypersurface M) (hM':Hypersurface M') (hn:0<n)
    (hv:ContinuousOn v M) (hBounds:∀ y∈M,0≤v y∧v y≤1)
    (hne:(Contacts.competitors M v).Nonempty) {C₃:ℝ} (hL:0<L) (hC:0≤C₃)
    (hSmooth:∀ (V:Set (E n)) (Y:E n→E (n+2)),Patch M V Y→
      ∀ b∈V,0<v (Y b)→ContDiffAt ℝ ∞ (v∘Y) b)
    (hLap:∀ (V:Set (E n)) (Y:E n→E (n+2)),Patch M V Y→
      ∀ b∈V,0<v (Y b)→ -C₃≤localLaplacian Y (v∘Y) b)
    (hR:IsOpen R)
    (hD:∀ a∈M'∩R,0<Contacts.distance M v L a)
    (hContacts:∀ x∈M'∩R,∃ y∈M,1/4<v y ∧
          Contacts.distance M v L x=Contacts.cost v L x y ∧ dist x y≤1)
    {η:E (n+2)→ℝ} (hη:LocallyLipschitzOn M' η)
    (hs:closure (M'∩support η)⊆R) (a:ℝ≥0∞) :
    let U:=weightedLogDistance M v L
    let c:=Contacts.contactCoercivity n L
    let μ:=a • surfaceMeasure M'
    (∫ x,η x^2*‖intrinsicTraceGradient M' U x‖^2∂μ)≤
      (2*(1+2*L*C₃)/c)*(∫ x,η x^2∂μ)+
      (4/c^2)*(∫ x,‖intrinsicTraceGradient M' η x‖^2∂μ) := by
  obtain ⟨K,g,hg,hgc,hgS,hEq⟩:=ambient_cutoff_extension hM'.1 hη hR hs
  have H:=contactGlobalCaccioppoli hM hM' hn hv hBounds hne hL hC hSmooth hLap hR hD hContacts
    hg hgc (inter_subset_right.trans hgS)
  have hd:intrinsicTraceGradient M' g=intrinsicTraceGradient M' η:=intrinsicTraceGradient_congr_on hM' hEq
  rw [hd] at H
  let U:=weightedLogDistance M v L
  have hEq₀:(fun x=>g x^2)=ᵐ[surfaceMeasure M'] fun x=>η x^2:=by
    filter_upwards [ae_restrict_mem (μ:=μHE[n]) hM'.1.measurableSet] with x hx
    rw [hEq hx]
  have hEq₁:(fun x=>g x^2*‖intrinsicTraceGradient M' U x‖^2)=ᵐ[surfaceMeasure M']
      fun x=>η x^2*‖intrinsicTraceGradient M' U x‖^2:=by
    filter_upwards [hEq₀] with x hx
    rw [hx]
  change (∫ x,g x^2*‖intrinsicTraceGradient M' U x‖^2∂surfaceMeasure M')≤_ at H
  rw [integral_congr_ae hEq₁,integral_congr_ae hEq₀] at H
  simp only [integral_smul_measure,smul_eq_mul]
  have HH:=mul_le_mul_of_nonneg_left H (ENNReal.toReal_nonneg (a:=a))
  linarith only [HH]

end YauGap.Rotation
