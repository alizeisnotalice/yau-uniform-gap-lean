module
public import YauGap.Rotation.ProjectedGradientRegularRemoveConnection
public import YauGap.Rotation.ProjectedGradientRegularWeightedComplete

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation
open Geometry Harmonic Hodge Separation Sampling Limit

/-- Original case(a) on one patch, with only the genuine regular Hessian
energy remaining. The bounded frame derivative contributes to e=O(hL)
using the exact volume row, not to any additional global energy budget. -/
theorem projectedRegular_literal_hessian_patch_custom (n:ℕ) (hn:1≤n) :
    ∃ C D:ℝ,0<C ∧ 0<D ∧
    ∀ (M:Set (E (n+2))) (c:Round n→Bool) (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    (f:Bool→E (n+2)→ℝ) (hf:∀s,ContDiff ℝ ∞ (f s))
    (a b ψ:E (n+2)→ℝ) (hTrace:∀s,EqOn (f s) a M) (hCharge:EqOn b (sphereTraceCharge M c f) M)
    (hRep:EqOn ψ (glueSphereRegions M c f) (unitSphere n))
    (S Q:Set (E (n+2))) (hS:MeasurableSet S) (hQ:MeasurableSet Q)
    {h L κ κ₀ V T:ℝ},0<h→6*h≤1→0≤L→0≤κ→0≤κ₀→0≤V→0≤T→
    (∀y∈S,ball y (6*h)⊆Q)→
    (∀x∈Q∩(unitSphere n\M),‖gradient (radialExtension ψ) x‖≤L)→
    ∀ (τS:Measure (RoundSphere n)) [SFinite τS],(∀ᵐ y:RoundSphere n ∂τS,y.val∈S∩M)→
    let τ:=τS.map Subtype.val
    let μ:=(surfaceMeasure M).restrict Q
    let ν:=(sphereVolume n).restrict Q
    (∀x s,0<s→s≤5*h→ν (ball x s)≤ENNReal.ofReal (V*s^(n+1)))→
    (∀x s,0<s→s≤5*h→μ (ball x s)≤ENNReal.ofReal (κ*s^n))→
    (∀x s,0<s→s≤5*h→τ (ball x s)≤ENNReal.ofReal (κ₀*s^n))→
    ∀ (g F H:E (n+2)→ℝ≥0∞) (A:E (n+2)→E (n+2)→ℝ≥0∞),
    Measurable g→Measurable F→Measurable H→Measurable (Function.uncurry A)→
    (∀y∈M,g y=ENNReal.ofReal ‖surfaceGradient M (f true) y‖)→
    (∀z∈unitSphere n\M,F z=ENNReal.ofReal (projectedRegular_bulkSize M c f z))→
    (∀z∈unitSphere n\M,H z=ENNReal.ofReal (projectedRegular_hessianSize M c f z))→
    (∀y∈M,∀z∈M,A y z=ENNReal.ofReal (projectedRegular_jumpSize M c b y z))→
    ((∫⁻ x,(∫⁻ y,rootWedgeMetricTruncated n (5*h) x y*A x y∂μ)^2∂τ)≤
      12*ENNReal.ofReal (((2:ℝ)^n)^2*κ*T*(5*h)))→
    (projectedRegular_pairMass μ τ A (h+5*h)≤ENNReal.ofReal (T*(h+5*h)^(n+1)))→
      (∫⁻ y,ENNReal.ofReal (projectedGradientBallEnergy M ψ y h)∂τS)≤
      ENNReal.ofReal (C/h^(n+1))*(8*(ENNReal.ofReal D)^2*
        projectedRegular_patchRHS τ ν n h κ κ₀ V T g H
          (ENNReal.ofReal (2*h*L)+2*ENNReal.ofReal L*ENNReal.ofReal (V*(2:ℝ)^(n+1)*(5*h)))) := by
  obtain ⟨C,hC,hNorm⟩:=projectedRegular_average_patch (n:=n)
  obtain ⟨D,hD,hPoint⟩:=projectedRegular_patch_point n hn
  refine ⟨C,D,hC,hD,?_⟩
  intro M c hM hc f hf a b ψ hTrace hCharge hRep S Q hS hQ h L κ κ₀ V T hh hh1 hL hκ hκ₀ hV hT hLocal hGrad τS _ hAE
  dsimp only
  intro hVol hArea hCenter g F H A hg hF hH hA hgE hFE hHE hAE' hAngularCenter hAngularFar
  let τ:=τS.map Subtype.val
  let μ:Measure (E (n+2)):=(surfaceMeasure M).restrict Q
  let ν:Measure (E (n+2)):=(sphereVolume n).restrict Q
  let : IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure (sphereVolume n):=finite_sphereVolume n
  let G0:=projectedRegular_energy M ψ
  have hτ:∀ᵐ y∂τ,y∈S∩M:=by
    rw [ae_map_iff measurable_subtypeVal.aemeasurable]
    exact hAE
    exact (hS.inter hM.1.measurableSet)
  have hν:∀ᵐ x∂ν,x∈unitSphere n\M:=by
    have hν₀:∀ᵐ x∂sphereVolume n,x∈unitSphere n\M:=by
      rw [←sphereVolume_eq_twoSided hM]
      filter_upwards [ae_restrict_mem (μ:=(μHE[n+1]:Measure (E (n+2)))) (isClosed_sphere.measurableSet.diff hM.1.measurableSet)] with z hz
      exact ⟨mem_sphere_zero_iff_norm.mp hz.1,hz.2⟩
    exact ae_restrict_of_ae hν₀
  let R:=ENNReal.ofReal (V*(2:ℝ)^(n+1)*(5*h))
  let e:=ENNReal.ofReal (2*h*L)+2*ENNReal.ofReal L*R
  have hFH:∀ᵐ z∂ν,F z≤H z+ENNReal.ofReal L:=by
    filter_upwards [hν,ae_restrict_mem hQ] with z hz hzQ
    rw [hFE z hz,hHE z hz,projectedRegular_bulkSize_split,
      ENNReal.ofReal_add (projectedRegular_hessianSize_nonneg M c f z) (norm_nonneg _),
      ←projectedRegular_radialGradient_eq hM hc hf ψ hRep hz]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (hGrad z ⟨hzQ,hz⟩))
  have hRow(w:E (n+2)):(∫⁻ z,rootWedgeMetricTruncated n (5*h) w z∂ν)≤R:=
    projectedRegular_volume_row ν n (by positivity) hV hVol w
  have hE : ∀ᵐ y∂τ,∀ᵐ x∂ν.restrict (ball y h),G0 y x≤
      ENNReal.ofReal D*(∑ i:Fin 6,projectedRegular_six μ ν n (5*h) g H e A i y x) := by
    filter_upwards [hτ] with y hy
    filter_upwards [ae_restrict_of_ae hν,ae_restrict_mem measurableSet_ball] with x hx hxB
    have h0:=hPoint M c hM hc f hf a b ψ hTrace hCharge hRep S Q hQ hh hh1 hL hLocal hGrad
      g F A (fun y hy=>hgE y hy.2) (fun z hz=>hFE z hz.1) (fun y hy z hz=>hAE' y hy.2 z hz.1)
      y hy x ⟨hxB,hx⟩
    exact h0.trans (mul_le_mul_right (projectedRegular_six_remove_bounded μ ν n (5*h) g F H
      (ENNReal.ofReal (2*h*L)) (ENNReal.ofReal L) R A hH hFH hRow y x) _)
  have hB:=projectedRegular_complete_ball_budget_custom μ τ ν n hh (show 0<5*h by positivity)
    (show h≤5*h by linarith) hκ hκ₀ hV hT hVol hArea hCenter g H e A hg hH hA hAngularCenter hAngularFar G0 (ENNReal.ofReal D) hE
  have hLocalS:∀ᵐ y:RoundSphere n ∂τS,ball y.val h⊆Q:=by
    filter_upwards[hAE] with y hy
    intro x hx
    exact hLocal y hy.1 (mem_ball.mpr (by linarith [mem_ball.mp hx]))
  have hN:=hNorm M hM ψ τS Q hQ hh (by linarith) hLocalS
  exact hN.trans (mul_le_mul_right hB _)

end YauGap.Rotation
