module

public import YauGap.Limit.RescaledChartNull
public import YauGap.Limit.RescaledPoissonHessian

@[expose] public noncomputable section

open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open Filter Function InnerProductSpace MeasureTheory Metric Set

namespace YauGap.Limit

open Geometry Harmonic Separation

variable {n : ℕ} {M : Set (E (n + 2))} {c : Round n → Bool}

/-- A scalar expression continuous up to the boundary in each pulled-back chamber
is integrable on a compact coordinate window. The missing interface is null for
coordinate volume. -/
theorem SphereChartWindow.integrableOn_glue_pullback (C : SphereChartWindow n)
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {K : Set (E (n + 1))} (hK : IsCompact K) {g : Bool → E (n + 1) → ℝ}
    (hg : ∀ s x, x ∈ K → C.point x ∈ closure (region M c s) → ContinuousAt (g s) x) :
    IntegrableOn (fun x => glueSphereRegions M c (fun s _ => g s x) (C.point x)) K := by
  let P (s : Bool) := K ∩ C.point ⁻¹' region M c s
  let D (s : Bool) := K ∩ C.point ⁻¹' closure (region M c s)
  let z (x : E (n + 1)) := glueSphereRegions M c (fun s _ => g s x) (C.point x)
  have hP s : MeasurableSet (P s) :=
    hK.measurableSet.inter ((hc.region_measurable hM s).preimage C.smooth_point.continuous.measurable)
  have hPK s : P s ⊆ K := inter_subset_left
  have hPD (s : Bool) : P s ⊆ D s := inter_subset_inter_right _ (preimage_mono subset_closure)
  have hD s : IsCompact (D s) :=
    hK.inter_right (isClosed_closure.preimage C.smooth_point.continuous)
  have hI (s : Bool) : IntegrableOn z (P s) := by
    have hCont : ContinuousOn (g s) (D s) := fun x hx => (hg s x hx.1 hx.2).continuousWithinAt
    have hI' : IntegrableOn (g s) (P s) volume := hCont.integrableOn_of_subset_isCompact (hD s) (hP s) (hPD s)
      (ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono (hPK s)))
    refine hI'.congr_fun ?_ (hP s)
    intro x hx
    exact (eqOn_glueSphereRegions (fun t _ => g t x) s hx.2).symm
  have hFull : ∀ᵐ x ∂volume.restrict K, x ∈ P false ∪ P true := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (E (n + 1)))) hK.measurableSet,
      ae_chart_avoids_spherical_interface hM C.smooth_point.continuous C.regular hK.measurableSet (subset_univ K)]
      with x hx hxM
    have hSide : C.point x ∈ region M c false ∪ region M c true := by
      rw [region_union]
      exact ⟨by simpa [Round, unitSphere, Metric.mem_sphere] using C.sphere_point x, hxM⟩
    exact hSide.elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
  have hEq := Measure.restrict_eq_self_of_ae_mem hFull
  rw [Measure.restrict_restrict_of_subset (union_subset (hPK false) (hPK true))] at hEq
  change Integrable z (volume.restrict K)
  rw [← hEq]
  exact (hI false).union (hI true)

theorem SphereChartWindow.integrableOn_pullbackValue (C : SphereChartWindow n)
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {K : Set (E (n + 1))} (hK : IsCompact K)
    {f : Bool → E (n + 2) → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q) :
    IntegrableOn (C.pullbackValue M c f) K := by
  have heq : C.pullbackValue M c f = fun x =>
      glueSphereRegions M c (fun s _ => f s (C.point x)) (C.point x) := by
    funext x
    classical
    by_cases hs : C.point x ∈ region M c false <;>
      simp [SphereChartWindow.pullbackValue, glueSphereRegions, hs]
  rw [heq]
  exact C.integrableOn_glue_pullback hM hc hK fun s x _ hx =>
    (hf s _ hx).continuousAt.comp C.smooth_point.continuous.continuousAt

theorem SphereChartWindow.integrableOn_pullbackDirectional (C : SphereChartWindow n)
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {K : Set (E (n + 1))} (hK : IsCompact K)
    {f : Bool → E (n + 2) → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q) (v : E (n + 1)) :
    IntegrableOn (C.pullbackDirectional M c f v) K := by
  have heq : C.pullbackDirectional M c f v = fun x => glueSphereRegions M c
      (fun s _ => fderiv ℝ (f s) (C.point x) (fderiv ℝ C.point x v)) (C.point x) := by
    funext x
    classical
    by_cases hs : C.point x ∈ region M c false <;>
      simp [SphereChartWindow.pullbackDirectional, glueSphereRegions, hs]
  rw [heq]
  exact C.integrableOn_glue_pullback hM hc hK fun s x _ hx =>
    (((hf s _ hx).continuousAt_fderiv (by simp)).comp C.smooth_point.continuous.continuousAt).clm_apply
      ((C.smooth_point.continuous_fderiv (by simp)).continuousAt.clm_apply continuousAt_const)

theorem SphereChartWindow.integrableOn_directionalConnectionTerm (C : SphereChartWindow n)
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {K : Set (E (n + 1))} (hK : IsCompact K)
    {f : Bool → E (n + 2) → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q) (v : E (n + 1)) :
    IntegrableOn (C.directionalConnectionTerm M c f v) K := by
  unfold SphereChartWindow.directionalConnectionTerm
  refine C.integrableOn_glue_pullback hM hc hK fun s x _ hx => ?_
  have hΓ : ContinuousAt (fun y => WithLp.toLp 2 (chartConnectionCoord C.point y v)) x := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).continuousAt.comp
    apply continuousAt_pi.mpr
    intro j
    exact continuousAt_chartConnectionCoord ((C.smooth_point.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt)
      (chartGram_posDef (C.regular.2.2.1 x (mem_univ _))).det_pos.ne' v j
  exact (((hf s _ hx).comp x C.smooth_point.contDiffAt).continuousAt_fderiv (by simp)).clm_apply hΓ

theorem SphereChartWindow.integrableOn_regularHessianDirectional_pow (C : SphereChartWindow n)
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {K : Set (E (n + 1))} (hK : IsCompact K)
    {f : Bool → E (n + 2) → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q) (v : E (n + 1)) (k : ℕ) :
    IntegrableOn (fun x => C.regularHessianDirectional M c f v x ^ k) K := by
  let w := fun x => fderiv ℝ C.point x v
  let H (s : Bool) (x : E (n + 1)) := roundHessian (f s) (C.point x) (w x) (w x)
  have heq : (fun x => C.regularHessianDirectional M c f v x ^ k) = fun x =>
      glueSphereRegions M c (fun s _ => H s x ^ k) (C.point x) := by
    funext x
    classical
    by_cases hs : C.point x ∈ region M c false <;>
      simp [SphereChartWindow.regularHessianDirectional, H, w, glueSphereRegions, hs]
  rw [heq]
  refine C.integrableOn_glue_pullback hM hc hK fun s x _ hx => ?_
  have hC := C.smooth_point.continuous.continuousAt (x := x)
  have hw : ContinuousAt w x :=
    (C.smooth_point.continuous_fderiv (by simp)).continuousAt.clm_apply continuousAt_const
  have h₁ := ((hf s _ hx).continuousAt_fderiv (by simp)).comp hC
  have h₂ := (((hf s _ hx).fderiv_right (m := 1) (by simp)).continuousAt_fderiv (by norm_num)).comp hC
  exact (((h₂.clm_apply hw).clm_apply hw).sub ((h₁.clm_apply hC).mul (hw.inner hw))).pow k

theorem SphereChartWindow.integrableOn_regularHessianDirectional (C : SphereChartWindow n)
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {K : Set (E (n + 1))} (hK : IsCompact K)
    {f : Bool → E (n + 2) → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q) (v : E (n + 1)) :
    IntegrableOn (C.regularHessianDirectional M c f v) K := by
  simpa only [pow_one] using C.integrableOn_regularHessianDirectional_pow hM hc hK hf v 1

theorem SphereChartWindow.memLp_regularHessianDirectional (C : SphereChartWindow n)
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {K : Set (E (n + 1))} (hK : IsCompact K)
    {f : Bool → E (n + 2) → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q) (v : E (n + 1)) :
    MemLp (C.regularHessianDirectional M c f v) 2 (volume.restrict K) :=
  (memLp_two_iff_integrable_sq
    (C.integrableOn_regularHessianDirectional hM hc hK hf v).aestronglyMeasurable).2
      (C.integrableOn_regularHessianDirectional_pow hM hc hK hf v 2)

/-- A smooth test coefficient is bounded on the closed coordinate window, so multiplying
an integrable physical field by that coefficient preserves its integrability. -/
theorem IntegrableOn.mul_continuous_chart {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure F}
    {K : Set F} (hK : IsCompact K) {a b : F → ℝ}
    (ha : IntegrableOn a K μ) (hb : Continuous b) :
    Integrable (fun x => a x * b x) (μ.restrict K) := by
  obtain ⟨R, hR⟩ := (hK.image hb).isBounded.exists_norm_le
  exact ha.mul_bdd hb.aestronglyMeasurable
    ((ae_restrict_mem hK.measurableSet).mono fun x hx => hR (b x) ⟨x, hx, rfl⟩)

end YauGap.Limit
