module

public import YauGap.Harmonic.Trace
public import YauGap.Geometry.ReillyPatchCollar
public import YauGap.Geometry.ReillyChartNeighborhood
public import YauGap.RayleighHilbert

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set

namespace YauGap.Harmonic

open Geometry

variable {n : ℕ} {M : Set (E (n + 2))}

private theorem local_surface_trace_interpolation (hM : Hypersurface M) {p : E (n + 2)} (hp : p ∈ M) :
    ∃ V : Set (E (n + 2)), IsOpen V ∧ p ∈ V ∧ ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ f : E (n + 2) → ℝ, ContDiff ℝ ∞ f →
        (∫ y in V, f y ^ 2 ∂surfaceMeasure M) ≤ C * (∫ y, f y ^ 2 ∂sphereVolume n) +
          ε * ∫ y, ‖Geometry.roundGradient f y‖ ^ 2 ∂sphereVolume n := by
  obtain ⟨U, X, hX, x, hx, rfl⟩ := hM.2.2.2.1 p hp
  let i : Fin (n + 1) := 0
  obtain ⟨ν, Y, O, hx₀, hReg, hY, hstrip, hright, _⟩ :=
    exists_regular_euclideanSphericalNormalStrip hX hx hM.2.2.1 i
  let Z := euclideanSphericalNormalStrip X ν i
  let x₀ := coordinateFaceLift i 0 x
  let L := coordinateFaceSplit i
  let R : E (n + 2) → E (n + 1) := L.symm ∘ Y
  have hZx : Z x₀ = X x := euclideanSphericalNormalStrip_zero X ν i x
  have hxi : x₀ i = 0 := by
    rw [← coordinateFaceSplit_apply_snd, coordinateFaceSplit_coordinateFaceLift]
  have hRx : R (X x) = x₀ := by
    change L.symm (Y (X x)) = x₀
    rw [← hZx, (hstrip x₀ hx₀).1, L.symm_apply_apply]
  have hR : ContinuousAt R (X x) := (L.symm.continuous.continuousAt.comp hY.continuousAt)
  obtain ⟨r, hr, hBig⟩ := exists_closed_coordinateBox_subset_nhds (hReg.1.mem_nhds hx₀)
  let a (j : Fin (n + 1)) := if j = i then 0 else x₀ j - r
  let b (j : Fin (n + 1)) := x₀ j + r
  have hai : a i = 0 := by simp [a]
  have hbi : b i = r := by simp [b, hxi]
  have hrBox : 0 < b i - a i := by rwa [hai, hbi, sub_zero]
  have hlow : (fun j => x₀ j - r) ≤ a := by
    intro j
    by_cases hj : j = i
    · rw [hj]
      change x₀ i - r ≤ a i
      rw [hai, hxi, zero_sub]
      exact neg_nonpos.mpr hr.le
    · simp [a, hj]
  have hab : a ≤ b := by
    intro j
    by_cases hj : j = i
    · rw [hj, hai, hbi]; exact hr.le
    · simp [a, hj, b]; linarith
  have hbox : WithLp.toLp 2 '' Icc a b ⊆ O := by
    rintro _ ⟨v, hv, rfl⟩
    exact hBig ⟨v, ⟨le_trans hlow hv.1, hv.2⟩, rfl⟩
  have hhalf : Z '' (WithLp.toLp 2 '' pi univ (fun j => Ioo (a j) (b j))) ⊆ unitSphere n := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hv' : v ∈ Icc a b := ⟨fun j => ((mem_pi.mp hv j (mem_univ _)).1).le,
      fun j => ((mem_pi.mp hv j (mem_univ _)).2).le⟩
    exact (hstrip _ (hbox ⟨v, hv', rfl⟩)).2.1
  have hfaceM : chartCoordinateFace Z a b i (a i) ⊆ M := by
    rintro _ ⟨w, hw, rfl⟩
    have hmem := hbox (mapsTo_coordinateFaceLift_box ⟨le_rfl, hab i⟩ hw)
    apply (hstrip _ hmem).2.2.mpr
    rw [coordinateFaceLift_eq_insertNth]
    change i.insertNth (α := fun _ => ℝ) (a i) (fun j : Fin n => w j) i = 0
    rw [Fin.insertNth_apply_same, hai]
  have hRbox : ∀ᶠ y in 𝓝 (X x),
      R y ∈ WithLp.toLp 2 '' pi univ (fun j => Ioo (x₀ j - r) (x₀ j + r)) := by
    have ht : Tendsto R (𝓝 (X x)) (𝓝 x₀) := by
      rw [← hRx]
      exact hR
    exact ht.eventually (open_coordinateBox_mem_nhds x₀ hr)
  obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.mp (hright.and hRbox)
  have hVface : M ∩ V ⊆ chartCoordinateFace Z a b i (a i) := by
    rintro y ⟨hyM, hyV⟩
    have hyData := (hV hyV).1 (hM.2.2.1 y hyM)
    obtain ⟨v, hv, hRy⟩ := (hV hyV).2
    let u := (Y y).1
    have hu (j : Fin n) : u j = v (i.succAbove j) := by
      calc
        u j = (L (R y)).1 j := by simp [u, R]
        _ = (L (WithLp.toLp 2 v)).1 j := congrArg (fun w => (L w).1 j) hRy.symm
        _ = v (i.succAbove j) := coordinateFaceSplit_apply_fst i (WithLp.toLp 2 v) j
    have huFace : u ∈ WithLp.toLp 2 '' Icc (a ∘ i.succAbove) (b ∘ i.succAbove) := by
      refine ⟨fun j => u j, ⟨?_, ?_⟩, rfl⟩
      · intro j
        change a (i.succAbove j) ≤ u j
        rw [show a (i.succAbove j) = x₀ (i.succAbove j) - r by simp [a, Fin.succAbove_ne], hu]
        exact ((mem_pi.mp hv (i.succAbove j) (mem_univ _)).1).le
      · intro j
        change u j ≤ b (i.succAbove j)
        rw [hu]
        exact ((mem_pi.mp hv (i.succAbove j) (mem_univ _)).2).le
    have huR : coordinateFaceLift i (a i) u = R y := by
      apply L.injective
      change coordinateFaceSplit i (coordinateFaceLift i (a i) u) = L (L.symm (Y y))
      rw [coordinateFaceSplit_coordinateFaceLift, ContinuousLinearEquiv.apply_symm_apply, hai]
      exact Prod.ext rfl (hyData.2.2.mp hyM).symm
    exact ⟨u, huFace, by rw [Function.comp_apply, huR]; exact hyData.2.1⟩
  refine ⟨V, hVo, hxV, fun ε hε => ?_⟩
  obtain ⟨C, hC, hC'⟩ := chart_face_trace_interpolation hReg (fun z hz => (hstrip z hz).2.1)
    hab hbox i hrBox Subset.rfl hhalf hε
  have hμS : sideMeasure (unitSphere n) = sphereVolume n := Measure.restrict_restrict_of_subset Subset.rfl
  refine ⟨C, hC, fun f hf => ?_⟩
  have hface := hC' f hf
  rw [hμS] at hface
  refine le_trans ?_ hface
  have hI : IntegrableOn (fun y => f y ^ 2) (chartCoordinateFace Z a b i (a i))
      (μHE[n] : Measure (E (n + 2))) := by
    have h := (integrable_surface_of_continuous hM (hf.continuous.pow 2)).integrableOn
      (s := chartCoordinateFace Z a b i (a i))
    change Integrable (fun y => f y ^ 2) ((surfaceMeasure M).restrict _) at h
    rwa [surfaceMeasure, Measure.restrict_restrict_of_subset hfaceM] at h
  rw [surfaceMeasure, Measure.restrict_restrict hVo.measurableSet]
  exact setIntegral_mono_set hI (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hy => hVface ⟨hy.2, hy.1⟩)

/-- The surface trace is infinitesimally form bounded with respect to the round Dirichlet
energy. The comparison uses the normalized Hausdorff measures of both dimensions. -/
theorem surface_trace_interpolation (hM : Hypersurface M) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E (n + 2) → ℝ, ContDiff ℝ ∞ f →
      surfaceMass M f ≤ C * (∫ x, f x ^ 2 ∂sphereVolume n) +
        ε * ∫ x, ‖Geometry.roundGradient f x‖ ^ 2 ∂sphereVolume n := by
  classical
  let μ := surfaceMeasure M
  let : IsFiniteMeasure μ := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hlocal (x : M) := local_surface_trace_interpolation hM x.property
  choose V hVo hxV htrace using hlocal
  obtain ⟨s, hs⟩ := hM.1.elim_finite_subcover V hVo
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let η := ε / ((s.card : ℝ) + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηs : (s.card : ℝ) * η ≤ ε := by
    dsimp [η]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < (s.card : ℝ) + 1)).2
    nlinarith
  choose C hC hCl using fun x => htrace x η hη
  refine ⟨1 + ∑ x ∈ s, C x,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun x _ => (hC x).le), fun f hf => ?_⟩
  have hI := integrable_surface_of_continuous hM hf.continuous
  have hI₂ := integrable_surface_of_continuous hM (hf.continuous.pow 2)
  have hsum (t : Finset M) :
      Poincare.errorSq μ (⋃ x ∈ t, V x) f 0 ≤ ∑ x ∈ t, Poincare.errorSq μ (V x) f 0 := by
    induction t using Finset.induction_on with
    | empty => simp [Poincare.errorSq]
    | @insert x t hx ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hx]
      have ho : IsOpen (⋃ y ∈ t, V y) := isOpen_iUnion fun y => isOpen_iUnion fun _ => hVo y
      exact (Poincare.errorSq_union_le hI hI₂ _ ho.measurableSet 0).trans (add_le_add_right ih _)
  have hcover : ∀ᵐ x ∂μ, x ∈ ⋃ y ∈ s, V y :=
    (ae_restrict_mem (μ := (μHE[n] : Measure (E (n + 2)))) hM.1.measurableSet).mono fun _ hx => hs hx
  have hmass : surfaceMass M f ≤ ∑ x ∈ s, ∫ y in V x, f y ^ 2 ∂μ := by
    rw [surfaceMass, integral_eq_setIntegral hcover]
    simpa only [Poincare.errorSq, sub_zero] using hsum s
  have hm : 0 ≤ ∫ y, f y ^ 2 ∂sphereVolume n := integral_nonneg fun _ => sq_nonneg _
  have he : 0 ≤ ∫ y, ‖Geometry.roundGradient f y‖ ^ 2 ∂sphereVolume n := integral_nonneg fun _ => sq_nonneg _
  refine hmass.trans ((Finset.sum_le_sum (fun x _ => hCl x f hf)).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, ← mul_assoc (s.card : ℝ) η]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hm) (mul_le_mul_of_nonneg_right hηs he)

end YauGap.Harmonic
