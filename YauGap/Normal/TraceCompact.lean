module

public import YauGap.Normal.CompactCriterion
public import YauGap.Harmonic.TraceGlobal
public import YauGap.Extension.EquatorIntegral
public import YauGap.Rellich.Compact

/-! # Strong compactness of the trace on a fixed smooth hypersurface -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric
open scoped ContDiff Topology

namespace YauGap.Normal

open Harmonic Geometry Extension Rellich

variable {n : ℕ} {M : Set (E (n+2))} {i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)}
    {f g : E (n+2) → ℝ}

theorem full_norm (hf : ContDiff ℝ ∞ f) :
    ‖sideJetL2 (unitSphere n) f hf‖ ^ 2 =
      (∫ x, f x ^ 2 ∂sphereVolume n) + (∫ x, ‖roundGradient f x‖ ^ 2 ∂sphereVolume n) := by
  have hm : sideMeasure (unitSphere n) = sphereVolume n :=
    Measure.restrict_restrict_of_subset Subset.rfl
  rw [sideJetL2_norm_sq, hm]

theorem trace_bound (hM : Hypersurface M) :
    ∃ C : ℝ, ∀ f : E (n+2) → ℝ, ∀ hf : ContDiff ℝ ∞ f,
      surfaceMass M f ≤ C * ‖sideJetL2 (unitSphere n) f hf‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := surface_trace_interpolation hM 1 zero_lt_one
  refine ⟨max C 1, fun f hf => ?_⟩
  rw [full_norm, mul_add]
  exact (h f hf).trans (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (integral_nonneg fun _ => sq_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right C 1) (integral_nonneg fun _ => sq_nonneg _)))

def traces (hM : Hypersurface M) : Set (Lp ℝ 2 (surfaceMeasure M)) :=
  {u | ∃ f, ∃ hf : ContDiff ℝ ∞ f, u = surfaceL2 hM f hf.continuous ∧
    ‖sideJetL2 (unitSphere n) f hf‖ ^ 2 ≤ 4}

theorem norm_lift (hi : i '' unitSphere n = equator (n+1)) (hf : ContDiff ℝ ∞ f) :
    surfaceMass (equator (n+1)) (roundLift i f) +
    dirichletEnergy (equator (n+1)) (roundLift i f) =
      ‖sideJetL2 (unitSphere n) f hf‖ ^ 2 :=
  supported_side_norm hi (isCompact_unitSphere n).measurableSet hf inter_subset_right

theorem lift_bounds (hi : i '' unitSphere n = equator (n+1)) (hf : ContDiff ℝ ∞ f)
    (hb : ‖sideJetL2 (unitSphere n) f hf‖ ^ 2 ≤ 4) :
    surfaceMass (equator (n+1)) (roundLift i f) ≤ 4 ∧
      dirichletEnergy (equator (n+1)) (roundLift i f) ≤ 4 := by
  rw [← norm_lift hi] at hb
  exact ⟨(le_add_of_nonneg_right (show 0 ≤ dirichletEnergy _ _ from
      integral_nonneg fun _ => sq_nonneg _)).trans hb,
    (le_add_of_nonneg_left (show 0 ≤ surfaceMass _ _ from
      integral_nonneg fun _ => sq_nonneg _)).trans hb⟩

theorem interp_lift (hi : i '' unitSphere n = equator (n+1)) (hM : Hypersurface M)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E (n+2) → ℝ, ∀ hf : ContDiff ℝ ∞ f, ∀ hg : ContDiff ℝ ∞ g,
      ‖sideJetL2 (unitSphere n) f hf‖ ^ 2 ≤ 4 → ‖sideJetL2 (unitSphere n) g hg‖ ^ 2 ≤ 4 →
      surfaceMass M (fun x => f x - g x) ≤ C *
        surfaceMass (equator (n+1)) (fun y => roundLift i f y - roundLift i g y) + η := by
  obtain ⟨C,hC,h⟩ := surface_trace_interpolation hM (η / 16) (by positivity)
  refine ⟨C,hC,fun f g hf hg h1 h2 => (h _ (hf.sub hg)).trans ?_⟩
  have hE := hypersurface_equator (n+1) (Nat.succ_pos n)
  have he := energy_sub_le hE ((smooth_roundLift i hf).of_le (by simp))
    ((smooth_roundLift i hg).of_le (by simp))
  have he' : dirichletEnergy (equator (n+1)) (roundLift i (fun x => f x - g x)) ≤ 16 := by
    exact he.trans (by linarith [(lift_bounds hi hf h1).2, (lift_bounds hi hg h2).2])
  rw [equator_energy hi (smooth_roundLift i (hf.sub hg)), roundLift_comp] at he'
  simp only [equator_mass hi, roundLift_apply]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ η/16)).trans_eq
    (by ring))

theorem trace_compact (hM : Hypersurface M) : IsCompact (closure (traces hM)) := by
  classical
  obtain ⟨i, hi⟩ := exists_equator_isometry n
  have hE := hypersurface_equator (n+1) (Nat.succ_pos n)
  have hdata (x : traces hM) : ∃ f, ∃ hf : ContDiff ℝ ∞ f,
      x.val = surfaceL2 hM f hf.continuous ∧ ‖sideJetL2 (unitSphere n) f hf‖ ^ 2 ≤ 4 := x.property
  choose f hf he hb using hdata
  let p (x : traces hM) := surfaceL2 hE (roundLift i (f x)) (smooth_roundLift i (hf x)).continuous
  have hp (x : traces hM) : p x ∈ boundedRestrictions hE 4 4 :=
    ⟨_,smooth_roundLift i (hf x),rfl,lift_bounds hi (hf x) (hb x)⟩
  suffices ht : TotallyBounded (traces hM) from ht.closure.isCompact_of_isClosed isClosed_closure
  apply totallyBounded_estimate p (totallyBounded_restrictions hE 4 4) hp
  intro η hη
  obtain ⟨C,hC,h⟩ := interp_lift hi hM η hη
  refine ⟨C,hC,fun x y => ?_⟩
  unfold p
  rw [he x, he y, dist_eq_norm, surfaceL2_norm_sub_sq, dist_eq_norm, surfaceL2_norm_sub_sq]
  exact h _ _ (hf x) (hf y) (hb x) (hb y)

end YauGap.Normal
