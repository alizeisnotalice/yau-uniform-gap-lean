module

public import YauGap.Spectral.NormalChainSubsequence
public import YauGap.Extension.EquatorIntegral
public import YauGap.Rellich.Compact
public import YauGap.Limit.PoissonJet
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Spectral

open YauGap.Harmonic YauGap.Limit YauGap.Extension

variable {n : ℕ}

/-- Real Rellich compactness on the fixed round sphere. The proof
transports the already established compact hypersurface inclusion
along the actual isometric equator in one higher dimension. -/
theorem normal_chain_sphere_rellich (n : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : Set (Lp ℝ 2 (sideMeasure (unitSphere n))), IsCompact K ∧
      ∀ p : sphereMeanZeroSpace n, ‖p‖ ≤ R → sphereValueL2 n p.val ∈ K := by
  obtain ⟨i, hi⟩ := exists_equator_isometry n
  let M := equator (n+1)
  have hM := hypersurface_equator (n+1) (Nat.succ_pos n)
  have hPres : MeasurePreserving i (sideMeasure (unitSphere n)) (surfaceMeasure M) := by
    constructor
    · exact i.continuous.measurable
    · rw [sideMeasure_unitSphere, map_sphereVolume hi]
  let pull := Lp.compMeasurePreserving (E := ℝ) (p := 2) i hPres
  have hPull : Continuous pull := (Lp.isometry_compMeasurePreserving hPres).continuous
  let J := closure (Rellich.boundedRestrictions hM ((R+1)^2) ((R+1)^2))
  let K := pull '' J
  have hK : IsCompact K := (Rellich.compact_closure_restrictions hM _ _).image hPull
  refine ⟨K,hK,fun p hp => ?_⟩
  let Q := centeredSphereJetIn n
  have hA (j : ℕ) : ∃ a : CenteredSphereTests n,
      dist (Q a) p < 1/((j:ℝ)+1) := by
    obtain ⟨q, ⟨a,rfl⟩, hq⟩ := Metric.mem_closure_iff.mp (denseRange_centeredSphereJetIn n p) _
      (by positivity : 0 < (1:ℝ)/((j:ℝ)+1))
    exact ⟨a, by rwa [dist_comm]⟩
  choose a ha using hA
  let z (j : ℕ) := Q (a j)
  let f (j : ℕ) := (a j).val.val
  have hf (j : ℕ) : ContDiff ℝ ∞ (f j) := (a j).val.property
  have hZ (j : ℕ) : (z j).val = sideJetL2 (unitSphere n) (f j) (hf j) := rfl
  have hz : Tendsto z atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun _ => dist_nonneg)
      (.of_forall fun j => (ha j).le)
  have hzNorm (j : ℕ) : ‖z j‖ ≤ R+1 := by
    have hab := (ha j).le.trans ((div_le_one (by positivity : 0 < (j:ℝ)+1)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) j] : (1:ℝ) ≤ (j:ℝ)+1))
    calc
      _ = ‖(z j-p)+p‖ := by rw [sub_add_cancel]
      _ ≤ ‖z j-p‖+‖p‖ := norm_add_le _ _
      _ ≤ _ := by rw [← dist_eq_norm]; linarith
  have hm (j : ℕ) : surfaceMass M (roundLift i (f j)) + dirichletEnergy M (roundLift i (f j)) =
      ‖z j‖^2 := by
    simp only [M, equator_mass hi, roundLift_apply, equator_energy hi (smooth_roundLift i (hf j)),
      roundLift_comp]
    change _ = ‖(z j).val‖^2
    rw [hZ, sideJetL2_norm_sq, sideMeasure_unitSphere]
  let F (j : ℕ) := roundLift i (f j)
  let u (j : ℕ) := surfaceL2 hM (F j) (smooth_roundLift i (hf j)).continuous
  have hU (j : ℕ) : u j ∈ J := subset_closure
    ⟨F j, smooth_roundLift i (hf j), rfl,
      (le_add_of_nonneg_right (dirichletEnergy_nonneg M _)).trans
        ((hm j).le.trans (pow_le_pow_left₀ (norm_nonneg _) (hzNorm j) 2)),
      (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans
        ((hm j).le.trans (pow_le_pow_left₀ (norm_nonneg _) (hzNorm j) 2))⟩
  have hEq (j : ℕ) : pull (u j) = sphereValueL2 n (z j).val := by
    rw [hZ]
    apply Lp.ext
    have hUAE := (surfaceL2_ae hM (F j) (smooth_roundLift i (hf j)).continuous)
    have H := hPres.quasiMeasurePreserving.ae_eq_comp hUAE
    filter_upwards [Lp.coeFn_compMeasurePreserving (u j) hPres, H,
      sphereValueL2_smooth_ae (f j) (hf j)] with x hx hy hz
    rw [hx, hz]
    change u j (i x) = f j x
    exact hy.trans (roundLift_apply i (f j) x)
  have hz' : Tendsto (fun j => (z j).val) atTop (𝓝 p.val) :=
    (continuous_subtypeVal.tendsto p).comp hz
  apply hK.isClosed.mem_of_tendsto (((sphereValueL2 n).continuous.tendsto p.val).comp hz')
  exact .of_forall fun j => ⟨u j, hU j, hEq j⟩

set_option synthInstance.maxHeartbeats 200000 in
/-- Common weak H¹ and strong L² subsequence for the finite actual
normal chains. No compactness of the moving hypersurfaces is needed. -/
theorem normal_chain_sphere_joint_subsequence {ι : Type*} [Finite ι]
    (f : ℕ → ι → sphereMeanZeroSpace n) (R : ℝ) (hR : 0 ≤ R)
    (hf : ∀ i j, ‖f i j‖ ≤ R) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ V : ι → sphereMeanZeroSpace n, ∀ j,
      (∀ y : sphereMeanZeroSpace n, Tendsto (fun i => ⟪f (σ i) j,y⟫_ℝ) atTop (𝓝 ⟪V j,y⟫_ℝ)) ∧
      Tendsto (fun i => sphereValueL2 n (f (σ i) j).val) atTop (𝓝 (sphereValueL2 n (V j).val)) := by
  let : IsFiniteMeasure (sideMeasure (unitSphere n)) := finite_sideMeasure _
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : IsSeparable (sideMeasure (unitSphere n)) := inferInstance
  let : TopologicalSpace.SeparableSpace (Regularity.Jet (n+2)) := inferInstance
  let : SecondCountableTopology (SphereJet n) := inferInstance
  let : TopologicalSpace.SeparableSpace (sphereMeanZeroSpace n) := inferInstance
  obtain ⟨K,hK,hF⟩ := normal_chain_sphere_rellich n R hR
  exact normal_chain_common_weak_strong_subsequence
    ((sphereValueL2 n).comp (sphereMeanZeroSpace n).subtypeL)
    f R hf (fun _ => K) (fun _ => hK) (fun i j => hF _ (hf i j))

end YauGap.Spectral
