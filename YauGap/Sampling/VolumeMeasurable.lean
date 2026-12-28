module

public import YauGap.Sampling.DensityRadius
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Sequences

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Closed-ball thresholds form a closed set in center-radius space.
Boundary mass is preserved by taking the radius limit from above. -/
theorem isClosed_closedBall_threshold [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (n : ℕ) (σ : ℝ) :
    IsClosed {p : X × ℝ | ENNReal.ofReal (σ * p.2 ^ (n - 1)) ≤ μ (closedBall p.1 p.2)} := by
  apply IsSeqClosed.isClosed
  intro p q hp hlim
  change ENNReal.ofReal (σ * q.2 ^ (n - 1)) ≤ μ (closedBall q.1 q.2)
  have hfst : Tendsto (fun i => (p i).1) atTop (𝓝 q.1) :=
    (continuous_fst.tendsto q).comp hlim
  have hsnd : Tendsto (fun i => (p i).2) atTop (𝓝 q.2) :=
    (continuous_snd.tendsto q).comp hlim
  have hdelta : Tendsto (fun i => (p i).2 + dist (p i).1 q.1) atTop (𝓝 q.2) := by
    have hdist : Tendsto (fun i => dist (p i).1 q.1) atTop (𝓝 (0 : ℝ)) := by
      exact tendsto_iff_dist_tendsto_zero.1 hfst
    simpa using hsnd.add hdist
  have hthreshold : Tendsto (fun i => ENNReal.ofReal (σ * (p i).2 ^ (n - 1)))
      atTop (𝓝 (ENNReal.ofReal (σ * q.2 ^ (n - 1)))) := by
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (hsnd.pow (n - 1)))
  have habove (R : ℝ) (hR : q.2 < R) :
      ENNReal.ofReal (σ * q.2 ^ (n - 1)) ≤ μ (closedBall q.1 R) := by
    apply le_of_tendsto hthreshold
    filter_upwards [hdelta (gt_mem_nhds hR)] with i hi
    exact (hp i).trans (measure_mono (closedBall_subset_closedBall' (le_of_lt hi)))
  apply ge_of_tendsto (tendsto_measure_closedBall_from_above μ q.1 q.2)
  have hevent : ∀ᶠ R in 𝓝[Ioi q.2] q.2, R ∈ Ioi q.2 := self_mem_nhdsWithin
  exact hevent.mono fun R hR => habove R hR

/-- On a fixed configuration with a positive lower radius bound, the
sublevel sets of the density radius are closed. Compactness in the radius
variable permits projection of the closed threshold relation. -/
theorem isClosed_densityRadius_sublevel [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (n : ℕ) {σ d₀ a : ℝ}
    (hσ : 0 ≤ σ) (hd₀ : 0 ≤ d₀) (ha : 0 < a)
    (hlower : ∀ x, a ≤ densityRadius μ n σ d₀ x) (t : ℝ) :
    IsClosed {x | densityRadius μ n σ d₀ x ≤ t} := by
  by_cases hcap : d₀ ≤ t
  · have hset : {x | densityRadius μ n σ d₀ x ≤ t} = (univ : Set X) := by
      ext x
      exact ⟨fun _ => mem_univ x, fun _ => (densityRadius_le_cap μ n σ d₀ x hd₀).trans hcap⟩
    rw [hset]
    exact isClosed_univ
  · have ht : t < d₀ := lt_of_not_ge hcap
    let K := Icc a t
    let G : Set (X × ℝ) := {p |
      ENNReal.ofReal (σ * p.2 ^ (n - 1)) ≤ μ (closedBall p.1 p.2)}
    let lift : X × K → X × ℝ := fun p => (p.1, p.2.val)
    have : CompactSpace K := by dsimp [K]; infer_instance
    have hlift : Continuous lift :=
      continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
    have hclosed : IsClosed (lift ⁻¹' G) :=
      (isClosed_closedBall_threshold μ n σ).preimage hlift
    have hproj : IsClosed (Prod.fst '' (lift ⁻¹' G)) :=
      isClosedMap_fst_of_compactSpace _ hclosed
    convert hproj using 1
    ext x
    constructor
    · intro hx
      have hcritical := densityRadius_critical_of_lt_cap hσ hd₀ (ha.trans_le (hlower x))
        (lt_of_le_of_lt hx ht)
      exact ⟨(x, ⟨densityRadius μ n σ d₀ x, hlower x, hx⟩), hcritical.2, rfl⟩
    · rintro ⟨⟨y, r⟩, hr, rfl⟩
      exact (densityRadius_le_of_critical hd₀ ⟨ha.trans_le r.property.1, hr⟩).trans
        r.property.2

theorem measurable_densityRadius_for_volume [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (n : ℕ) {σ d₀ a : ℝ}
    (hσ : 0 ≤ σ) (hd₀ : 0 ≤ d₀) (ha : 0 < a)
    (hlower : ∀ x, a ≤ densityRadius μ n σ d₀ x) :
    Measurable (densityRadius μ n σ d₀) :=
  measurable_of_Iic (fun t =>
    (isClosed_densityRadius_sublevel μ n hσ hd₀ ha hlower t).measurableSet)

theorem measurable_real_closedBall_mass [SecondCountableTopology X] [BorelSpace X]
    (μ : Measure X) [SFinite μ] (r : ℝ) :
    Measurable (fun x => μ.real (closedBall x r)) := by
  let B : Set (X × X) := {p | dist p.2 p.1 ≤ r}
  have hB : MeasurableSet B := measurableSet_le (measurable_snd.dist measurable_fst)
    measurable_const
  have hm : Measurable (fun x => μ (Prod.mk x ⁻¹' B)) :=
    measurable_measure_prodMk_left hB
  exact hm.ennreal_toReal

/-- Measurable class for the first shell at which the next-shell upper
bound holds. The radii will be instantiated by the shell trajectory. -/
def firstVolumeShellCell (μ : Measure X) (radius : ℕ → ℝ) (m : ℝ) (k : ℕ) : Set X :=
  {x | μ.real (closedBall x (radius (k + 1))) ≤ (2 : ℝ) ^ (k + 1) * m ∧
    ∀ j < k, (2 : ℝ) ^ (j + 1) * m < μ.real (closedBall x (radius (j + 1)))}

theorem measurableSet_firstVolumeShellCell [SecondCountableTopology X] [BorelSpace X]
    (μ : Measure X) [SFinite μ] (radius : ℕ → ℝ) (m : ℝ) (k : ℕ) :
    MeasurableSet (firstVolumeShellCell μ radius m k) := by
  let next : Set X :=
    {x | μ.real (closedBall x (radius (k + 1))) ≤ (2 : ℝ) ^ (k + 1) * m}
  let prev (j : Fin k) : Set X :=
    {x | (2 : ℝ) ^ (j.val + 1) * m < μ.real (closedBall x (radius (j.val + 1)))}
  have hcell : firstVolumeShellCell μ radius m k = next ∩ ⋂ j : Fin k, prev j := by
    ext x
    simp only [firstVolumeShellCell, next, prev, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact and_congr_right (fun _ =>
      ⟨fun h j => h j.val j.isLt, fun h j hj => h ⟨j, hj⟩⟩)
  rw [hcell]
  exact (measurableSet_le (measurable_real_closedBall_mass μ (radius (k + 1)))
    measurable_const).inter
      (MeasurableSet.iInter (fun j =>
        measurableSet_lt measurable_const (measurable_real_closedBall_mass μ (radius (j.val + 1)))))

theorem firstVolumeShellCell_pairwiseDisjoint (μ : Measure X) (radius : ℕ → ℝ) (m : ℝ) :
    Pairwise (fun j k => Disjoint (firstVolumeShellCell μ radius m j)
      (firstVolumeShellCell μ radius m k)) := by
  have h (j k : ℕ) (hjk : j < k) :
      Disjoint (firstVolumeShellCell μ radius m j) (firstVolumeShellCell μ radius m k) := by
    exact Set.disjoint_left.2 (fun _ hj hk => (hk.2 j hjk).not_ge hj.1)
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact h j k hlt
  · exact (h k j hgt).symm

end YauGap.Sampling
