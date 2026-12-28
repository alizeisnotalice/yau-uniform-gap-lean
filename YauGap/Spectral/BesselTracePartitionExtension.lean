module

public import YauGap.Spectral.BesselTraceAtlasSum

@[expose] public section

open Function MeasureTheory Metric Set
open scoped ContDiff

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The normalized spherical partition extends smoothly to the entire
ambient space, with the same compact supports as its numerator
bumps and with weights bounded between zero and one. -/
theorem bessel_trace_atlas_weight_extension (s : Finset (BesselTraceSphere E))
    (hCover : (univ : Set (BesselTraceSphere E)) ⊆ ⋃ x ∈ s, ball x (1/4)) (j : s) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧
      ∀ y : BesselTraceSphere E, f (y : E) = besselTraceAtlasWeight s j y := by
  classical
  let N : E → ℝ := besselTraceAtlasBump j.val
  let D (y : E) := ∑ i : s, besselTraceAtlasBump i.val y
  have hN : ContDiff ℝ ∞ N := (besselTraceAtlasBump j.val).contDiff
  have hD : ContDiff ℝ ∞ D := ContDiff.sum (fun i _ => (besselTraceAtlasBump i.val).contDiff)
  have hDom (y : E) : N y ≤ D y :=
    Finset.single_le_sum (f := fun i : s => besselTraceAtlasBump i.val y)
      (fun i _ => (besselTraceAtlasBump i.val).nonneg) (Finset.mem_univ j)
  have hD₀ (y : E) : 0 ≤ D y := (besselTraceAtlasBump j.val).nonneg.trans (hDom y)
  have hPos (y : BesselTraceSphere E) : 0 < D (y : E) := by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp (hCover (mem_univ y))
    let i : s := ⟨x, hx⟩
    have hp : 0 < besselTraceAtlasBump i.val (y : E) :=
      (besselTraceAtlasBump i.val).pos_of_mem_ball hy
    exact hp.trans_le (Finset.single_le_sum (f := fun k : s => besselTraceAtlasBump k.val (y : E))
      (fun k _ => (besselTraceAtlasBump k.val).nonneg) (Finset.mem_univ i))
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    ⟨(j.val : E), j.val.property⟩ hD.continuous.continuousOn
  let d := D y₀
  have hd : 0 < d := hPos ⟨y₀, hy₀⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨d/4, d/2, by linarith, by linarith⟩
  let D' (y : E) := D y + χ (D y)
  have hD' (y : E) : 0 < D' y := by
    rcases (hD₀ y).eq_or_lt with h | h
    · have hχ : χ 0 = 1 := χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)
      change 0 < D y + χ (D y)
      rw [← h, zero_add, hχ]
      exact zero_lt_one
    · exact h.trans_le (le_add_of_nonneg_right χ.nonneg)
  let f (y : E) := N y / D' y
  refine ⟨f, hN.div (hD.add (χ.contDiff.comp hD)) (fun y => (hD' y).ne'), ?_, ?_, ?_⟩
  · apply (besselTraceAtlasBump j.val).hasCompactSupport.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro y hy
    by_contra h
    apply hy
    change N y / D' y = 0
    have hz : N y = 0 := notMem_support.mp h
    rw [hz, zero_div]
  · exact fun y => ⟨div_nonneg (besselTraceAtlasBump j.val).nonneg (hD' y).le,
      (div_le_one (hD' y)).mpr ((hDom y).trans (le_add_of_nonneg_right χ.nonneg))⟩
  · intro y
    have h : d ≤ D (y : E) := hmin y.property
    have hχ : χ (D (y : E)) = 0 := χ.zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_of_nonneg (hD₀ _)]
      change d/2 ≤ D (y : E)
      linarith)
    dsimp only [f, D']
    rw [hχ, add_zero]
    rfl

end YauGap.Spectral
