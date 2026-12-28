module

public import YauGap.Definitions
public import YauGap.Geometry.LocalImmersion

@[expose] public section

open scoped ContDiff InnerProductSpace Topology
open Filter Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

theorem inclusionLaplacian_eq_normalTrace (X : E n → E (n + 2)) (u : E n) :
    inclusionLaplacian X u = normalTrace X u := by
  unfold inclusionLaplacian euclideanSecondFundamental
  rw [metricTrace_sub]
  exact congrArg (fun z => contract X u X - z)
    (map_metricTrace (tangentProjection X u).toLinearMap (localGram X u)
      (fun i j => localSecond X u (coordinateVector i) (coordinateVector j))).symm

theorem sphericalMeanCurvature_eq_projected_normalTrace (X : E n → E (n + 2)) (u : E n) :
    sphericalMeanCurvature X u =
      normalTrace X u - ⟪normalTrace X u, X u⟫_ℝ • X u := by
  let L : E (n + 2) →L[ℝ] E (n + 2) := (innerSL ℝ (X u)).smulRight (X u)
  let T (i j : Fin n) := euclideanSecondFundamental X u (coordinateVector i) (coordinateVector j)
  have htrace : L (inclusionLaplacian X u) =
      metricTrace (localGram X u) (fun i j => ⟪T i j, X u⟫_ℝ • X u) := by
    calc
      L (inclusionLaplacian X u) = metricTrace (localGram X u) (fun i j => L (T i j)) :=
        map_metricTrace L.toLinearMap (localGram X u) T
      _ = _ := by
        congr 1
        funext i j
        change ⟪X u, T i j⟫_ℝ • X u = _
        rw [real_inner_comm]
  unfold sphericalMeanCurvature sphericalSecondFundamental
  rw [metricTrace_sub, ← htrace]
  change inclusionLaplacian X u - L (inclusionLaplacian X u) = _
  rw [inclusionLaplacian_eq_normalTrace]
  change normalTrace X u - ⟪X u, normalTrace X u⟫_ℝ • X u = _
  rw [real_inner_comm]

/-- A unit-sphere coordinate provides the positive intrinsic eigenvalue `n`. -/
theorem dimension_mem_positiveSpectrum {M : Set (E (n + 2))}
    (hn : 0 < n) (hM : Hypersurface M) : (n : ℝ) ∈ positiveSpectrum M := by
  rcases hM with ⟨_, hconnected, hsphere, _, hminimal⟩
  obtain ⟨p, hp⟩ := hconnected.nonempty
  let L : E (n + 2) →L[ℝ] ℝ := innerSL ℝ p
  refine ⟨by exact_mod_cast hn, L, ⟨p, hp, ?_⟩, ?_⟩
  · simp [L, innerSL_apply_apply, hsphere p hp]
  intro U X hPatch
  have hPatch' := hPatch
  rcases hPatch with ⟨hU, hsmooth, himm, _, V, _, himage⟩
  refine ⟨L.contDiff.comp_contDiffOn hsmooth, ?_⟩
  intro u hu
  have hd : ContDiffAt ℝ 2 X u := (hsmooth.contDiffAt (hU.mem_nhds hu)).of_le (by simp)
  have hmem : ∀ᶠ y in 𝓝 u, y ∈ U := hU.mem_nhds hu
  have hunit : ∀ᶠ y in 𝓝 u, ‖X y‖ = 1 :=
    hmem.mono fun y hy => by
      have hx : X y ∈ X '' U := ⟨y, hy, rfl⟩
      rw [himage] at hx
      exact hsphere (X y) hx.1
  have hcurvature : sphericalMeanCurvature X u = 0 := by
    rw [sphericalMeanCurvature_eq_projected_normalTrace]
    exact hminimal U X hPatch' u hu
  have hlap := localLaplacian_comp_linear hd L
  rw [(sphericalMeanCurvature_eq_zero_iff hd hunit (himm u hu)).mp hcurvature, map_smul] at hlap
  refine ⟨tangentCoordinate X u (contract X u X), fderiv_tangentCoordinate X u _, ?_⟩
  change -(localLaplacian X (L ∘ X) u) = (n : ℝ) * L (X u)
  rw [hlap]
  simp [smul_eq_mul]

theorem least_positiveSpectrum_le_dimension {M : Set (E (n + 2))} {a : ℝ}
    (hn : 0 < n) (hM : Hypersurface M) (ha : IsLeast (positiveSpectrum M) a) : a ≤ (n : ℝ) :=
  ha.2 (dimension_mem_positiveSpectrum hn hM)

end

end YauGap.Geometry
