module

public import YauGap.Harmonic.NormalBootstrap
public import YauGap.Harmonic.BoundaryMollifier
public import YauGap.Geometry.ReillyFaceGeometry

/-! # Coordinate control of Fréchet derivatives of interior mollifications -/

@[expose] public noncomputable section

open scoped BigOperators ContDiff Distributions MeasureTheory Topology
open Filter Function MeasureTheory Set Metric TopologicalSpace

namespace YauGap.Harmonic

open Geometry

variable {n : ℕ} {W : Opens (E n)}

def coordinateDistribution (T : ScalarDistribution W) : (k : ℕ) → (Fin k → Fin n) → ScalarDistribution W
  | 0, _ => T
  | k+1, α => distributionDerivative (coordinateVector (α 0)) (coordinateDistribution T k (Fin.tail α))

/-- Square-integrability in all normal orders gives every coordinate derivative in L². -/
theorem distributionL2_coordinateDistribution {μ : Measure (E n)} [IsLocallyFiniteMeasure μ]
    {V : Set (E n)} (i : Fin n) (hV : ∀ j ≠ i, coordinateVector j ∈ V) (T : ScalarDistribution W)
    (h : ∀ k, NormalL2 μ V (coordinateVector i) k T) (k : ℕ) (α : Fin k → Fin n) :
    DistributionL2 μ (coordinateDistribution T k α) := by
  have h' : ∀ k (α : Fin k → Fin n) j,
      NormalL2 μ V (coordinateVector i) j (coordinateDistribution T k α) := by
    intro k
    induction k with
    | zero => exact fun _ j => h j
    | succ k ih =>
      intro α j
      change NormalL2 μ V (coordinateVector i) j
        (distributionDerivative (coordinateVector (α 0)) (coordinateDistribution T k (Fin.tail α)))
      by_cases hα : α 0 = i
      · rw [hα]
        exact (ih (Fin.tail α) (j+1)).2
      · exact (ih (Fin.tail α) j).derivative (hV _ hα)
  exact (h' k α 0) [] (by simp)

theorem bounded_coordinate_sobolev_representatives (hW : IsCompact (closure (W : Set (E n))))
    (T : ScalarDistribution W) (h : ∀ k (α : Fin k → Fin n),
      DistributionL2 volume (coordinateDistribution T k α)) :
    ∃ g : (k : ℕ) → (Fin k → Fin n) → E n → ℝ,
      (∀ k α, Integrable (g k α)) ∧ ∀ k α,
        coordinateDistribution T k α = Distribution.ofFun W (g k α) volume ⊤ := by
  have he : ∀ k (α : Fin k → Fin n), ∃ f : E n → ℝ,
      MemLp f 2 (volume.restrict W) ∧ coordinateDistribution T k α = Distribution.ofFun W f volume ⊤ :=
    fun k α => h k α
  choose f hf using he
  let g (k : ℕ) (α : Fin k → Fin n) := (W : Set (E n)).indicator (f k α)
  refine ⟨g, fun k α => ?_, fun k α => ?_⟩
  · let : IsFiniteMeasure ((volume : Measure (E n)).restrict W) :=
      isFiniteMeasure_restrict.mpr (measure_ne_top_of_subset subset_closure hW.measure_lt_top.ne)
    have hI : IntegrableOn (f k α) W volume := (hf k α).1.integrable (by norm_num)
    exact hI.integrable_indicator W.isOpen.measurableSet
  · rw [(hf k α).2]
    apply Distribution.ofFun_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (E n))) W.isOpen.measurableSet] with x hx
    exact (indicator_of_mem hx _).symm

private def mollifierRegion (W : Opens (E n)) (r : ℝ) : Set (E n) :=
  {x | ∃ R > r, closedBall x R ⊆ W}

private theorem isOpen_mollifierRegion (W : Opens (E n)) (r : ℝ) :
    IsOpen (mollifierRegion W r) := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  obtain ⟨R,hR,hW⟩ := hx
  refine ⟨(R-r)/2, by positivity, fun y hy => ⟨(R+r)/2, by linarith, ?_⟩⟩
  intro z hz
  apply hW
  exact (dist_triangle z y x).trans (by linarith [mem_closedBall.mp hz, mem_ball.mp hy])

theorem iteratedFDeriv_mollify_coordinate {g : (k : ℕ) → (Fin k → Fin n) → E n → ℝ}
    (hg : ∀ k α, Integrable (g k α)) {f : E n → ℝ} (hf : Integrable f)
    (h : ∀ k α, coordinateDistribution (Distribution.ofFun W f volume ⊤) k α =
      Distribution.ofFun W (g k α) volume ⊤)
    (ρ : ContDiffBump (0 : E n)) (k : ℕ) (α : Fin k → Fin n)
    {x : E n} {R : ℝ} (hr : ρ.rOut < R) (hx : closedBall x R ⊆ W) :
    iteratedFDeriv ℝ k (mollify (ρ.normed volume) f) x (fun j => coordinateVector (α j)) =
      mollify (ρ.normed volume) (g k α) x := by
  let B := ρ.normed (volume : Measure (E n))
  let F := mollify B f
  have hF : ContDiff ℝ ∞ F := contDiff_mollify ρ.contDiff_normed ρ.hasCompactSupport_normed hf.locallyIntegrable
  have hmain : ∀ k (α : Fin k → Fin n) x, x ∈ mollifierRegion W ρ.rOut →
      iteratedFDeriv ℝ k F x (fun j => coordinateVector (α j)) = mollify B (g k α) x := by
    intro k
    induction k with
    | zero =>
      intro α x hx
      rw [iteratedFDeriv_zero_apply]
      obtain ⟨R,hR,hball⟩ := hx
      let φ : 𝓓(W, ℝ) := ⟨fun y => B (x-y),
        (ρ.contDiff_normed.comp (contDiff_const.sub contDiff_id)),
        ρ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x),
        by
          change tsupport (B ∘ Homeomorph.subLeft x) ⊆ W
          rw [tsupport_comp_eq_preimage, show tsupport B = closedBall 0 ρ.rOut from ρ.tsupport_normed_eq]
          intro y hy
          apply hball (closedBall_subset_closedBall hR.le _)
          simpa [mem_preimage, dist_eq_norm, norm_sub_rev] using hy⟩
      have he := DFunLike.congr_fun (h 0 α) φ
      change Distribution.ofFun W f volume ⊤ φ = Distribution.ofFun W (g 0 α) volume ⊤ φ at he
      rw [Distribution.ofFun_apply (hf.locallyIntegrable.locallyIntegrableOn W),
        Distribution.ofFun_apply ((hg 0 α).locallyIntegrable.locallyIntegrableOn W)] at he
      change (∫ y, f y * B (x-y)) = ∫ y, g 0 α y * B (x-y)
      change (∫ y, B (x-y) • f y) = ∫ y, B (x-y) • g 0 α y at he
      simpa only [smul_eq_mul, mul_comm (f _), mul_comm (g 0 α _)] using he
    | succ k ih =>
      intro α x hx
      rw [DifferentiableAt.iteratedFDeriv_succ_apply_left' ((hF.contDiffAt).differentiableAt_iteratedFDeriv (by simp))]
      have he := (isOpen_mollifierRegion W ρ.rOut).eventually_mem hx |>.mono
        (fun y hy => ih (Fin.tail α) y hy)
      change (fun y => iteratedFDeriv ℝ k F y (fun j => coordinateVector (Fin.tail α j))) =ᶠ[𝓝 x]
        mollify B (g k (Fin.tail α)) at he
      have hE := he.fderiv_eq (𝕜 := ℝ)
      change fderiv ℝ (fun y => iteratedFDeriv ℝ k F y (fun j => coordinateVector (Fin.tail α j))) x
        (coordinateVector (α 0)) = _
      rw [hE]
      obtain ⟨R,hR,hball⟩ := hx
      have hd := h (k+1) α
      change distributionDerivative (coordinateVector (α 0))
        (coordinateDistribution (Distribution.ofFun W f volume ⊤) k (Fin.tail α)) =
          Distribution.ofFun W (g (k+1) α) volume ⊤ at hd
      rw [h k (Fin.tail α)] at hd
      exact directionalDerivative_mollify_bump ρ (hg k (Fin.tail α)).locallyIntegrable
        (hg (k+1) α).locallyIntegrable (coordinateVector (α 0)) x
        ((closedBall_subset_closedBall hR.le).trans hball) hd
  exact hmain k α x ⟨R,hr,hx⟩

theorem norm_multilinear_le_coordinate_sum {k : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k => E n) ℝ) :
    ‖L‖ ≤ ∑ α : Fin k → Fin n, ‖L (fun j => coordinateVector (α j))‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro v
  have hsum (j : Fin k) : v j = ∑ i : Fin n, (v j i) • coordinateVector i := by
    simpa [coordinateVector, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (ι := Fin n) (𝕜 := ℝ)).toBasis.sum_repr (v j)).symm
  have h := L.toMultilinearMap.map_sum (fun j i => (v j i) • coordinateVector i)
  simp_rw [← hsum] at h
  change L v = ∑ α : Fin k → Fin n, L (fun j => (v j (α j)) • coordinateVector (α j)) at h
  rw [h, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [L.map_smul_univ, norm_smul, norm_prod, mul_comm]
  have hprod : (∏ j : Fin k, ‖v j (α j)‖) ≤ ∏ j : Fin k, ‖v j‖ :=
    Finset.prod_le_prod₀ (fun j _ => norm_nonneg (v j (α j)))
      (fun j _ => PiLp.norm_apply_le (v j) (α j))
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

end YauGap.Harmonic
