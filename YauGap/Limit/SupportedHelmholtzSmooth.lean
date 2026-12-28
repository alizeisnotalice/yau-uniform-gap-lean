module
public import YauGap.Harmonic.BoundarySmooth
public import YauGap.Limit.SupportedHelmholtzSobolev

@[expose] public noncomputable section
open scoped BigOperators ContDiff Distributions MeasureTheory Topology Matrix
open Filter Function MeasureTheory Set TopologicalSpace Metric
namespace YauGap.Limit
open Geometry Green Regularity Extension Harmonic
variable {n:ℕ}
private theorem convex_halfBall (i : Fin (n+1)) (b : Bool) (c : E (n+1)) (r : ℝ) :
    Convex ℝ (halfBall i b c r) := by
  rw [halfBall]
  apply (convex_closedBall _ _).inter
  change Convex ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' ray b)
  apply Convex.linear_preimage (f := (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap)
  cases b
  · exact convex_Iic _
  · exact convex_Ici _

private theorem interior_halfBall_nonempty {i : Fin (n+1)} {b : Bool} {c : E (n+1)}
    {r : ℝ} (hc : c i = 0) (hr : 0 < r) :
    (interior (halfBall i b c r)).Nonempty := by
  let d : ℝ := if b then r/2 else -(r/2)
  let x := c + d • coordinateVector i
  have hnorm : ‖coordinateVector i‖ = 1 := by
    unfold coordinateVector
    exact (EuclideanSpace.basisFun _ _).norm_eq_one i
  have hx : x ∈ ball c r := by
    rw [mem_ball, dist_eq_norm, show x-c = d • coordinateVector i by dsimp [x]; abel,
      norm_smul, hnorm, mul_one, Real.norm_eq_abs]
    cases b <;> simp [d, abs_of_nonneg (by positivity : 0 ≤ r/2)] <;> linarith
  have hx' : x i = d := by simp [x, hc, coordinateVector, EuclideanSpace.basisFun_apply]
  refine ⟨x, mem_interior_halfBall.mpr ⟨interior_maximal ball_subset_closedBall isOpen_ball hx, ?_⟩⟩
  rw [hx']
  cases b <;> simp [d, ray, interior_Ici, interior_Iic] <;> linarith

variable {M : Set (E ((n+1)+2))} {U : Set (E (n+1))}
    {X : E (n+1) → E ((n+1)+2)} {i : Fin (n+1)} {b : Bool} {c : E (n+1)} {r : ℝ}

/-- A strong Dirichlet jet limit with tangential motion has a smooth representative up
to the boundary of a smaller half-ball. -/
theorem exists_smooth_ae_weakHelmholtz_halfBall (hX : Patch M U X) (hc : c i = 0)
    (hr : 0 < r) (hU : closedBall c r ⊆ U) {s : ℕ → E (n+1) → ℝ}
    (hs : ∀ j x, x ∈ halfBall i b c r → ContDiffAt ℝ ∞ (s j) x)
    {p : E n → JetSpace (halfBall i b c r)} (hp : TangentialMotion i b c r p)
    (hlim : Tendsto (fun j => jetL2 (halfBall i b c r) (s j)) atTop (𝓝 (p 0)))
     {lam:ℝ} (hweak : ∀ z : variations (halfBall i b c r), helmholtz (halfBall i b c r) X lam (p 0) z.val = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < r/4 ∧ ∃ u : E (n+1) → ℝ,
      ContDiffOn ℝ ∞ u (halfBall i b c ρ) ∧
      (fun x => valueSlot (jetRep (p 0) x)) =ᵐ[volume.restrict (interior (halfBall i b c ρ))] u := by
  let K₀ := halfBall i b c r
  let W := boundarySobolevRegion i b c r
  let ρ := r/8
  have hρ : 0 < ρ := by positivity
  let K := halfBall i b c ρ
  let f : E (n+1) → ℝ := fun x => valueSlot (jetRep (p 0) x)
  let T : ScalarDistribution W := jetDistribution valueSlot (p 0)
  have hT : T = Distribution.ofFun W f volume ⊤ := rfl
  have hcl : IsCompact (closure (W : Set (E (n+1)))) :=
    (isCompact_closedBall c (r/4)).closure_of_subset (inter_subset_left.trans ball_subset_closedBall)
  have hKW : interior K ⊆ W := by
    intro x hx
    refine ⟨closedBall_subset_ball (by dsimp [ρ]; linarith) (halfBall_subset i b c ρ (interior_subset hx)), ?_⟩
    apply interior_mono (s := K) _ hx
    exact inter_subset_inter_left _ (closedBall_subset_closedBall (by dsimp [ρ]; linarith))
  have hV (j : Fin (n+1)) (hj : j ≠ i) : coordinateVector j ∈ range (coordinateFaceLinear i) := by
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    exact ⟨coordinateVector l, coordinateFaceLinear_coordinateVector i l⟩
  have hn := normalL2_weakHelmholtz_halfBall hX hr hU hs hp hlim hweak
  obtain ⟨g,hg,hG⟩ := bounded_coordinate_sobolev_representatives hcl T
    (distributionL2_coordinateDistribution i hV T hn)
  have hLp : MemLp f 2 (volume : Measure (E (n+1))) :=
    valueSlot.comp_memLp' (memLp_jetRep (compact_halfBall i b c r).measurableSet (p 0))
  let : IsFiniteMeasure ((volume : Measure (E (n+1))).restrict K₀) :=
    isFiniteMeasure_restrict.mpr (compact_halfBall i b c r).measure_lt_top.ne
  have hLpK : MemLp f 2 (volume.restrict K₀) := hLp.mono_measure Measure.restrict_le_self
  have hfiK : IntegrableOn f K₀ volume := hLpK.integrable (by norm_num)
  have hfi : Integrable f :=
    hfiK.integrable_of_forall_notMem_eq_zero (fun x hx => by
      change x ∉ halfBall i b c r at hx
      simp [f, jetRep, hx])
  obtain ⟨u,hu,hae⟩ := convex_smooth_of_coordinate_sobolev (compact_halfBall i b c ρ)
    (convex_halfBall i b c ρ) (interior_halfBall_nonempty hc hρ) hKW hfi hg (hT ▸ hG)
  exact ⟨ρ,hρ,by dsimp [ρ]; linarith,u,hu,hae.filter_mono (ae_mono (Measure.restrict_mono interior_subset le_rfl))⟩

end YauGap.Limit
