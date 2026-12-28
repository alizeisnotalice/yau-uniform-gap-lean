module

public import YauGap.Harmonic.BoundarySobolev
public import YauGap.Harmonic.MollifiedJetLimit

/-! # Smooth representatives up to the flat face of a half-ball -/

@[expose] public noncomputable section

open scoped ContDiff Distributions MeasureTheory Topology
open Filter Function MeasureTheory Set TopologicalSpace Metric

namespace YauGap.Harmonic

open Geometry Regularity Extension

variable {n : ℕ} {W : Opens (E n)} {K : Set (E n)}

theorem convex_smooth_of_coordinate_sobolev (hK : IsCompact K) (hconv : Convex ℝ K)
    (hinter : (interior K).Nonempty) (hW : interior K ⊆ W)
    {f : E n → ℝ} (hf : Integrable f) {g : (k : ℕ) → (Fin k → Fin n) → E n → ℝ}
    (hg : ∀ k α, Integrable (g k α))
    (h : ∀ k α, coordinateDistribution (Distribution.ofFun W f volume ⊤) k α =
      Distribution.ofFun W (g k α) volume ⊤) :
    ∃ u, ContDiffOn ℝ ∞ u K ∧ f =ᵐ[volume.restrict K] u := by
  obtain ⟨y,hy⟩ := hinter
  obtain ⟨d,hd,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hy)
  obtain ⟨C,hC⟩ := (hK.image continuous_norm).bddAbove
  let D := 2 * max C 0
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hdiam (x : E n) (hx : x ∈ K) (z : E n) (hz : z ∈ K) : ‖x-z‖ ≤ D :=
    (norm_sub_le _ _).trans (by
      dsimp [D]
      rw [two_mul]
      exact add_le_add ((hC ⟨x,hx,rfl⟩).trans (le_max_left _ _))
        ((hC ⟨z,hz,rfl⟩).trans (le_max_left _ _)))
  have hvol : 0 < volume.real K :=
    ENNReal.toReal_pos ((isOpen_interior.measure_pos (volume : Measure (E n)) ⟨y,hy⟩).trans_le
      (measure_mono interior_subset)).ne' hK.measure_lt_top.ne
  let δ (j : ℕ) : ℝ := 1 / ((j:ℝ)+2)
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hδ2 (j : ℕ) : δ j ≤ 1/2 := by
    change 1 / ((j:ℝ)+2) ≤ 1/2
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have hnat : Tendsto (fun j : ℕ => j+1) atTop atTop := tendsto_add_atTop_nat 1
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hnat
    apply h.congr
    intro j
    simp [δ, Function.comp_def, Nat.cast_add, add_assoc]
    norm_num
  let a (j : ℕ) := 1-δ j
  let b (j : ℕ) := δ j • y
  let ρ (j : ℕ) : ContDiffBump (0 : E n) :=
    ⟨δ j*d/4, δ j*d/2, by positivity, by linarith [mul_pos (hδ j) hd]⟩
  have hroom (j : ℕ) (x : E n) (hx : x ∈ K) :
      ∃ R > (ρ j).rOut, closedBall (a j • x+b j) R ⊆ W := by
    refine ⟨δ j*d, by change δ j*d/2 < _; linarith [mul_pos (hδ j) hd], ?_⟩
    intro z hz
    let v := y + (δ j)⁻¹ • (z - (a j • x+b j))
    have hv : v ∈ interior K := by
      apply hball
      rw [mem_closedBall, dist_eq_norm, show v - y = (δ j)⁻¹ • (z-(a j • x+b j)) by
        dsimp [v]; abel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hz' := mem_closedBall.mp hz
      rw [dist_eq_norm] at hz'
      refine (mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ (δ j)⁻¹)).trans ?_
      rw [← mul_assoc, inv_mul_cancel₀ (hδ j).ne', one_mul]
    have hz' : z = a j • x + δ j • v := by
      dsimp [v, b]
      rw [smul_add, smul_smul, mul_inv_cancel₀ (hδ j).ne', one_smul]
      abel
    rw [hz']
    exact hW (hconv.combo_self_interior_mem_interior hx hv (by dsimp [a]; linarith [hδ2 j])
      (hδ j) (sub_add_cancel _ _))
  exact convex_smooth_of_coordinate_sobolev_mollifiers hK hconv hvol ⟨y,hy⟩ hD hdiam hf hg h ρ a b
    (by simpa [a] using tendsto_const_nhds.sub hδ0) (by simpa [b] using hδ0.smul_const y)
    (fun j => by dsimp [a]; linarith [hδ2 j]) (fun j => by dsimp [a]; linarith [hδ j])
    (by simpa [ρ] using (hδ0.mul_const d).div_const 2) hroom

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
theorem exists_smooth_ae_weakDirichlet_halfBall (hX : Patch M U X) (hc : c i = 0)
    (hr : 0 < r) (hU : closedBall c r ⊆ U) {s : ℕ → E (n+1) → ℝ}
    (hs : ∀ j x, x ∈ halfBall i b c r → ContDiffAt ℝ ∞ (s j) x)
    {p : E n → JetSpace (halfBall i b c r)} (hp : TangentialMotion i b c r p)
    (hlim : Tendsto (fun j => jetL2 (halfBall i b c r) (s j)) atTop (𝓝 (p 0)))
    (hweak : ∀ z : variations (halfBall i b c r), helmholtz (halfBall i b c r) X 0 (p 0) z.val = 0) :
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
  have hn := normalL2_weakDirichlet_halfBall hX hr hU hs hp hlim hweak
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

end YauGap.Harmonic
