module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public noncomputable section

open scoped BoundedContinuousFunction NNReal Topology
open Filter Function MeasureTheory Metric Set

namespace YauGap.Limit

section CompactDomain

variable {X F : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace F] [ProperSpace F]

/-- A uniformly Lipschitz sequence with values in a fixed ball has a uniformly
convergent subsequence. Its limit satisfies the same Lipschitz bound. -/
theorem exists_uniform_subseq_lipschitz (w : ℕ → X → F) {L : ℝ≥0}
    (hL : ∀ i, LipschitzWith L (w i)) {y₀ : F} {R : ℝ}
    (hR : ∀ i x, dist (w i x) y₀ ≤ R) :
    ∃ v : X → F, ∃ s : ℕ → ℕ, StrictMono s ∧ LipschitzWith L v ∧
      TendstoUniformly (fun i => w (s i)) v atTop := by
  let Fᵢ (i : ℕ) : X →ᵇ F :=
    BoundedContinuousFunction.mkOfCompact ⟨w i, (hL i).continuous⟩
  let S := range Fᵢ
  have hEqui : Equicontinuous ((↑) : S → X → F) := by
    intro x
    rw [Metric.equicontinuousAt_iff_pair]
    intro ε hε
    let δ := ε / (2 * ((L : ℝ) + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    refine ⟨ball x δ, ball_mem_nhds x hδ, fun y hy z hz g => ?_⟩
    obtain ⟨i, hi⟩ := g.property
    change dist (g.val y) (g.val z) < ε
    rw [← hi]
    have hsub : dist y z < 2 * δ := by
      have hy' := mem_ball.mp hy
      have hz' := mem_ball.mp hz
      have h := dist_triangle_right y z x
      linarith
    have he : (L : ℝ) * (2 * δ) < ε := by
      have h := mul_lt_mul_of_pos_right (lt_add_one (L : ℝ)) (mul_pos two_pos hδ)
      have heq : ((L : ℝ) + 1) * (2 * δ) = ε := by
        dsimp only [δ]
        field_simp <;> ring
      exact h.trans_eq heq
    exact ((hL i).dist_le_mul y z |>.trans (mul_le_mul_of_nonneg_left hsub.le L.coe_nonneg)).trans_lt he
  have hRange (g : X →ᵇ F) (x : X) (hg : g ∈ S) : g x ∈ closedBall y₀ R := by
    obtain ⟨i, hi⟩ := hg
    rw [← hi]
    exact hR i x
  have hCompact : IsCompact (closure S) := BoundedContinuousFunction.arzela_ascoli
    (closedBall y₀ R) (isCompact_closedBall _ _) S hRange hEqui
  obtain ⟨g, _, s, hs, ht⟩ := hCompact.tendsto_subseq (fun i => subset_closure (mem_range_self i))
  have hu : TendstoUniformly (fun i => (Fᵢ (s i) : X → F)) (g : X → F) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht
  refine ⟨g, s, hs, LipschitzWith.of_dist_le_mul fun x y => ?_, hu⟩
  have hxy := (hu.tendsto_at x).dist (hu.tendsto_at y)
  exact le_of_tendsto hxy (Eventually.of_forall fun i => (hL (s i)).dist_le_mul x y)

end CompactDomain

section CompactWindow

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F]

/-- Compact-window version with a Borel extension of the limiting function to the
ambient space. -/
theorem exists_uniformOn_subseq_lipschitz {K : Set X} (hK : IsCompact K)
    (w : ℕ → X → F) {L : ℝ≥0} (hL : ∀ i, LipschitzOnWith L (w i) K)
    {y₀ : F} {R : ℝ} (hR : ∀ i x, x ∈ K → dist (w i x) y₀ ≤ R) :
    ∃ v : X → F, ∃ s : ℕ → ℕ, StrictMono s ∧ Measurable v ∧
      LipschitzOnWith L v K ∧ TendstoUniformlyOn (fun i => w (s i)) v atTop K := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g (i : ℕ) (x : K) := w i x.val
  have hLip i : LipschitzWith L (g i) :=
    LipschitzWith.of_dist_le_mul fun x y => (hL i).dist_le_mul _ x.property _ y.property
  obtain ⟨v₀, s, hs, huv, hConv⟩ := exists_uniform_subseq_lipschitz g hLip (fun i x => hR i x.val x.property)
  let v (x : X) := if hx : x ∈ K then v₀ ⟨x, hx⟩ else y₀
  have hv (x : K) : v x.val = v₀ x := dite_eq_left x.property
  have hLipV : LipschitzOnWith L v K := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [hv ⟨x, hx⟩, hv ⟨y, hy⟩]
    exact huv.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  have hMeas : Measurable v := by
    have he : K.piecewise v (fun _ => y₀) = v := by
      funext x
      by_cases hx : x ∈ K <;> simp [v, hx]
    rw [← he]
    exact hLipV.continuousOn.measurable_piecewise continuousOn_const hK.measurableSet
  refine ⟨v, s, hs, hMeas, hLipV, ?_⟩
  apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
  rw [show v ∘ Subtype.val = v₀ from funext hv]
  exact hConv

end CompactWindow

/-- One subsequence gives the two simultaneous locally Lipschitz limits on the fixed
compact window. -/
theorem exists_uniformOn_subseq_pair_lipschitz
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {K : Set X} (hK : IsCompact K)
    (w V : ℕ → X → ℝ) {L : ℝ≥0}
    (hw : ∀ i, LipschitzOnWith L (w i) K) (hV : ∀ i, LipschitzOnWith L (V i) K)
    {R : ℝ} (hwR : ∀ i x, x ∈ K → ‖w i x‖ ≤ R) (hVR : ∀ i x, x ∈ K → ‖V i x‖ ≤ R) :
    ∃ w₀ V₀ : X → ℝ, ∃ s : ℕ → ℕ, StrictMono s ∧ Measurable w₀ ∧ Measurable V₀ ∧
      LipschitzOnWith L w₀ K ∧ LipschitzOnWith L V₀ K ∧
      TendstoUniformlyOn (fun i => w (s i)) w₀ atTop K ∧
      TendstoUniformlyOn (fun i => V (s i)) V₀ atTop K := by
  let g (i : ℕ) (x : X) : ℝ × ℝ := (w i x, V i x)
  have hLip (i : ℕ) : LipschitzOnWith L (g i) K := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [Prod.dist_eq]
    exact max_le ((hw i).dist_le_mul x hx y hy) ((hV i).dist_le_mul x hx y hy)
  have hR (i : ℕ) (x : X) (hx : x ∈ K) : dist (g i x) (0, 0) ≤ R := by
    simp only [g, Prod.dist_eq, dist_zero_right, max_le_iff]
    exact ⟨hwR i x hx, hVR i x hx⟩
  obtain ⟨g₀, s, hs, hgm, hgL, hg⟩ := exists_uniformOn_subseq_lipschitz hK g hLip hR
  let w₀ := fun x => (g₀ x).1
  let V₀ := fun x => (g₀ x).2
  refine ⟨w₀, V₀, s, hs, hgm.fst, hgm.snd, ?_, ?_, ?_, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hh := hgL.dist_le_mul x hx y hy
    rw [Prod.dist_eq] at hh
    exact (le_max_left _ _).trans hh
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hh := hgL.dist_le_mul x hx y hy
    rw [Prod.dist_eq] at hh
    exact (le_max_right _ _).trans hh
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hg ε hε] with i hi x hx
    have hh := hi x hx
    rw [Prod.dist_eq] at hh
    exact (le_max_left _ _).trans_lt hh
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hg ε hε] with i hi x hx
    have hh := hi x hx
    rw [Prod.dist_eq] at hh
    exact (le_max_right _ _).trans_lt hh

/-- A pointwise lower bound passes through the uniform convergence on the compact
window. -/
theorem le_limit_on_of_tendstoUniformlyOn {X : Type*} {K : Set X} {v : ℕ → X → ℝ} {V : X → ℝ}
    (h : TendstoUniformlyOn v V atTop K) {c : ℝ}
    (hc : ∀ᶠ i in atTop, ∀ x ∈ K, c ≤ v i x) :
    ∀ x ∈ K, c ≤ V x := fun x hx =>
  ge_of_tendsto (h.tendsto_at hx) (hc.mono fun i hi => hi x hx)

end YauGap.Limit
