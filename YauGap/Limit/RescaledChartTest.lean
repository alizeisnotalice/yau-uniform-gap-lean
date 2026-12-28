module

public import YauGap.Harmonic.SpherePoincare
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter Function Metric Set

namespace YauGap.Limit

open Harmonic

variable {d n : ℕ}

/-- A compact patch has a smooth ambient cutoff equal to one near it, with compact
support where its ambient inverse chart is smooth. -/
theorem exists_smooth_chartCutoff {K O : Set (E (n + 2))}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ χ : E (n + 2) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      ∀ q ∈ K, χ =ᶠ[𝓝 q] (fun _ => 1) := by
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_cthickening_subset_open hO hKO
  obtain ⟨χ, hχ, _, hs, he⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (isOpen_thickening (δ := δ)) (show IsClosed (cthickening (δ / 2) K) from isClosed_cthickening)
    (cthickening_subset_thickening' hδ (by linarith : δ / 2 < δ) K)
  have hsup : tsupport χ ⊆ cthickening δ K := by
    rw [tsupport, hs]
    exact closure_thickening_subset_cthickening δ K
  refine ⟨χ, hχ, hK.cthickening.of_isClosed_subset (isClosed_tsupport χ) hsup,
    hsup.trans hδO, ?_⟩
  intro q hq
  have hN : ∀ᶠ x in 𝓝 q, x ∈ thickening (δ / 2) K :=
    isOpen_thickening.mem_nhds (mem_thickening_iff.mpr ⟨q, hq, by simp [half_pos hδ]⟩)
  exact hN.mono fun x hx => (he x).mp (thickening_subset_cthickening _ _ hx)

/-- Every local smooth coordinate test has a smooth compactly supported ambient
representative. Its first jet agrees with the original test in coordinates, and it is
locally zero at all points of the sphere outside the closed coordinate patch. -/
theorem exists_ambient_chartTest
    {Y : E d → E (n + 2)} {Q : E (n + 2) → E d} {O : Set (E (n + 2))}
    {K : Set (E d)} (hK : IsCompact K) (hY : Continuous Y)
    (hO : IsOpen O) (hYK : Y '' K ⊆ O) (hQ : ContDiffOn ℝ ∞ Q O)
    (hleft : LeftInverse Q Y) (hright : ∀ q ∈ unitSphere n ∩ O, Y (Q q) = q)
    {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψK : tsupport ψ ⊆ K) :
    ∃ φ : E (n + 2) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x ∈ K, φ ∘ Y =ᶠ[𝓝 x] ψ) ∧ (∀ q ∈ unitSphere n \ Y '' K, φ =ᶠ[𝓝 q] 0) := by
  obtain ⟨χ, hχ, hχcs, hχO, hχ₁⟩ := exists_smooth_chartCutoff (hK.image hY) hO hYK
  let φ : E (n + 2) → ℝ := χ * (ψ ∘ Q)
  have hzero χq (hx : χq ∉ O) : φ =ᶠ[𝓝 χq] 0 := by
    have he := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hχO h))
    exact he.mono fun y hy => show χ y * ψ (Q y) = 0 by rw [show χ y = 0 from hy, zero_mul]
  have hφ : ContDiff ℝ ∞ φ := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ O
    · exact hχ.contDiffAt.mul (hψ.contDiffAt.comp q (hQ.contDiffAt (hO.mem_nhds hq)))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero q hq)
  refine ⟨φ, hφ, hχcs.mul_right, ?_, ?_⟩
  · intro x hx
    have hh := (hY.continuousAt (x := x)).tendsto.eventually (hχ₁ (Y x) ⟨x, hx, rfl⟩)
    filter_upwards [hh] with y hy
    change χ (Y y) * ψ (Q (Y y)) = ψ y
    rw [show χ (Y y) = 1 from hy, hleft y, one_mul]
  · intro q hq
    by_cases hqO : q ∈ O
    · have hqQ : Q q ∉ tsupport ψ := fun hy => hq.2 ⟨Q q, hψK hy, hright q ⟨hq.1, hqO⟩⟩
      have he := (hQ.continuousOn.continuousAt (hO.mem_nhds hqO)).tendsto.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hqQ)
      filter_upwards [he] with y hy
      change χ y * ψ (Q y) = 0
      rw [show ψ (Q y) = 0 from hy, mul_zero]
    · exact hzero q hqO

/-- A sphere-tangent field that is smooth in the physical chart has a global smooth
tangent representative of its germ along the closed chart patch. -/
theorem exists_ambient_chartFrame {K O : Set (E (n + 2))}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    {W : E (n + 2) → E (n + 2)} (hW : ContDiffOn ℝ ∞ W O)
    (hWt : ∀ q, ‖q‖ = 1 → ⟪W q, q⟫_ℝ = 0) :
    ∃ W₀ : E (n + 2) → E (n + 2), ContDiff ℝ ∞ W₀ ∧
      (∀ q, ‖q‖ = 1 → ⟪W₀ q, q⟫_ℝ = 0) ∧ (∀ q ∈ K, W₀ =ᶠ[𝓝 q] W) := by
  obtain ⟨χ, hχ, _, hχO, hχ₁⟩ := exists_smooth_chartCutoff hK hO hKO
  let W₀ := fun q => χ q • W q
  refine ⟨W₀, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ O
    · exact hχ.contDiffAt.smul (hW.contDiffAt (hO.mem_nhds hq))
    · have hχq := notMem_tsupport_iff_eventuallyEq.mp (fun h => hq (hχO h))
      have h : W₀ =ᶠ[𝓝 q] 0 := hχq.mono fun x hx => by
        change χ x • W x = 0
        rw [show χ x = 0 from hx, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h
  · intro q hq
    rw [show W₀ q = χ q • W q from rfl, real_inner_smul_left, hWt q hq, mul_zero]
  · intro q hq
    filter_upwards [hχ₁ q hq] with x hx
    change χ x • W x = W x
    rw [show χ x = 1 from hx, one_smul]

end YauGap.Limit
