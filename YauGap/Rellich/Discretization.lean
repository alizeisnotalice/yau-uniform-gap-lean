module

public import YauGap.Rellich.FiniteMeans
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite approximation implies total boundedness

A finite product of bounded intervals admits finite discretizations. This
is applied to the vectors of averages without any pointwise bound on the
functions or lower bound on the masses of shrinking balls. -/

@[expose] public noncomputable section

namespace YauGap.Rellich

open MeasureTheory Set Metric Filter Poincare

variable {X Z ι W : Type}

theorem exists_discretization [Fintype ι] (a : W → ι → ℝ) (m : ι → ℝ)
    (ha : ∀ w i, |a w i| ≤ m i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (β : Type) (_ : Fintype β) (code : W → β),
      ∀ x y, code x = code y → ∀ i, |a x i - a y i| ≤ δ := by
  classical
  have hb (w) : a w ∈ Icc (-m) m := by
    exact ⟨fun i => (abs_le.mp (ha w i)).1, fun i => (abs_le.mp (ha w i)).2⟩
  obtain ⟨s, hs, hc⟩ := Metric.totallyBounded_iff.mp
    (isCompact_Icc (a := -m) (b := m)).totallyBounded (δ/2) (half_pos hδ)
  have hchoose (w) : ∃ z : s, dist (a w) z.val < δ/2 := by
    obtain ⟨z, hz, h⟩ := mem_iUnion₂.mp (hc (hb w))
    exact ⟨⟨z, hz⟩, mem_ball.mp h⟩
  choose code hcode using hchoose
  refine ⟨s, hs.fintype, code, fun x y hxy i => ?_⟩
  rw [← Real.dist_eq]
  apply (dist_le_pi_dist _ _ i).trans
  have hx := hcode x
  rw [hxy] at hx
  refine (dist_triangle (a x) (code y).val (a y)).trans ?_
  rw [dist_comm (code y).val]
  exact (add_le_add hx.le (hcode y).le).trans_eq (add_halves δ)

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Cauchy–Schwarz for the selected means, including null sets. -/
theorem abs_center_le {f : X → ℝ} (hf : Integrable f μ)
    (hf₂ : Integrable (fun x => f x^2) μ) {B : ℝ}
    (hb : (∫ x, f x ^ 2 ∂μ) ≤ B) (S : Set X) :
    |center μ S f| ≤ Real.sqrt (B / μ.real S) := by
  rcases measureReal_nonneg (μ := μ) (s := S) |>.eq_or_lt with h | h
  · simp [Poincare.center, ← h]
  apply Real.abs_le_sqrt
  rw [le_div_iff₀ h, mul_comm]
  have heq := errorSq_center_add hf hf₂ h 0
  simp only [sub_zero] at heq
  have hpos : 0 ≤ errorSq μ S f (center μ S f) := integral_nonneg (fun _ => sq_nonneg _)
  refine (le_add_of_nonneg_left hpos).trans (heq.le.trans ?_)
  simp only [errorSq, sub_zero]
  exact (setIntegral_le_integral hf₂ (Eventually.of_forall fun _ => sq_nonneg _)).trans hb

/-- Metric compactness criterion for families of functions represented in a
possibly different space. The distance in the target is the square integral
of the difference on the domain. -/
theorem totallyBounded_of_finiteMeans [PseudoMetricSpace Z] {K : Set Z}
    {F : (X → ℝ) → Prop} {energy : (X → ℝ) → ℝ} {U : Set X}
    (h : FiniteMeans μ F energy U) (f : K → X → ℝ)
    (hi : ∀ x : K, Integrable (f x) μ ∧ Integrable (fun t => f x t ^ 2) μ)
    (hrep : ∀ x y : K, (dist (x : Z) (y : Z))^2 =
      ∫ t in U, (f x t - f y t)^2 ∂μ)
    (hF : ∀ x y : K, F (fun t => f x t - f y t))
    {B D : ℝ} (hD : 0 < D)
    (hb : ∀ x : K, (∫ t, f x t ^ 2 ∂μ) ≤ B)
    (hd : ∀ x y : K, energy (fun t => f x t - f y t) ≤ D) : TotallyBounded K := by
  classical
  apply Metric.totallyBounded_of_finite_discretization
  intro ε hε
  obtain ⟨s, δ, hδ, hctrl⟩ := h D hD (ε^2/2) (by positivity)
  let a := fun (x : K) (S : s) => center μ S.val (f x)
  let m := fun (S : s) => Real.sqrt (B / μ.real S.val)
  have ha (x : K) (S : s) : |a x S| ≤ m S :=
    abs_center_le (hi x).1 (hi x).2 (hb x) S.val
  obtain ⟨β, hβ, code, hcode⟩ := exists_discretization a m ha hδ
  refine ⟨β, hβ, code, fun x y hxy => ?_⟩
  have hsmall (S : Set X) (hS : S ∈ s) : |center μ S (fun t => f x t - f y t)| ≤ δ := by
    have hx : IntegrableOn (f x) S μ := (hi x).1.integrableOn
    have hy : IntegrableOn (f y) S μ := (hi y).1.integrableOn
    rw [Poincare.center, integral_sub hx hy, sub_div]
    exact hcode x y hxy ⟨S, hS⟩
  have hsq := hctrl _ (hF x y) (hd x y) hsmall
  rw [← hrep] at hsq
  nlinarith [sq_pos_of_pos hε]

end YauGap.Rellich
