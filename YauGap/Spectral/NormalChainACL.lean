module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace YauGap.Spectral

/-- The real ACL statement used when the weak derivative along a line
vanishes. Equality holds at every point of the closed interval. -/
theorem normal_chain_acl_line_constant {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hAC : AbsolutelyContinuousOnInterval f a b)
    (hZero : deriv f =ᵐ[volume.restrict (Icc a b)] 0) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, f s = f t := by
  intro s hs t ht
  have hIncl : uIcc s t ⊆ Icc a b := (ordConnected_Icc.uIcc_subset hs ht)
  have hIncl' : uIcc s t ⊆ uIcc a b := by simpa only [uIcc_of_le hab] using hIncl
  have hsub : AbsolutelyContinuousOnInterval f s t := hAC.mono hIncl'
  have hZero' : deriv f =ᵐ[volume.restrict (uIoc s t)] (0 : ℝ → ℝ) :=
    hZero.filter_mono (ae_mono (Measure.restrict_mono (uIoc_subset_uIcc.trans hIncl) le_rfl))
  have hf := hsub.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae_restrict hZero'] at hf
  simp only [Pi.zero_apply, intervalIntegral.integral_zero] at hf
  linarith

/-- Almost-everywhere vanishing of the coordinate-line derivative gives
equality at the endpoints of every parallel fiber. The extension from
almost every fiber to every fiber uses continuity and positivity of
measure on nonempty open sets. -/
theorem normal_chain_acl_all_fibers
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} [μ.IsOpenPosMeasure] {U : Set Y} (hU : IsOpen U)
    (F : ℝ × Y → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b ×ˢ U))
    (hLine : ∀ᵐ y ∂μ.restrict U,
      AbsolutelyContinuousOnInterval (fun s => F (s, y)) a b ∧
        deriv (fun s => F (s, y)) =ᵐ[volume.restrict (Icc a b)] 0) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ y ∈ U, F (s, y) = F (t, y) := by
  intro s hs t ht
  have heq : (fun y => F (s, y)) =ᵐ[μ.restrict U] fun y => F (t, y) := by
    filter_upwards [hLine] with y hy
    exact normal_chain_acl_line_constant hab hy.1 hy.2 s hs t ht
  have hS : ContinuousOn (fun y => F (s, y)) U :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hs, hy⟩)
  have hT : ContinuousOn (fun y => F (t, y)) U :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ht, hy⟩)
  exact fun y hy => Measure.eqOn_open_of_ae_eq (μ := μ) heq hU hS hT hy

/-- A finite coordinate replacement connects any two points of a closed
box. Equality on each coordinate fiber implies equality throughout it. -/
theorem normal_chain_box_constant {ι : Type*} [Fintype ι]
    (F : (ι → ℝ) → ℝ) (a b : ι → ℝ)
    (hFiber : ∀ i (x y : ι → ℝ), (∀ j, x j ∈ Icc (a j) (b j)) →
      (∀ j, y j ∈ Icc (a j) (b j)) → (∀ j ≠ i, x j = y j) → F x = F y) :
    ∀ x y : ι → ℝ, (∀ j, x j ∈ Icc (a j) (b j)) →
      (∀ j, y j ∈ Icc (a j) (b j)) → F x = F y := by
  classical
  intro x y hx hy
  let mix (s : Finset ι) (j : ι) := if j ∈ s then y j else x j
  have hMix (s : Finset ι) (j : ι) : mix s j ∈ Icc (a j) (b j) := by
    dsimp [mix]
    split_ifs <;> first | exact hx j | exact hy j
  have hm (s : Finset ι) : F x = F (mix s) := by
    induction s using Finset.induction_on with
    | empty =>
        have h : mix ∅ = x := by funext j; simp [mix]
        rw [h]
    | insert i s hi ih =>
        refine ih.trans (hFiber i (mix s) (mix (insert i s)) (hMix _) (hMix _) ?_)
        intro j hji
        simp [mix, hji]
  have h : mix Finset.univ = y := by funext j; simp [mix]
  simpa only [h] using hm Finset.univ


/-- The chart product-measure null condition supplies the line hypotheses
through Fubini. Only the ACL representative itself remains an input. -/
theorem normal_chain_acl_fibers_of_prod
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] {μ : Measure Y}
    [μ.IsOpenPosMeasure] {U : Set Y} (hU : IsOpen U)
    (F : ℝ × Y → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b ×ˢ U))
    (hAC : ∀ᵐ y ∂μ.restrict U, AbsolutelyContinuousOnInterval (fun s => F (s, y)) a b)
    (hZero : ∀ᵐ p : Y × ℝ ∂(μ.restrict U).prod (volume.restrict (Icc a b)),
      deriv (fun s => F (s, p.1)) p.2 = 0) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ y ∈ U, F (s, y) = F (t, y) := by
  apply normal_chain_acl_all_fibers (μ := μ) hU F hab hF
  filter_upwards [hAC, Measure.ae_ae_of_ae_prod hZero] with y hy₁ hy₂
  exact ⟨hy₁, hy₂⟩

/-- If the square of the bulk representative is realized on coordinate
boxes with constant coordinate fibers, it is constant on the connected
ambient space. Finite coordinate replacement and local constancy supply
the gluing. -/
theorem normal_chain_connected_box_chart
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (W : X → ℝ)
    (hChart : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ (d : ℕ) (a b : Fin d → ℝ) (F : (Fin d → ℝ) → ℝ) (chart : X → (Fin d → ℝ)),
        (∀ y ∈ U, ∀ j, chart y j ∈ Icc (a j) (b j)) ∧
        (∀ y ∈ U, (W y)^2 = F (chart y)) ∧
        (∀ i (s t : Fin d → ℝ), (∀ j, s j ∈ Icc (a j) (b j)) →
          (∀ j, t j ∈ Icc (a j) (b j)) → (∀ j ≠ i, s j = t j) → F s = F t)) :
    ∀ x y, (W x)^2 = (W y)^2 := by
  have hLocal : IsLocallyConstant (fun x => (W x)^2) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    obtain ⟨U, hU, hx, d, a, b, F, chart, hI, hRep, hFiber⟩ := hChart x
    refine ⟨U, hU, hx, fun y hy => ?_⟩
    rw [hRep y hy, hRep x hx]
    exact normal_chain_box_constant F a b hFiber (chart y) (chart x) (hI y hy) (hI x hx)
  intro x y
  exact hLocal.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ y)

end YauGap.Spectral
