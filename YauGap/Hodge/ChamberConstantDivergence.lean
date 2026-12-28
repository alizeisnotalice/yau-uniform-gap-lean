module

public import YauGap.Hodge.ChamberDivergence

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Separation

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n → Bool}

theorem chamber_ambientDivergence_eq_const (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    (side : Bool) {d : ℝ} {f : LocalAmbient n → ℝ}
    (hf : ∀ q ∈ closure (region M c side), ContDiffAt ℝ ∞ f q)
    (hE : ∀ q ∈ closure (region M c side), ∀ᶠ y in 𝓝 q, fderiv ℝ f y y=0)
    (hL : ∀ q ∈ region M c side, Laplacian.laplacian f q=d)
    {q : LocalAmbient n} (hq : q ∈ region M c side) :
    ambientDivergence (radialTangentField (gradient f)) q=d := by
  have hq₁ : ‖q‖=1 := by simpa only [Round,mem_sphere,dist_zero_right] using (region_subset M c side hq).1
  rw [ambientDivergence_radialGradient_local hq₁ (hf q (subset_closure hq))]
  exact (sphereDivergence_sphereProjectedGradient_of_radial hq₁
    ((hf q (subset_closure hq)).of_le (by simp)) (hE q (subset_closure hq))).trans (hL q hq)

theorem chamber_const_ambientDivergence_tangent_derivative_zero
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c) (side : Bool) {d : ℝ}
    {f : LocalAmbient n → ℝ} (hf : ∀ q ∈ closure (region M c side), ContDiffAt ℝ ∞ f q)
    (hE : ∀ q ∈ closure (region M c side), ∀ᶠ y in 𝓝 q, fderiv ℝ f y y=0)
    (hL : ∀ q ∈ region M c side, Laplacian.laplacian f q=d)
    {q Y : LocalAmbient n} (hq : q ∈ region M c side) (hY : ⟪q,Y⟫_ℝ=0) :
    fderiv ℝ (ambientDivergence (radialTangentField (gradient f))) q Y=0 := by
  have hq₁ : ‖q‖=1 := by simpa only [Round,mem_sphere,dist_zero_right] using (region_subset M c side hq).1
  have hq₀ : q ≠ 0 := by intro h; simp [h] at hq₁
  have hW : ContDiffAt ℝ ∞ (radialTangentField (gradient f)) q := by
    apply contDiffAt_radialTangentField hq₀
    rw [radialRetraction_eq_self_of_norm_eq_one hq₁]
    exact contDiffAt_sphereGradient_of_contDiffAt (hf q (subset_closure hq))
  have hd := (contDiffAt_ambientDivergence (k := 1) (hW.of_le (by simp))).differentiableAt_one
  let G := ambientDivergence (radialTangentField (gradient f))
  have he : fderiv ℝ (fun y=>G y-d) q=fderiv ℝ G q := fderiv_sub_const d
  change fderiv ℝ G q Y=0
  rw [← he]
  apply fderiv_zero_on_sphere_tangent hq₁ hY (hd.sub (differentiableAt_const d))
  obtain ⟨O,hO,hOeq⟩ := hc.region_open hM side
  rw [hOeq] at hq
  have hN : ∀ᶠ y in 𝓝 q, y ∈ O := hO.mem_nhds hq.2
  filter_upwards [hN] with y hy hy₁
  have hh := chamber_ambientDivergence_eq_const hM hc side hf hE hL
    (q:=y) (by rw [hOeq]; exact ⟨by simpa only [Round,mem_sphere,dist_zero_right] using hy₁,hy⟩)
  exact sub_eq_zero.mpr hh


theorem chamber_roundLaplacian_const_on_closure
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c) (side : Bool) {d : ℝ}
    {f : LocalAmbient n → ℝ} (hf : ∀ q ∈ closure (region M c side), ContDiffAt ℝ ∞ f q)
    (hE : ∀ q ∈ closure (region M c side), ∀ᶠ y in 𝓝 q, fderiv ℝ f y y=0)
    (hL : ∀ q ∈ region M c side, Laplacian.laplacian f q=d)
    {q : LocalAmbient n} (hq : q ∈ closure (region M c side)) :
    roundLaplacian f q=d := by
  have hcont : ContinuousAt (roundLaplacian f) q :=
    continuousAt_sphereDivergence_of_contDiffAt
      ((contDiffAt_sphereProjectedGradient_of_contDiffAt (hf q hq)).of_le (by simp))
  haveI : NeBot (𝓝[region M c side] q) := mem_closure_iff_nhdsWithin_neBot.mp hq
  have hz : roundLaplacian f =ᶠ[𝓝[region M c side] q] (fun _ => d) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy₁ : ‖y‖=1 := by simpa only [Round,mem_sphere,dist_zero_right] using (region_subset M c side hy).1
    exact (sphereDivergence_sphereProjectedGradient_of_radial hy₁
      ((hf y (subset_closure hy)).of_le (by simp)) (hE y (subset_closure hy))).trans (hL y hy)
  have hlim : Tendsto (roundLaplacian f) (𝓝[region M c side] q) (𝓝 (roundLaplacian f q)) := hcont.continuousWithinAt
  have hzero : Tendsto (roundLaplacian f) (𝓝[region M c side] q) (𝓝 d) :=
    (tendsto_const_nhds : Tendsto (fun _ : LocalAmbient n => d) (𝓝[region M c side] q) (𝓝 d)).congr' hz.symm
  exact tendsto_nhds_unique hlim hzero

theorem chamber_laplacian_const_on_closure
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c) (side : Bool) {d : ℝ}
    {f : LocalAmbient n → ℝ} (hf : ∀ q ∈ closure (region M c side), ContDiffAt ℝ ∞ f q)
    (hE : ∀ q ∈ closure (region M c side), ∀ᶠ y in 𝓝 q, fderiv ℝ f y y=0)
    (hL : ∀ q ∈ region M c side, Laplacian.laplacian f q=d)
    {q : LocalAmbient n} (hq : q ∈ closure (region M c side)) :
    Laplacian.laplacian f q=d := by
  have hq₁ : ‖q‖=1 := by
    have hh := closure_minimal ((region_subset M c side).trans sdiff_subset) isClosed_sphere hq
    simpa only [mem_sphere,dist_zero_right] using hh
  rw [← sphereDivergence_sphereProjectedGradient_of_radial hq₁
    ((hf q hq).of_le (by simp)) (hE q hq)]
  exact chamber_roundLaplacian_const_on_closure hM hc side hf hE hL hq

end
end YauGap.Hodge
