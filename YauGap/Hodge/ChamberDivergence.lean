module

public import YauGap.Hodge.MixedDivergence
public import YauGap.Hodge.Green
public import YauGap.Geometry.ReillyRegionStokes

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Separation

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n → Bool}

/-- Local smoothness at a unit point suffices for the ambient divergence of a
radial tangent gradient to equal the actual round Laplacian. -/
theorem ambientDivergence_radialGradient_local {f : LocalAmbient n → ℝ}
    {q : LocalAmbient n} (hq : ‖q‖=1) (hf : ContDiffAt ℝ ∞ f q) :
    ambientDivergence (radialTangentField (gradient f)) q = roundLaplacian f q := by
  let W := radialTangentField (gradient f)
  have hq₀ : q ≠ 0 := by intro h; simp [h] at hq
  have hW : DifferentiableAt ℝ W q :=
    (contDiffAt_radialTangentField hq₀ (by
      rw [radialRetraction_eq_self_of_norm_eq_one hq]
      exact contDiffAt_sphereGradient_of_contDiffAt hf)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (roundGradient f) q :=
    (contDiffAt_sphereProjectedGradient_of_contDiffAt hf).differentiableAt (by simp)
  have hEq : ∀ᶠ y in 𝓝 q, ‖y‖=1 → W y-roundGradient f y=0 := by
    apply Eventually.of_forall
    intro y hy
    change radialTangentField (gradient f) y-roundGradient f y=0
    rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hy,roundGradient,sub_self]
  have h := sphereDivergence_eq_zero_of_eventually_eq_zero_on_unitSphere hq
    (show DifferentiableAt ℝ (fun y => W y-roundGradient f y) q from hW.sub hG) hEq
  rw [sphereDivergence_sub hW hG,sphereDivergence_eq_ambient_sub (V := W),
    show fderiv ℝ W q q=0 from fderiv_radialTangentField_self _ _,inner_zero_left,sub_zero] at h
  exact sub_eq_zero.mp h

/-- If a smooth scalar is constant on a relative sphere neighborhood, its
differential kills tangent vectors. The proof uses the radial retraction. -/
theorem fderiv_zero_on_sphere_tangent {g : LocalAmbient n → ℝ} {q Y : LocalAmbient n}
    (hq : ‖q‖=1) (hY : ⟪q,Y⟫_ℝ=0) (hg : DifferentiableAt ℝ g q)
    (hLocal : ∀ᶠ y in 𝓝 q, ‖y‖=1 → g y=0) :
    fderiv ℝ g q Y=0 := by
  have hq₀ : q ≠ 0 := by intro h; simp [h] at hq
  have hR := (contDiffAt_radialRetraction (k := 1) hq₀).differentiableAt_one
  have hr := radialRetraction_eq_self_of_norm_eq_one hq
  have hE : g ∘ radialRetraction =ᶠ[𝓝 q] (fun _ => 0) := by
    have hP := hR.continuousAt.tendsto.eventually (show ∀ᶠ y in 𝓝 (radialRetraction q), ‖y‖=1 → g y=0 by
      rw [hr]; exact hLocal)
    have hN : ∀ᶠ y in 𝓝 q, y ≠ 0 := isOpen_ne.mem_nhds hq₀
    filter_upwards [hP,hN] with y hy hn
    exact hy (norm_radialRetraction hn)
  have hd : fderiv ℝ (g ∘ radialRetraction) q = 0 := by
    rw [hE.fderiv_eq (𝕜 := ℝ),(hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) q).fderiv]
  have hh := hg.hasFDerivAt
  have hh' : HasFDerivAt g (fderiv ℝ g q) (radialRetraction q) := by rwa [hr]
  rw [(hh'.comp q hR.hasFDerivAt).fderiv] at hd
  have he := DFunLike.congr_fun hd Y
  change fderiv ℝ g q (fderiv ℝ radialRetraction q Y)=0 at he
  rw [fderiv_radialRetraction_eq_roundProjection hq,roundProjection,real_inner_comm q Y,
    hY,zero_smul,sub_zero] at he
  exact he

theorem chamber_ambientDivergence_eq_zero (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    (side : Bool) {f : LocalAmbient n → ℝ}
    (hf : ∀ q ∈ closure (region M c side), ContDiffAt ℝ ∞ f q)
    (hE : ∀ q ∈ closure (region M c side), ∀ᶠ y in 𝓝 q, fderiv ℝ f y y=0)
    (hL : ∀ q ∈ region M c side, Laplacian.laplacian f q=0)
    {q : LocalAmbient n} (hq : q ∈ region M c side) :
    ambientDivergence (radialTangentField (gradient f)) q=0 := by
  have hq₁ : ‖q‖=1 := by simpa only [Round,mem_sphere,dist_zero_right] using (region_subset M c side hq).1
  rw [ambientDivergence_radialGradient_local hq₁ (hf q (subset_closure hq))]
  exact (sphereDivergence_sphereProjectedGradient_of_radial hq₁
    ((hf q (subset_closure hq)).of_le (by simp)) (hE q (subset_closure hq))).trans (hL q hq)

theorem chamber_ambientDivergence_tangent_derivative_zero
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c) (side : Bool)
    {f : LocalAmbient n → ℝ} (hf : ∀ q ∈ closure (region M c side), ContDiffAt ℝ ∞ f q)
    (hE : ∀ q ∈ closure (region M c side), ∀ᶠ y in 𝓝 q, fderiv ℝ f y y=0)
    (hL : ∀ q ∈ region M c side, Laplacian.laplacian f q=0)
    {q Y : LocalAmbient n} (hq : q ∈ region M c side) (hY : ⟪q,Y⟫_ℝ=0) :
    fderiv ℝ (ambientDivergence (radialTangentField (gradient f))) q Y=0 := by
  have hq₁ : ‖q‖=1 := by simpa only [Round,mem_sphere,dist_zero_right] using (region_subset M c side hq).1
  have hq₀ : q ≠ 0 := by intro h; simp [h] at hq₁
  have hW : ContDiffAt ℝ ∞ (radialTangentField (gradient f)) q := by
    apply contDiffAt_radialTangentField hq₀
    rw [radialRetraction_eq_self_of_norm_eq_one hq₁]
    exact contDiffAt_sphereGradient_of_contDiffAt (hf q (subset_closure hq))
  have hd := (contDiffAt_ambientDivergence (k := 1) (hW.of_le (by simp))).differentiableAt_one
  apply fderiv_zero_on_sphere_tangent hq₁ hY hd
  obtain ⟨O,hO,hOeq⟩ := hc.region_open hM side
  rw [hOeq] at hq
  have hN : ∀ᶠ y in 𝓝 q, y ∈ O := hO.mem_nhds hq.2
  filter_upwards [hN] with y hy hy₁
  exact chamber_ambientDivergence_eq_zero hM hc side hf hE hL
    (by rw [hOeq]; exact ⟨by simpa only [Round,mem_sphere,dist_zero_right] using hy₁,hy⟩)


theorem chamber_roundLaplacian_zero_on_closure
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c) (side : Bool)
    {f : LocalAmbient n → ℝ} (hf : ∀ q ∈ closure (region M c side), ContDiffAt ℝ ∞ f q)
    (hE : ∀ q ∈ closure (region M c side), ∀ᶠ y in 𝓝 q, fderiv ℝ f y y=0)
    (hL : ∀ q ∈ region M c side, Laplacian.laplacian f q=0)
    {q : LocalAmbient n} (hq : q ∈ closure (region M c side)) :
    roundLaplacian f q=0 := by
  have hcont : ContinuousAt (roundLaplacian f) q :=
    continuousAt_sphereDivergence_of_contDiffAt
      ((contDiffAt_sphereProjectedGradient_of_contDiffAt (hf q hq)).of_le (by simp))
  haveI : NeBot (𝓝[region M c side] q) := mem_closure_iff_nhdsWithin_neBot.mp hq
  have hz : roundLaplacian f =ᶠ[𝓝[region M c side] q] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy₁ : ‖y‖=1 := by simpa only [Round,mem_sphere,dist_zero_right] using (region_subset M c side hy).1
    exact (sphereDivergence_sphereProjectedGradient_of_radial hy₁
      ((hf y (subset_closure hy)).of_le (by simp)) (hE y (subset_closure hy))).trans (hL y hy)
  have hlim : Tendsto (roundLaplacian f) (𝓝[region M c side] q) (𝓝 (roundLaplacian f q)) := hcont.continuousWithinAt
  have hzero : Tendsto (roundLaplacian f) (𝓝[region M c side] q) (𝓝 0) :=
    (tendsto_const_nhds : Tendsto (fun _ : LocalAmbient n => (0:ℝ)) (𝓝[region M c side] q) (𝓝 0)).congr' hz.symm
  exact tendsto_nhds_unique hlim hzero

theorem chamber_laplacian_zero_on_closure
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c) (side : Bool)
    {f : LocalAmbient n → ℝ} (hf : ∀ q ∈ closure (region M c side), ContDiffAt ℝ ∞ f q)
    (hE : ∀ q ∈ closure (region M c side), ∀ᶠ y in 𝓝 q, fderiv ℝ f y y=0)
    (hL : ∀ q ∈ region M c side, Laplacian.laplacian f q=0)
    {q : LocalAmbient n} (hq : q ∈ closure (region M c side)) :
    Laplacian.laplacian f q=0 := by
  have hq₁ : ‖q‖=1 := by
    have hh := closure_minimal ((region_subset M c side).trans sdiff_subset) isClosed_sphere hq
    simpa only [mem_sphere,dist_zero_right] using hh
  rw [← sphereDivergence_sphereProjectedGradient_of_radial hq₁
    ((hf q hq).of_le (by simp)) (hE q hq)]
  exact chamber_roundLaplacian_zero_on_closure hM hc side hf hE hL hq

/-- Globally tangent extension of the mixed covariant field, so a Stokes
test is legitimate even outside the open chamber where smoothness is used. -/
def projectedMixedCovariantField (W Y : LocalAmbient n → LocalAmbient n) (q : LocalAmbient n) :
    LocalAmbient n := roundProjection q (mixedCovariantField W Y q)

theorem projectedMixedCovariantField_tangent (W Y : LocalAmbient n → LocalAmbient n)
    {q : LocalAmbient n} (hq : ‖q‖=1) :
    ⟪q,projectedMixedCovariantField W Y q⟫_ℝ=0 :=
  inner_roundProjection_eq_zero hq _

theorem contDiffAt_projectedMixedCovariantField {W Y : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hW : ContDiffAt ℝ ∞ W q) (hY : ContDiffAt ℝ ∞ Y q) :
    ContDiffAt ℝ ∞ (projectedMixedCovariantField W Y) q := by
  have h := contDiffAt_mixedCovariantField hW hY
  exact h.sub ((h.inner ℝ contDiffAt_id).smul contDiffAt_id)

theorem projectedMixedCovariantField_eq {V B : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hq : ‖q‖=1)
    (hV : DifferentiableAt ℝ (radialTangentField V) q) :
    projectedMixedCovariantField (radialTangentField V) (radialTangentField B) q =
      mixedCovariantField (radialTangentField V) (radialTangentField B) q := by
  rw [projectedMixedCovariantField,roundProjection,
    real_inner_comm q _,mixedCovariantField_tangent hq hV,zero_smul,sub_zero]

theorem sphereDivergence_projectedMixedCovariantField {V B : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hq : ‖q‖=1)
    (hV : ContDiffAt ℝ ∞ (radialTangentField V) q)
    (hB : ContDiffAt ℝ ∞ (radialTangentField B) q) :
    sphereDivergence (projectedMixedCovariantField (radialTangentField V) (radialTangentField B)) q =
      sphereDivergence (mixedCovariantField (radialTangentField V) (radialTangentField B)) q := by
  let X := projectedMixedCovariantField (radialTangentField V) (radialTangentField B)
  let Y := mixedCovariantField (radialTangentField V) (radialTangentField B)
  have hX := (contDiffAt_projectedMixedCovariantField hV hB).differentiableAt (by simp)
  have hY := (contDiffAt_mixedCovariantField hV hB).differentiableAt (by simp)
  have hEq : ∀ᶠ y in 𝓝 q, ‖y‖=1 → X y-Y y=0 := by
    filter_upwards [(hV.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by decide : (1:ℕ∞ω) ≠ ∞)] with y hy hy₁
    rw [show X y=Y y from projectedMixedCovariantField_eq hy₁ (hy.differentiableAt (by simp)),sub_self]
  have hh := sphereDivergence_eq_zero_of_eventually_eq_zero_on_unitSphere hq
    (show DifferentiableAt ℝ (fun y => X y-Y y) q from hX.sub hY) hEq
  rw [sphereDivergence_sub hX hY] at hh
  exact sub_eq_zero.mp hh

end

end YauGap.Hodge
