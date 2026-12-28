module

public import YauGap.Frequency.Statement
public import YauGap.Normal.FullSmooth
public import YauGap.Intrinsic.NormalizeCutoff

/-! # Identification of the weak Robin equation in the comparison statement -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Frequency

open Geometry Resolvent Intrinsic Normal Harmonic Limit

variable {n : ℕ} {M : Set (E (n+2))}

theorem trace_test_limit (hM : Hypersurface M) {z : E (n+2) → ℝ} (hz : Continuous z)
    (a : ℕ → E (n+2) → ℝ) (ha : ∀ j, ContDiff ℝ ∞ (a j)) (c : ℝ)
    (h : Tendsto (fun j => surfaceL2 hM (a j) (ha j).continuous) atTop
      (𝓝 (surfaceL2 hM z hz + c • surfaceOneL2 hM))) :
    Tendsto (fun k => ∫ x, (a k x - c - z x)^2 ∂dA M) atTop (𝓝 0) := by
  have ht := h.sub_const (c • surfaceOneL2 hM)
  rw [add_sub_cancel_right] at ht
  have hh := (tendsto_iff_norm_sub_tendsto_zero.mp ht).pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hh
  refine hh.congr fun k => ?_
  rw [← const_surfaceL2, ← surfaceL2_sub, surfaceL2_norm_sub_sq]
  rfl

abbrev Bulk (n : ℕ) := Lp (E (n+2)) 2 (sideMeasure (unitSphere n))

theorem gradient_test_limit (a : ℕ → E (n+2) → ℝ) (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (c : ℝ) (p : SideJetSpace (unitSphere n))
    (h : Tendsto (fun k => sideJetL2 (unitSphere n) (a k) (ha k)) atTop (𝓝 p)) :
    Tendsto (fun k => ∫ x, ‖sphereGradient (fun y => a k y - c) x -
      sideGradientL2 (unitSphere n) p x‖^2 ∂dV n) atTop (𝓝 0) := by
  let A := sideGradientL2 (unitSphere n)
  let G (k) := A (sideJetL2 (unitSphere n) (a k) (ha k))
  have ht : Tendsto G atTop (𝓝 (A p)) := (A.continuous.tendsto p).comp h
  have hh := (tendsto_iff_norm_sub_tendsto_zero.mp ht).pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hh
  refine hh.congr fun k => ?_
  change ‖G k - A p‖ ^ 2 = ∫ x, ‖roundGradient (fun y => a k y - c) x - A p x‖^2 ∂sphereVolume n
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← sideMeasure_unitSphere]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (G k) (A p),
    sideGradientL2_sideJetL2_ae (D := unitSphere n) (a k) (ha k)] with x hx h₁
  change G k x = _ at h₁
  rw [hx,Pi.sub_apply,h₁,real_inner_self_eq_norm_sq,
    roundGradient_sub_const ((ha k).differentiable (by simp))]


/-- Actual weak Robin equation in the area normalization of the independent
frequency statement, obtained from the compact normal graph and its genuine
spherical Poisson potential. The same sequence of smooth bulk approximants
converges to both the trace and the bulk gradient. -/
theorem robin_of_fullP (hM : Hypersurface M) {s : ℝ} (hs : 0 < s)
    {u z : E (n+2) → ℝ} (hu : ContDiff ℝ ∞ u) (hz : ContDiff ℝ ∞ z)
    (hval : surfaceL2 hM z hz.continuous =
      fullP hM (s * area M) (surfaceL2 hM u hu.continuous)) : Robin M s u z := by
  let t := s * area M
  have ht : 0 < t := mul_pos hs (area_pos hM)
  let x := surfaceL2 hM u hu.continuous
  let q := fullFlux hM t x
  let p := spherePoissonJet hM q
  have hpair : IsNormalPair hM (surfaceL2 hM z hz.continuous) q := by
    rw [hval]
    exact fullP_graph hM ht x
  obtain ⟨hq,c,htrace⟩ := (pair_iff_potential hM _ _).mp hpair
  have htrace' : sphereJetTrace hM p =
      surfaceL2 hM z hz.continuous + c • surfaceOneL2 hM := htrace
  obtain ⟨b,hb,hlim⟩ := mem_closure_iff_seq_limit.mp (denseRange_centeredSphereJetIn n p)
  choose f hf using hb
  let a (k : ℕ) := (f k).val.val
  have ha (k : ℕ) : ContDiff ℝ ∞ (a k) := SmoothSphereTests.smooth (f k).val
  have hlim' : Tendsto (fun k => centeredSphereJetIn n (f k)) atTop (𝓝 p) :=
    hlim.congr fun k => (hf k).symm
  have hgrad : Tendsto (fun k => sideJetL2 (unitSphere n) (a k) (ha k)) atTop (𝓝 p.val) :=
    (continuous_subtypeVal.tendsto p).comp hlim'
  have htr : Tendsto (fun k => surfaceL2 hM (a k) (ha k).continuous) atTop
      (𝓝 (surfaceL2 hM z hz.continuous + c • surfaceOneL2 hM)) := by
    have H := ((sphereJetTrace hM).continuous.tendsto p).comp hlim'
    rw [htrace'] at H
    exact H.congr fun k => sphereJetTrace_centered hM (trace_bound hM) (f k)
  let G := sideGradientL2 (unitSphere n) p.val
  refine ⟨G,?_,⟨fun k y => a k y - c,fun k => (ha k).sub contDiff_const,
    ?_,?_⟩,?_⟩
  · change MemLp (G : E (n+2) → E (n+2)) 2 (sphereVolume n)
    rw [← sideMeasure_unitSphere]
    exact Lp.memLp G
  · exact trace_test_limit hM hz.continuous a ha c htr
  · exact gradient_test_limit a ha c p.val hgrad
  intro φ hφ
  have hqmean : (∫ y, q y ∂surfaceMeasure M) = 0 := centered_mean hM ⟨q,hq⟩
  have hw := (spherePoissonJet_weak hM (trace_bound hM) q) φ hφ
  rw [spherePoissonCompensation,hqmean,zero_div,zero_mul,sub_zero] at hw
  have hsplit : t • q = x - surfaceL2 hM z hz.continuous := by
    have H := full_split hM t x
    rw [← hval] at H
    exact eq_sub_of_add_eq ((add_comm _ _).trans H)
  have hEq : ∀ᵐ y ∂surfaceMeasure M, t * q y = u y - z y := by
    have H := Lp.coeFn_smul t q
    rw [hsplit] at H
    filter_upwards [H,Lp.coeFn_sub x (surfaceL2 hM z hz.continuous),
      surfaceL2_ae hM u hu.continuous,surfaceL2_ae hM z hz.continuous] with y h₁ h₂ h₃ h₄
    have h₅ := h₁.symm.trans h₂
    simpa only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,h₃,h₄,x] using h₅
  change t * (∫ y, ⟪G y,Geometry.roundGradient φ y⟫_ℝ ∂sphereVolume n) =
    ∫ y, (u y - z y) * φ y ∂surfaceMeasure M
  rw [show (∫ y, ⟪G y,Geometry.roundGradient φ y⟫_ℝ ∂sphereVolume n) =
      ∫ y, q y * φ y ∂surfaceMeasure M from hw, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hEq] with y hy
  rw [← mul_assoc,hy]


end YauGap.Frequency
