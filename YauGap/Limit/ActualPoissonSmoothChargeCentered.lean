module

public import YauGap.Normal.Filter
public import YauGap.Normal.FullSmooth
public import YauGap.Green.WeakLimit

/-! # Strong intrinsic first-order approximation of a centered smooth charge

The large-parameter normal resolvent tends to zero in the actual centered
smooth graph, not just its value space.  Green's identity tests the
threshold form against the fixed smooth input.  This gives strong intrinsic
gradient convergence without any unproved transmission regularity. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Limit

open Normal Geometry Resolvent

variable {n : ℕ} {M : Set (E (n+2))}

def chargeApproxParameter (j : ℕ) : ℝ := (j : ℝ)+1

theorem chargeApproxParameter_pos (j : ℕ) : 0 < chargeApproxParameter j := by
  unfold chargeApproxParameter
  positivity

theorem chargeApproxParameter_top : Tendsto chargeApproxParameter atTop atTop := by
  unfold chargeApproxParameter
  exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

theorem normal_P_large_value (hM : Hypersurface M) (hn : 0<n) (x : Normal.testSpace hM) :
    Tendsto (fun j => Normal.embed hM (Normal.P hM hn (chargeApproxParameter j) x))
      atTop (𝓝 0) := by
  let T := inverseNormal hM
  let v := Normal.embed hM x
  have hBound (j : ℕ) :
      ‖Normal.embed hM (Normal.P hM hn (chargeApproxParameter j) x)‖ ≤
        (‖T.op‖ * ‖v‖) * (chargeApproxParameter j)⁻¹ := by
    let s := chargeApproxParameter j
    have hs : 0 < s := chargeApproxParameter_pos j
    have hR : ‖T.R s v‖ ≤ ‖v‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans (T.norm_split hs v)
    change ‖s • T.flux s v‖ ≤ ‖v‖ at hR
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hR
    have hq : ‖T.flux s v‖ ≤ ‖v‖ / s := by
      apply (le_div_iff₀ hs).2
      simpa [mul_comm] using hR
    rw [Normal.embed_P hM hn hs]
    change ‖T.op (T.flux s v)‖ ≤ _
    calc
      _ ≤ ‖T.op‖ * ‖T.flux s v‖ := T.op.le_opNorm _
      _ ≤ ‖T.op‖ * (‖v‖ / s) := mul_le_mul_of_nonneg_left hq (norm_nonneg _)
      _ = _ := by rw [div_eq_mul_inv, mul_assoc]
  apply squeeze_zero_norm hBound
  simpa using (tendsto_inv_atTop_zero.comp chargeApproxParameter_top).const_mul (‖T.op‖ * ‖v‖)

/-- On the actual smooth centered graph the threshold cross inequality, with
Green's first identity against the fixed smooth input, upgrades the scalar
resolvent convergence to its full first-order graph norm. -/
theorem normal_P_large_graph (hM : Hypersurface M) (hn : 0<n) (x : Normal.testSpace hM) :
    Tendsto (fun j => Normal.P hM hn (chargeApproxParameter j) x) atTop (𝓝 0) := by
  let Y := fun j => Normal.P hM hn (chargeApproxParameter j) x
  have hV := normal_P_large_value hM hn x
  have hV' : Tendsto (fun j => (Normal.embed hM (Y j)).val) atTop (𝓝 0) := by
    have h := ((centered hM).subtypeL.continuous.tendsto 0).comp hV
    rw [map_zero] at h
    exact h
  obtain ⟨b,hb,hx⟩ := Normal.represent hM x
  obtain ⟨D,hD,hΔ⟩ := Green.exists_smooth_laplacian hM hb
  have hB (j : ℕ) :
      Normal.B hM (Y j) x =
        -⟪(Normal.embed hM (Y j)).val, surfaceL2 hM D hD.continuous⟫_ℝ -
        (n:ℝ)/2 * ⟪Normal.embed hM (Y j), Normal.embed hM x⟫_ℝ := by
    obtain ⟨a,ha,hy⟩ := Normal.represent hM (Y j)
    rw [Normal.B_apply]
    have ha' : Normal.grad hM (Y j) = surfaceGradientL2 hM a (ha.of_le (by simp)) := by
      change (Y j).val.snd = _
      rw [hy, smoothPair_snd]
    have hb' : Normal.grad hM x = surfaceGradientL2 hM b (hb.of_le (by simp)) := by
      change x.val.snd = _
      rw [hx, smoothPair_snd]
    have hv' : (Normal.embed hM (Y j)).val = surfaceL2 hM a ha.continuous := by
      change (Y j).val.fst = _
      rw [hy, smoothPair_fst]
    rw [ha', hb', hv', Green.inner_gradient_eq_laplacian hM ha hb hD hΔ]
  have hBlim : Tendsto (fun j => Normal.B hM (Y j) x) atTop (𝓝 0) := by
    have h₁ := hV'.inner (𝕜:=ℝ) (tendsto_const_nhds (x := surfaceL2 hM D hD.continuous))
    have h₂ := hV.inner (𝕜:=ℝ) (tendsto_const_nhds (x := Normal.embed hM x))
    apply Tendsto.congr' (Eventually.of_forall fun j => (hB j).symm)
    simpa using h₁.neg.sub (h₂.const_mul ((n:ℝ)/2))
  have hCross (j : ℕ) : Normal.B hM (Y j) (Y j) ≤ Normal.B hM (Y j) x := by
    let s := chargeApproxParameter j
    have he := Normal.P_add_R hM hn s x
    have hh := Normal.B_cross hM hn (chargeApproxParameter_pos j) x
    change Normal.B hM (Y j) (Normal.R hM hn s x) ≥ 0 at hh
    calc
      _ ≤ Normal.B hM (Y j) (Y j) + Normal.B hM (Y j) (Normal.R hM hn s x) :=
        le_add_of_nonneg_right hh
      _ = _ := by rw [← map_add, show Y j + Normal.R hM hn s x = x from he]
  have hB0 : Tendsto (fun j => Normal.B hM (Y j) (Y j)) atTop (𝓝 0) :=
    squeeze_zero (fun j => Normal.B_nonneg hM hn _) hCross hBlim
  have hSq : Tendsto (fun j => ‖Y j‖^2) atTop (𝓝 0) := by
    have h := hB0.add ((hV.norm.pow 2).const_mul (1+(n:ℝ)/2))
    apply Tendsto.congr' (Eventually.of_forall fun j => (Normal.B_norm hM (Y j)).symm)
    simpa using h
  have hNorm : Tendsto (fun j => ‖Y j‖) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
    rw [Real.sqrt_zero] at h
    apply h.congr
    intro j
    exact Real.sqrt_sq (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hNorm

theorem normal_R_large_graph (hM : Hypersurface M) (hn : 0<n) (x : Normal.testSpace hM) :
    Tendsto (fun j => Normal.R hM hn (chargeApproxParameter j) x) atTop (𝓝 x) := by
  have h := tendsto_const_nhds (x := x) |>.sub (normal_P_large_graph hM hn x)
  apply Tendsto.congr' (Eventually.of_forall fun j => ?_) (by simpa using h)
  exact (eq_sub_of_add_eq ((add_comm _ _).trans (Normal.P_add_R hM hn (chargeApproxParameter j) x))).symm

/-- Smooth centered physical charges are approximated by actual smooth
harmonic normal pairs on the same fixed chambers, with strong intrinsic
L² convergence of both the value and the gradient. -/
theorem exists_centered_smooth_charge_approx
    (hM : Hypersurface M) (hn : 0<n)
    {b : E (n+2) → ℝ} (hb : ContDiff ℝ ∞ b)
    (hmean : ∫ q, b q ∂surfaceMeasure M = 0) :
    ∃ (a B : ℕ → E (n+2) → ℝ)
      (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hB : ∀ j, ContDiff ℝ ∞ (B j)),
      (∀ j, Normal.IsNormalPair hM (surfaceL2 hM (a j) (ha j).continuous)
        (surfaceL2 hM (B j) (hB j).continuous)) ∧
      Tendsto (fun j => surfaceL2 hM (B j) (hB j).continuous) atTop
        (𝓝 (surfaceL2 hM b hb.continuous)) ∧
      Tendsto (fun j => surfaceGradientL2 hM (B j) ((hB j).of_le (by simp))) atTop
        (𝓝 (surfaceGradientL2 hM b (hb.of_le (by simp)))) := by
  let v := surfaceL2 hM b hb.continuous
  have hv : v ∈ centered hM := by
    rw [centered_iff]
    change ⟪surfaceL2 hM b hb.continuous, surfaceL2 hM (fun _=>1) continuous_const⟫_ℝ = 0
    rw [inner_surfaceL2]
    simpa [surfaceInner] using hmean
  obtain ⟨x,hx⟩ := Normal.realize hM ⟨v,hv⟩ hb rfl
  have hx' := Normal.repr_of_value hM x hb (congrArg Subtype.val hx)
  let Y := fun j => Normal.P hM hn (chargeApproxParameter j) x
  let Z := fun j => Normal.R hM hn (chargeApproxParameter j) x
  choose A hA hAY using fun j => Normal.represent hM (Y j)
  choose B hB hBZ using fun j => Normal.represent hM (Z j)
  let a := fun j q => chargeApproxParameter j * A j q
  have ha (j : ℕ) : ContDiff ℝ ∞ (a j) := contDiff_const.mul (hA j)
  refine ⟨a,B,ha,hB,?_,?_,?_⟩
  · intro j
    let s := chargeApproxParameter j
    have hs := chargeApproxParameter_pos j
    have hA' : (Normal.embed hM (Y j)).val = surfaceL2 hM (A j) (hA j).continuous := by
      change (Y j).val.fst = _
      rw [hAY j, smoothPair_fst]
    have hB' : (Normal.embed hM (Z j)).val = surfaceL2 hM (B j) (hB j).continuous := by
      change (Z j).val.fst = _
      rw [hBZ j, smoothPair_fst]
    rw [surfaceL2_mul hM (hA j).continuous, ←hA', ←hB', Normal.embed_P hM hn hs, Normal.embed_R hM hn hs]
    -- Actual graph, with simultaneous dilation of potential and charge.
    change IsNormalPair hM (s • ((inverseNormal hM).P s (Normal.embed hM x)).val)
      (s • ((inverseNormal hM).flux s (Normal.embed hM x)).val)
    let T := inverseNormal hM
    let v := Normal.embed hM x
    refine ⟨s • T.flux s v,rfl,?_⟩
    rw [map_smul]
    change s • T.P s v = _
    rw [map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  · have h := ((fstL M).continuous.tendsto x.val).comp
        ((testSpace hM).subtypeL.continuous.tendsto x |>.comp (normal_R_large_graph hM hn x))
    have hTarget : x.val.fst = surfaceL2 hM b hb.continuous := by rw [hx',smoothPair_fst]
    rw [show fstL M x.val = _ from hTarget] at h
    apply h.congr'
    exact Eventually.of_forall fun j => by
      change (Z j).val.fst = _
      rw [hBZ j,smoothPair_fst]
  · have h := (Normal.grad hM).continuous.tendsto x |>.comp (normal_R_large_graph hM hn x)
    have hTarget : Normal.grad hM x = surfaceGradientL2 hM b (hb.of_le (by simp)) := by
      change x.val.snd = _
      rw [hx', smoothPair_snd]
    rw [hTarget] at h
    apply h.congr'
    exact Eventually.of_forall fun j => by
      change (Z j).val.snd = _
      rw [hBZ j,smoothPair_snd]

end YauGap.Limit
