module

public import YauGap.Definitions
public import YauGap.Geometry.LocalImmersion
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter Set

namespace YauGap

variable {n : ℕ}

/-- The unit sphere of a linear hyperplane, as a set in the ambient space. -/
def hyperplaneSphere (W : Submodule ℝ (E (n + 2))) : Set (E (n + 2)) :=
  {x | x ∈ W ∧ ‖x‖ = 1}

private theorem hyperplaneSphere_eq_image (W : Submodule ℝ (E (n + 2))) :
    hyperplaneSphere W = W.subtypeL '' Metric.sphere (0 : W) 1 := by
  ext x
  constructor
  · rintro ⟨hx, hnorm⟩
    exact ⟨⟨x, hx⟩, by simpa [Metric.mem_sphere, dist_zero_right] using hnorm, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w.property, ?_⟩
    change ‖w‖ = 1
    simpa only [Metric.mem_sphere, dist_zero_right] using hw

theorem isCompact_hyperplaneSphere (W : Submodule ℝ (E (n + 2))) :
    IsCompact (hyperplaneSphere W) := by
  rw [hyperplaneSphere_eq_image]
  exact (isCompact_sphere (0 : W) 1).image W.subtypeL.continuous

theorem isConnected_hyperplaneSphere (W : Submodule ℝ (E (n + 2)))
    (hW : Module.finrank ℝ W = n + 1) (hn : 0 < n) :
    IsConnected (hyperplaneSphere W) := by
  rw [hyperplaneSphere_eq_image]
  have hdim : 1 < Module.rank ℝ W := by
    rw [← Module.finrank_eq_rank, hW]
    exact_mod_cast (show 1 < n + 1 by omega)
  exact (isConnected_sphere hdim (0 : W) zero_le_one).image _ W.subtypeL.continuous.continuousOn

/-- A hemisphere is a smooth regular graph over the unit ball of the tangent hyperplane. -/
theorem exists_patch_hyperplaneSphere (W : Submodule ℝ (E (n + 2)))
    (hW : Module.finrank ℝ W = n + 1) {x : E (n + 2)} (hx : x ∈ hyperplaneSphere W) :
    ∃ U X, Patch (hyperplaneSphere W) U X ∧ x ∈ X '' U := by
  let p : W := ⟨x, hx.1⟩
  have hp : ‖p‖ = 1 := hx.2
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  let : Fact (Module.finrank ℝ W = n + 1) := ⟨hW⟩
  let T : Submodule ℝ W := (ℝ ∙ p)ᗮ
  have hT : Module.finrank ℝ T = n := Submodule.finrank_orthogonal_span_singleton hp0
  let A : E n ≃L[ℝ] T := ContinuousLinearEquiv.ofFinrankEq
    (by rw [finrank_euclideanSpace_fin, hT])
  let L : E n →L[ℝ] W := T.subtypeL.comp (A : E n →L[ℝ] T)
  let U : Set (E n) := {u | ‖L u‖ < 1}
  let Z (u : E n) : W := Real.sqrt (1 - ‖L u‖ ^ 2) • p + L u
  let X : E n → E (n + 2) := W.subtypeL ∘ Z
  let B : E (n + 2) →L[ℝ] E n :=
    (A.symm : T →L[ℝ] E n).comp (T.orthogonalProjectionOnto.comp W.orthogonalProjectionOnto)
  let V : Set (E (n + 2)) := {w | 0 < ⟪x, w⟫_ℝ}
  have hU : IsOpen U := isOpen_lt L.continuous.norm continuous_const
  have hL (u : E n) : ⟪p, L u⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (A u).property
  have hproj : T.orthogonalProjectionOnto p = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero p
  have hleft : Function.LeftInverse B X := by
    intro u
    change A.symm (T.orthogonalProjectionOnto (W.orthogonalProjectionOnto (Z u : E (n + 2)))) = u
    rw [W.orthogonalProjectionOnto_mem_subspace_eq_self]
    simp only [Z, map_add, map_smul, hproj, smul_zero, zero_add]
    change A.symm (T.orthogonalProjectionOnto (A u : W)) = u
    rw [T.orthogonalProjectionOnto_mem_subspace_eq_self, A.symm_apply_apply]
  have hcont : Continuous X := W.subtypeL.continuous.comp
    (((Real.continuous_sqrt.comp (continuous_const.sub (L.continuous.norm.pow 2))).smul
      continuous_const).add L.continuous)
  have hsmooth (u : E n) (hu : u ∈ U) : ContDiffAt ℝ ∞ X u := by
    have hpos : 0 < 1 - ‖L u‖ ^ 2 := by
      change ‖L u‖ < 1 at hu
      nlinarith [norm_nonneg (L u)]
    have hscalar : ContDiffAt ℝ ∞ (fun v => 1 - ‖L v‖ ^ 2) u :=
      contDiffAt_const.sub (L.contDiff.contDiffAt.norm_sq ℝ)
    have hZ : ContDiffAt ℝ ∞ Z u :=
      (((Real.contDiffAt_sqrt hpos.ne').comp u hscalar).smul contDiffAt_const).add L.contDiff.contDiffAt
    exact W.subtypeL.contDiff.contDiffAt.comp u hZ
  refine ⟨U, X, ⟨hU, fun u hu => (hsmooth u hu).contDiffWithinAt, ?_, ?_, V, ?_, ?_⟩, ?_⟩
  · intro u hu
    have hd := (hsmooth u hu).differentiableAt (by simp)
    have hBX : B ∘ X = id := funext hleft
    have hc := B.fderiv_comp_left hd
    rw [hBX, fderiv_id] at hc
    intro a b hab
    have ha := DFunLike.congr_fun hc a
    have hb := DFunLike.congr_fun hc b
    change a = B (fderiv ℝ X u a) at ha
    change b = B (fderiv ℝ X u b) at hb
    rw [ha, hb, hab]
  · exact (Topology.IsEmbedding.of_leftInverse hleft B.continuous hcont).comp
      Topology.IsEmbedding.subtypeVal
  · exact isOpen_lt continuous_const (innerSL ℝ x).continuous
  · ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      change ‖L u‖ < 1 at hu
      have hpos : 0 < 1 - ‖L u‖ ^ 2 := by nlinarith [norm_nonneg (L u)]
      have hnormsq : ‖Z u‖ ^ 2 = 1 := by
        dsimp only [Z]
        rw [norm_add_sq_real, real_inner_smul_left p (L u), hL, mul_zero, mul_zero, add_zero,
          norm_smul _ p, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hp, mul_one,
          Real.sq_sqrt hpos.le]
        ring
      refine ⟨⟨(Z u).property, ?_⟩, ?_⟩
      · change ‖Z u‖ = 1
        nlinarith [norm_nonneg (Z u)]
      · change 0 < ⟪p, Z u⟫_ℝ
        dsimp only [Z]
        rw [inner_add_right p, real_inner_smul_right p p, hL, real_inner_self_eq_norm_sq,
          hp, one_pow, mul_one, add_zero]
        exact Real.sqrt_pos.2 hpos
    · rintro ⟨⟨hy, hnorm⟩, hhemi⟩
      let w : W := ⟨y, hy⟩
      let a : ℝ := ⟪p, w⟫_ℝ
      have ha : 0 < a := hhemi
      let z : W := w - a • p
      have hz : z ∈ T := by
        apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        change ⟪p, w - a • p⟫_ℝ = 0
        rw [inner_sub_right p, real_inner_smul_right p p, real_inner_self_eq_norm_sq, hp,
          one_pow, mul_one]
        exact sub_self a
      have hw : w = a • p + z := by simp [z, add_sub_cancel]
      have hsq : 1 = a ^ 2 + ‖z‖ ^ 2 := by
        have hnormw : ‖w‖ = 1 := hnorm
        have hz' : ⟪p, z⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hz
        calc
          1 = ‖w‖ ^ 2 := by rw [hnormw, one_pow]
          _ = a ^ 2 + ‖z‖ ^ 2 := by
            conv_lhs => rw [hw]
            rw [norm_add_sq_real, real_inner_smul_left p z, hz', mul_zero, mul_zero, add_zero,
              norm_smul _ p, Real.norm_eq_abs, abs_of_pos ha, hp, mul_one]
      let u := A.symm ⟨z, hz⟩
      have hLu : L u = z := by simp [L, u]
      refine ⟨u, ?_, ?_⟩
      · change ‖L u‖ < 1
        rw [hLu]
        nlinarith [sq_pos_of_pos ha, norm_nonneg z]
      · change ((Z u : W) : E (n + 2)) = (w : E (n + 2))
        suffices h : Z u = w by exact congrArg W.subtypeL h
        have hrad : 1 - ‖z‖ ^ 2 = a ^ 2 := by linarith
        dsimp only [Z]
        rw [hLu, hrad, Real.sqrt_sq ha.le]
        exact hw.symm
  · refine ⟨0, ?_, ?_⟩
    · change ‖L 0‖ < 1
      simp
    · change ((Z 0 : W) : E (n + 2)) = (p : E (n + 2))
      suffices h : Z 0 = p by exact congrArg W.subtypeL h
      simp [Z]

/-- Every regular patch of a hyperplane section of the unit sphere has zero spherical
mean curvature. The normal trace is contained in the hyperplane and orthogonal to
the chart differential, hence radial. -/
theorem minimal_hyperplaneSphere (W : Submodule ℝ (E (n + 2)))
    (hW : Module.finrank ℝ W = n + 1) : Minimal (hyperplaneSphere W) := by
  intro U X hpatch u hu
  rcases hpatch with ⟨hU, hX, himm, _, V, _, himage⟩
  have hmem (v : E n) (hv : v ∈ U) : X v ∈ hyperplaneSphere W := by
    have h : X v ∈ X '' U := ⟨v, hv, rfl⟩
    rw [himage] at h
    exact h.1
  have hnear : ∀ᶠ v in 𝓝 u, X v ∈ hyperplaneSphere W := by
    filter_upwards [hU.mem_nhds hu] with v hv
    exact hmem v hv
  have hnorm : ∀ᶠ v in 𝓝 u, ‖X v‖ = 1 := hnear.mono fun _ hv => hv.2
  have h2 : ContDiffAt ℝ 2 X u := (hX.contDiffAt (hU.mem_nhds hu)).of_le (by simp)
  have hd : DifferentiableAt ℝ X u := h2.differentiableAt (by norm_num)
  have hproj : (W.starProjection ∘ X) =ᶠ[𝓝 u] X := hnear.mono fun _ hv =>
    Submodule.starProjection_eq_self_iff.mpr hv.1
  have hfirst (a : E n) : fderiv ℝ X u a ∈ W := by
    apply Submodule.starProjection_eq_self_iff.mp
    exact DFunLike.congr_fun ((W.starProjection.fderiv_comp_left hd).symm.trans hproj.fderiv_eq) a
  have hsecond (a b : E n) : fderiv ℝ (fderiv ℝ X) u a b ∈ W := by
    apply Submodule.starProjection_eq_self_iff.mp
    let v : Fin 2 → E n := Fin.cons a (fun _ => b)
    have hh := W.starProjection.iteratedFDeriv_comp_left h2 (i := 2) (by norm_num)
    have he := DFunLike.congr_fun hh v
    change iteratedFDeriv ℝ 2 (W.starProjection ∘ X) u v =
      W.starProjection (iteratedFDeriv ℝ 2 X u v) at he
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hproj.fderiv.fderiv_eq] at he
    exact he.symm
  let p : W := ⟨X u, (hmem u hu).1⟩
  have hp : ‖p‖ = 1 := (hmem u hu).2
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  let : Fact (Module.finrank ℝ W = n + 1) := ⟨hW⟩
  let T : Submodule ℝ W := (ℝ ∙ p)ᗮ
  have hT : Module.finrank ℝ T = n := Submodule.finrank_orthogonal_span_singleton hp0
  let R := LinearMap.range (fderiv ℝ X u).toLinearMap
  have hR : R = T.map W.subtype := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨a, rfl⟩
      exact ⟨⟨_, hfirst a⟩, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (Geometry.inner_position_derivative_eq_zero hd hnorm a), rfl⟩
    · rw [Submodule.finrank_map_subtype_eq, hT, LinearMap.finrank_range_of_inj (himm u hu),
        finrank_euclideanSpace_fin]
  have hRle : R ≤ W := by
    rintro _ ⟨a, rfl⟩
    exact hfirst a
  have hcontract : contract X u X ∈ W := by
    unfold contract
    apply W.sum_mem
    intro i _
    apply W.sum_mem
    intro j _
    exact W.smul_mem _ (hsecond _ _)
  have htrace : normalTrace X u ∈ W :=
    W.sub_mem hcontract (hRle (Submodule.starProjection_apply_mem _ _))
  let z := normalTrace X u - ⟪normalTrace X u, X u⟫_ℝ • X u
  have hzW : z ∈ W := W.sub_mem htrace (W.smul_mem _ p.property)
  have hzP : ⟪X u, z⟫_ℝ = 0 := by
    change ⟪X u, normalTrace X u - ⟪normalTrace X u, X u⟫_ℝ • X u⟫_ℝ = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, (hmem u hu).2,
      one_pow, mul_one, real_inner_comm (X u), sub_self]
  have hzR : z ∈ R := by
    rw [hR]
    exact ⟨⟨z, hzW⟩, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hzP, rfl⟩
  have hzN : ⟪normalTrace X u, z⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero (contract X u X) z hzR
  have hzz : ⟪z, z⟫_ℝ = 0 := by
    change ⟪normalTrace X u - ⟪normalTrace X u, X u⟫_ℝ • X u, z⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left, hzN, hzP, mul_zero, sub_zero]
  exact inner_self_eq_zero.mp hzz

theorem hypersurface_hyperplaneSphere (W : Submodule ℝ (E (n + 2)))
    (hW : Module.finrank ℝ W = n + 1) (hn : 0 < n) :
    Hypersurface (hyperplaneSphere W) :=
  ⟨isCompact_hyperplaneSphere W, isConnected_hyperplaneSphere W hW hn, fun _ hx => hx.2,
    fun _ hx => exists_patch_hyperplaneSphere W hW hx, minimal_hyperplaneSphere W hW⟩

/-- The coordinate equator with normal equal to the first standard basis vector. -/
def equator (n : ℕ) : Set (E (n + 2)) :=
  hyperplaneSphere (ℝ ∙ EuclideanSpace.basisFun (Fin (n + 2)) ℝ 0)ᗮ

theorem mem_equator_iff (x : E (n + 2)) :
    x ∈ equator n ↔ x 0 = 0 ∧ ‖x‖ = 1 := by
  change x ∈ (ℝ ∙ EuclideanSpace.basisFun (Fin (n + 2)) ℝ 0)ᗮ ∧ ‖x‖ = 1 ↔ _
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.basisFun_inner]

theorem hypersurface_equator (n : ℕ) (hn : 0 < n) : Hypersurface (equator n) := by
  apply hypersurface_hyperplaneSphere _ _ hn
  let : Fact (Module.finrank ℝ (E (n + 2)) = (n + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  apply Submodule.finrank_orthogonal_span_singleton
  exact (EuclideanSpace.basisFun (Fin (n + 2)) ℝ).toBasis.ne_zero 0

end YauGap
