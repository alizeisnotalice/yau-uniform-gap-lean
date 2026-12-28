module

public import YauGap.Hodge.CoordinateTrace

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)}

theorem surfaceTangent_position_zero (hM : Hypersurface M) {q : LocalAmbient n}
    (hq : q ∈ M) : surfaceTangent M q q=0 := by
  obtain ⟨U,X,hP,x,hx,rfl⟩ := hM.2.2.2.1 q hq
  have hU : ∀ᶠ y in 𝓝 x, y ∈ U := hP.1.mem_nhds hx
  have hs : ∀ᶠ y in 𝓝 x, ‖X y‖=1 :=
    hU.mono fun y hy => hM.2.2.1 _ (Area.patch_image_subset hP Subset.rfl ⟨y,hy,rfl⟩)
  rw [surfaceTangent_eq_chart hP hx]
  exact tangentProjection_position_eq_zero
    ((hP.2.1.contDiffAt (hP.1.mem_nhds hx)).differentiableAt (by simp)) hs

theorem surfaceTangent_norm_le (hM : Hypersurface M) {q : LocalAmbient n}
    (hq : q ∈ M) (z : LocalAmbient n) : ‖surfaceTangent M q z‖ ≤ ‖z‖ := by
  obtain ⟨U,X,hP,x,hx,rfl⟩ := hM.2.2.2.1 q hq
  rw [surfaceTangent_eq_chart hP hx]
  exact Submodule.norm_starProjection_apply_le _ _

theorem surfaceTangent_radialRoundGradient (hM : Hypersurface M) {q : LocalAmbient n}
    (hq : q ∈ M) (f : LocalAmbient n → ℝ) :
    surfaceTangent M q (radialTangentField (gradient f) q) = surfaceGradient M f q := by
  rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one (hM.2.2.1 q hq),
    roundProjection,map_sub,map_smul,surfaceTangent_position_zero hM hq,smul_zero,sub_zero]
  rfl

/-- The norm of a tangential gradient difference is controlled by the actual
H¹ one-form trace, with no curvature hypothesis on the fixed surface. -/
theorem gradient_trace_bound_of_radial (hM : Hypersurface M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : LocalAmbient n → ℝ) (hf : ContDiff ℝ ∞ f),
      ‖surfaceGradientL2 hM f (hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞))‖ ≤
        C*‖oneFormJetL2 (gradient f) (smooth_gradient_contDiff hf)‖ := by
  obtain ⟨C,hCp,hCb⟩ := tangentComponent_trace_bound hM
  refine ⟨Real.sqrt (n+2)*C,by positivity,fun f hf => ?_⟩
  let V := gradient f
  let hV := smooth_gradient_contDiff hf
  have hI (i : Fin (n+2)) : Integrable (fun x => (tangentComponent V i x)^2) (surfaceMeasure M) :=
    integrable_surface_of_continuous hM ((contDiff_tangentComponent hV i).continuous.pow 2)
  have hLE : dirichletEnergy M f ≤
      ∑ i : Fin (n+2), surfaceMass M (tangentComponent V i) := by
    unfold dirichletEnergy surfaceMass
    rw [← integral_finsetSum _ (fun i _ => hI i)]
    apply integral_mono_ae (integrable_surfaceGradient_sq hM (hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)))
      (integrable_finsetSum _ (fun i _ => hI i))
    filter_upwards [ae_restrict_mem (μ := (μHE[n] : Measure (LocalAmbient n))) hM.1.measurableSet]
      with q hq
    change ‖surfaceGradient M f q‖^2 ≤ ∑ i, (tangentComponent V i q)^2
    rw [← surfaceTangent_radialRoundGradient hM hq]
    simp_rw [tangentComponent_eq V _ (hM.2.2.1 q hq)]
    have he := (EuclideanSpace.basisFun (Fin (n+2)) ℝ).sum_sq_inner_right (radialTangentField V q)
    change (∑ i, ⟪coordinateVector i,radialTangentField V q⟫_ℝ^2) = _ at he
    rw [he]
    exact pow_le_pow_left₀ (norm_nonneg _) (surfaceTangent_norm_le hM hq _) 2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [surfaceGradientL2_norm_sq,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  refine hLE.trans ?_
  have hh (i : Fin (n+2)) : surfaceMass M (tangentComponent V i) ≤
      C^2*‖oneFormJetL2 V hV‖^2 := by
    rw [← surfaceL2_norm_sq hM (contDiff_tangentComponent hV i).continuous]
    have h := pow_le_pow_left₀ (norm_nonneg _) (hCb V hV i) 2
    rwa [mul_pow] at h
  calc
    _ ≤ ∑ _i : Fin (n+2), C^2*‖oneFormJetL2 V hV‖^2 := Finset.sum_le_sum fun i _ => hh i
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring


/-- A convergent round scalar Laplace load forces strong convergence of the
intrinsic gradients on every fixed smooth interface. -/
theorem cauchy_surfaceGradient_of_laplace {A : ℕ → SmoothSphereTests n}
    (hM : Hypersurface M) (hn : 0 < n)
    (hA : CauchySeq (fun i => roundLaplaceLinear n (A i))) :
    CauchySeq (fun i => surfaceGradientL2 hM (A i).val ((A i).property.of_le (by simp : (1:ℕ∞ω) ≤ ∞))) := by
  obtain ⟨C,hCp,hCb⟩ := gradient_trace_bound_of_radial hM
  let m := Real.sqrt ((sphereVolume n).real univ)
  have hm : 0 < m := Real.sqrt_pos.mpr (sphereVolume_mass_pos n)
  let G := fun i => surfaceGradientL2 hM (A i).val ((A i).property.of_le (by simp : (1:ℕ∞ω) ≤ ∞))
  let D := fun i => roundLaplaceLinear n (A i)
  have hpair (i j : ℕ) : ‖G i-G j‖ ≤ C*m*‖D i-D j‖ := by
    have h := hCb (A i-A j).val (A i-A j).property
    have hB := norm_oneFormJetL2_gradient_le hn (A i-A j)
    have he : surfaceGradientL2 hM (A i-A j).val ((A i-A j).property.of_le (by simp : (1:ℕ∞ω) ≤ ∞)) = G i-G j :=
      surfaceGradientL2_sub hM ((A i).property.of_le (by simp : (1:ℕ∞ω) ≤ ∞)) ((A j).property.of_le (by simp : (1:ℕ∞ω) ≤ ∞))
    rw [he] at h
    rw [map_sub] at hB
    exact (h.trans (mul_le_mul_of_nonneg_left hB hCp)).trans_eq (by dsimp [m,D];ring)
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hA (ε/(C*m+1)) (by positivity)
  refine ⟨N,fun i hi j hj => ?_⟩
  rw [dist_eq_norm]
  have hh := hN i hi j hj
  rw [dist_eq_norm] at hh
  change ‖D i-D j‖ < ε/(C*m+1) at hh
  have hb := (lt_div_iff₀ (show 0 < C*m+1 by positivity)).mp hh
  exact (hpair i j).trans_lt (by nlinarith only [hb,norm_nonneg (D i-D j)])

end

end YauGap.Hodge
