module

public import YauGap.Hodge.TraceGradient
public import YauGap.Resolvent.Graph

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Resolvent

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)}

/-- Actual Hodge decomposition with a scalar potential whose fixed-interface
trace lies in the closure of the intrinsic H¹ graph. The same smooth Poisson
approximants converge strongly both in the whole-sphere H¹ jet and the
intrinsic trace graph. -/
theorem exists_hodge_decomposition_trace {V : LocalAmbient n → LocalAmbient n}
    (hM : Hypersurface M) (hn : 0 < n) (hV : ContDiff ℝ ∞ V) :
    ∃ (p : sphereMeanZeroSpace n) (z : OneFormJetL2 n) (T : graphClosure hM),
      z ∈ oneFormH1 n ∧
      sphereGradientVolume n p + oneFormValueL2 n z = oneFormValueL2 n (oneFormJetL2 V hV) ∧
      ‖z‖^2 ≤ ∫ q, exteriorEnergy V q ∂sphereVolume n ∧
      (∀ φ : LocalAmbient n → ℝ, ContDiff ℝ ∞ φ →
        (∫ q, ⟪roundGradient φ q, oneFormValueL2 n z q⟫_ℝ ∂sphereVolume n) = 0) ∧
      T.val.fst = sphereJetTrace hM p ∧
      ∃ A : ℕ → SmoothSphereTests n,
        ∃ hW : ∀ j, ContDiff ℝ ∞ (fun q => V q-gradient (A j).val q),
          Tendsto (fun j => oneFormJetL2 (fun q => V q-gradient (A j).val q) (hW j)) atTop (𝓝 z) ∧
          Tendsto (fun j => centeredSphereJetIn n (centerSphereTest (A j).val (A j).property)) atTop (𝓝 p) ∧
          Tendsto (fun j => smoothGraphVector hM (centerSphereTest (A j).val (A j).property).val.val
            (centerSphereTest (A j).val (A j).property).val.property) atTop (𝓝 T) := by
  obtain ⟨A,hW,z,hz,hLim,hA,hNorm,hOrth⟩ := exists_coexact_h1_limit hn hV
  let P := fun j => centeredSphereJetIn n (centerSphereTest (A j).val (A j).property)
  let W := fun j q => V q - gradient (A j).val q
  let Z := fun j => oneFormJetL2 (W j) (hW j)
  let u := oneFormValueL2 n (oneFormJetL2 V hV)
  have hSum (j : ℕ) : sphereGradientVolume n (P j) = u - oneFormValueL2 n (Z j) := by
    apply Lp.ext
    have hS : ∀ᵐ q ∂sphereVolume n, q ∈ Metric.sphere (0 : LocalAmbient n) 1 := by
      rw [sphereVolume_eq_hausdorff_restrict]
      exact ae_restrict_mem isClosed_sphere.measurableSet
    filter_upwards [sphereGradientVolume_smooth_ae (A j).val (A j).property,
      oneFormValueL2_smooth_ae hV, oneFormValueL2_smooth_ae (hW j),
      Lp.coeFn_sub u (oneFormValueL2 n (Z j)), hS] with q hGrad hVq hWq hSub hq
    have hq1 : ‖q‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hq
    rw [hSub, Pi.sub_apply]
    change sphereGradientVolume n (P j) q = u q - oneFormValueL2 n (Z j) q
    rw [hGrad, hVq, hWq, radialTangentField_sub]
    change roundGradient (A j).val q =
      radialTangentField V q - (radialTangentField V q - radialTangentField (gradient (A j).val) q)
    rw [sub_sub_cancel, radialTangentField, radialRetraction_eq_self_of_norm_eq_one hq1]
    rfl
  have hGZ : Tendsto (fun j => oneFormValueL2 n (Z j)) atTop (𝓝 (oneFormValueL2 n z)) :=
    ((oneFormValueL2 n).continuous.tendsto z).comp hLim
  have hL := (tendsto_const_nhds (x := u)).sub hGZ
  obtain ⟨p, hpLim, hp⟩ := exists_centeredJet_limit_of_tendsto_gradients
    (hL.congr (fun j => (hSum j).symm))
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete (cauchy_surfaceGradient_of_laplace hM hn hA.cauchySeq)
  let S := fun j => centerSphereTest (A j).val (A j).property
  let X := fun j => smoothGraphVector hM (S j).val.val (S j).val.property
  have hTrace : Tendsto (fun j => surfaceL2 hM (S j).val.val (SmoothSphereTests.smooth (S j).val).continuous)
      atTop (𝓝 (sphereJetTrace hM p)) := by
    refine (((sphereJetTrace hM).continuous.tendsto p).comp hpLim).congr ?_
    intro j
    exact sphereJetTrace_centered_of_hypersurface hM (S j)
  have hTraceGrad : Tendsto (fun j => surfaceGradientL2 hM (S j).val.val
      ((SmoothSphereTests.smooth (S j).val).of_le (by simp : (1:ℕ∞ω) ≤ ∞))) atTop (𝓝 g) := by
    refine hg.congr ?_
    intro j
    apply Lp.ext
    filter_upwards [surfaceGradientL2_ae hM (A j).val ((A j).property.of_le (by simp : (1:ℕ∞ω) ≤ ∞)),
      surfaceGradientL2_ae hM (S j).val.val ((SmoothSphereTests.smooth (S j).val).of_le (by simp : (1:ℕ∞ω) ≤ ∞))]
      with q h₁ h₂
    rw [h₁,h₂]
    exact (surfaceGradient_sub_const (A j).val _ q).symm
  let t : PairL2 M := WithLp.toLp 2 (sphereJetTrace hM p,g)
  have hT : Tendsto (fun j => (X j).val) atTop (𝓝 t) :=
    ((WithLp.prod_continuous_toLp 2 (ScalarL2 M) (VectorL2 M)).tendsto (sphereJetTrace hM p,g)).comp
      (hTrace.prodMk_nhds hTraceGrad)
  have ht : t ∈ graphClosure hM :=
    (smoothGraph hM).isClosed_topologicalClosure.mem_of_tendsto hT
      (Eventually.of_forall fun j => (X j).property)
  let T : graphClosure hM := ⟨t,ht⟩
  refine ⟨p,z,T,hz,by rw [hp,sub_add_cancel],hNorm,hOrth,rfl,A,hW,hLim,hpLim,?_⟩
  exact tendsto_subtype_rng.mpr hT

end

end YauGap.Hodge
