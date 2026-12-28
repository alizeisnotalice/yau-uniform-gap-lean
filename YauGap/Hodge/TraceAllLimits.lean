module

public import YauGap.Hodge.TraceField

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Resolvent

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)}

theorem exists_hodge_decomposition_all_limits {V : LocalAmbient n → LocalAmbient n}
    (hM : Hypersurface M) (hn : 0 < n) (hV : ContDiff ℝ ∞ V) :
    ∃ (p : sphereMeanZeroSpace n) (z : OneFormJetL2 n) (T : graphClosure hM) (η : VectorL2 M),
      z ∈ oneFormH1 n ∧
      sphereGradientVolume n p + oneFormValueL2 n z = oneFormValueL2 n (oneFormJetL2 V hV) ∧
      ‖z‖^2 ≤ ∫ q, exteriorEnergy V q ∂sphereVolume n ∧
      (∀ φ : LocalAmbient n → ℝ, ContDiff ℝ ∞ φ →
        (∫ q, ⟪roundGradient φ q, oneFormValueL2 n z q⟫_ℝ ∂sphereVolume n) = 0) ∧
      T.val.fst = sphereJetTrace hM p ∧ T.val.snd+η = surfaceTangentFieldL2 hM V hV ∧
      ∃ A : ℕ → SmoothSphereTests n,
        ∃ hW : ∀ j, ContDiff ℝ ∞ (fun q => V q-gradient (A j).val q),
          Tendsto (fun j => oneFormJetL2 (fun q => V q-gradient (A j).val q) (hW j)) atTop (𝓝 z) ∧
          Tendsto (fun j => surfaceTangentFieldL2 hM (fun q => V q-gradient (A j).val q) (hW j))
            atTop (𝓝 η) ∧
          Tendsto (fun j => centeredSphereJetIn n (centerSphereTest (A j).val (A j).property)) atTop (𝓝 p) ∧
          Tendsto (fun j => smoothGraphVector hM (centerSphereTest (A j).val (A j).property).val.val
            (centerSphereTest (A j).val (A j).property).val.property) atTop (𝓝 T) := by
  obtain ⟨p,z,T,hz,hDecomp,hNorm,hOrth,hTr,A,hW,hLim,hP,hGraph⟩ :=
    exists_hodge_decomposition_trace hM hn hV
  let η := surfaceTangentFieldL2 hM V hV-T.val.snd
  refine ⟨p,z,T,η,hz,hDecomp,hNorm,hOrth,hTr,by dsimp [η]; abel,A,hW,hLim,?_,hP,hGraph⟩
  let S := fun j => centerSphereTest (A j).val (A j).property
  let X := fun j => smoothGraphVector hM (S j).val.val (S j).val.property
  let P := (WithLp.sndL 2 ℝ (ScalarL2 M) (VectorL2 M)).comp (graphClosure hM).subtypeL
  have hG := (P.continuous.tendsto T).comp hGraph
  have hη := (tendsto_const_nhds (x := surfaceTangentFieldL2 hM V hV)).sub hG
  refine hη.congr ?_
  intro j
  rw [surfaceTangentFieldL2_sub hM hV (smooth_gradient_contDiff (A j).property),
    surfaceTangentFieldL2_gradient hM (A j).property]
  change surfaceTangentFieldL2 hM V hV -
    surfaceGradientL2 hM (S j).val.val ((SmoothSphereTests.smooth (S j).val).of_le
      (by simp : (1:ℕ∞ω) ≤ ∞)) =
    surfaceTangentFieldL2 hM V hV - surfaceGradientL2 hM (A j).val
      ((A j).property.of_le (by simp : (1:ℕ∞ω) ≤ ∞))
  congr 1
  apply Lp.ext
  filter_upwards [surfaceGradientL2_ae hM (S j).val.val
    ((SmoothSphereTests.smooth (S j).val).of_le (by simp : (1:ℕ∞ω) ≤ ∞)),
    surfaceGradientL2_ae hM (A j).val ((A j).property.of_le (by simp : (1:ℕ∞ω) ≤ ∞))]
    with q h₁ h₂
  rw [h₁,h₂]
  exact surfaceGradient_sub_const (A j).val _ q

end

end YauGap.Hodge
