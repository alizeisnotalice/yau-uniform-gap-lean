module
public import YauGap.Rotation.IncrementSelectedCanonicalHessian

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory Finset
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal NNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Sampling YauGap.Limit YauGap.Normalization YauGap.Resolvent YauGap.Spectral YauGap.Frequency
namespace YauGap.Rotation

variable {n:ℕ}{Ms:ℕ→Set (E (n+2))}{hMs:∀i,Hypersurface (Ms i)}

def incrementSelectedChargeGraph (P:SelectedPhysicalData Ms hMs)(hn:0<n)(i:ℕ):graphClosure ((P.filtered hn).hM i):=
  let F:=incrementSelectedScaledCharge P hn i
  smoothGraphVector ((P.filtered hn).hM i) F.b F.hb

theorem increment_selected_H1_tensor (P:SelectedPhysicalData Ms hMs)(hn:0<n)(i:ℕ):
    let Q:=P.filtered hn
    let F:=incrementSelectedScaledCharge P hn i
    actualPoissonH1TN (Q.hM i) (Q.hc i) hn (incrementSelectedChargeGraph P hn i)=
      normalizedVolumeL2 (actualCanonicalPoissonT (Q.hM i) (Q.hc i) hn F.b F.hb):=by
  dsimp [incrementSelectedChargeGraph,actualPoissonH1TN]
  rw [actualPoissonH1T_smooth]

theorem increment_selected_H1_p_ae (P:SelectedPhysicalData Ms hMs)(hn:0<n)(i:ℕ):
    let Q:=P.filtered hn
    (actualPoissonH1PN (Q.hM i) (incrementSelectedChargeGraph P hn i):RoundSphere n→LocalAmbient n)
      =ᵐ[sphericalProbability (LocalAmbient n)] fun q=>incrementSelectedPhysicalGradient P hn i q:=by
  let Q:=P.filtered hn
  let F:=incrementSelectedScaledCharge P hn i
  change (normalizedVolumeL2 (sphereGradientVolume n (spherePoissonJet (Q.hM i) (surfaceL2 (Q.hM i) F.b F.hb.continuous))):RoundSphere n→LocalAmbient n)=ᵐ[sphericalProbability (LocalAmbient n)] _
  exact (normalizedVolumeL2_ae _).trans (normalizedPullback_transfer measurable_subtypeVal sphericalProbability_map_ambient (increment_selected_canonical_p_ae P hn i))

/-- The true actual H1 weak tensor on the normalized sphere is small by
the selected input defect; there is no independently hypothesized
Reilly or regular-Hessian sequence. -/
theorem increment_selected_H1_tensor_small (P:SelectedPhysicalData Ms hMs)(hn:0<n):
    Tendsto (fun i=>let Q:=P.filtered hn;‖actualPoissonH1TN (Q.hM i) (Q.hc i) hn (incrementSelectedChargeGraph P hn i)‖^2/Q.σ i) atTop (𝓝 0):=by
  let W:ℝ:=(roundVolume n).real univ
  have hR:=filteredPhysicalSequence_reilly_zero hn (fun i=>Ms (P.k i)) (fun i=>hMs (P.k i)) P.u P.κ P.σ P.hκ P.hσ P.defect_zero
  have h:=increment_selected_canonical_T_small P hn hR
  have h' := h.const_mul W⁻¹
  simp only [mul_zero] at h'
  apply h'.congr
  intro i
  let Q:=P.filtered hn
  let F:=incrementSelectedScaledCharge P hn i
  change W⁻¹*(‖actualCanonicalPoissonT (Q.hM i) (Q.hc i) hn F.b F.hb‖^2/Q.σ i)=
    ‖actualPoissonH1TN (Q.hM i) (Q.hc i) hn (incrementSelectedChargeGraph P hn i)‖^2/Q.σ i
  rw [increment_selected_H1_tensor]
  unfold normalizedVolumeL2
  rw [normalizedPullback_norm_sq,ENNReal.toReal_inv]
  change W⁻¹*(_/Q.σ i)=(W⁻¹*_)/Q.σ i
  ring

end YauGap.Rotation
