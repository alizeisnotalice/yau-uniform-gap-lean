module

public import YauGap.Hodge.PoissonPairing
public import YauGap.Normal.Full

@[expose] public section

open scoped InnerProductSpace MeasureTheory ContDiff
open MeasureTheory
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Resolvent YauGap.Normal

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)}

/-- The actual normal resolvent penalty on a whole-sphere H¹ potential:
the boundary mismatch and the harmonic gradient energy are bounded by the
original ambient gradient energy. The parameter here is the true normal
resolvent parameter (the manuscript's scaled area ratio). -/
theorem normalPenalty_of_sphereJet (hM : Hypersurface M) {s : ℝ} (hs : 0 < s)
    (p : sphereMeanZeroSpace n) :
    let A := sphereJetTrace hM p
    let D := fullR hM s A
    let W := spherePoissonJet hM (fullFlux hM s A)
    2*‖D‖^2+s*‖sphereGradientVolume n W‖^2 ≤ s*‖sphereGradientVolume n p‖^2 := by
  let A := sphereJetTrace hM p
  let D := fullR hM s A
  let P := fullP hM s A
  let q := fullFlux hM s A
  let W := spherePoissonJet hM q
  let U := sphereGradientVolume n W
  let Z := sphereGradientVolume n p
  obtain ⟨hq,c,hc⟩ := (pair_iff_potential hM P q).mp (fullP_graph hM hs A)
  have hq0 := (centered_iff hM q).mp hq
  have hD : D=s • q := rfl
  have hA : P+D=A := full_split hM s A
  have hU : ‖U‖^2 = ⟪q,P⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪(vectorLpVolumeIso n) (sideGradientL2 (unitSphere n) W.val),
      (vectorLpVolumeIso n) (sideGradientL2 (unitSphere n) W.val)⟫_ℝ = _
    rw [LinearIsometryEquiv.inner_map_map]
    have h := spherePoissonJet_pairing hM q W
    change ⟪sideGradientL2 (unitSphere n) W.val, sideGradientL2 (unitSphere n) W.val⟫_ℝ= _ at h
    rw [h,hc,inner_add_right,real_inner_smul_right,hq0,mul_zero,add_zero]
  have hUZ : ⟪U,Z⟫_ℝ=⟪q,A⟫_ℝ := by
    change ⟪(vectorLpVolumeIso n) (sideGradientL2 (unitSphere n) W.val),
      (vectorLpVolumeIso n) (sideGradientL2 (unitSphere n) p.val)⟫_ℝ = _
    rw [LinearIsometryEquiv.inner_map_map]
    exact spherePoissonJet_pairing hM q p
  have hId : s*⟪U,Z⟫_ℝ= s*‖U‖^2+‖D‖^2 := by
    rw [hUZ,hU,← hA,inner_add_right,hD,real_inner_smul_right,norm_smul,
      real_inner_self_eq_norm_sq,Real.norm_eq_abs,abs_of_pos hs,mul_pow]
    ring
  have hsq : 0 ≤ ‖U-Z‖^2 := sq_nonneg _
  rw [norm_sub_sq_real] at hsq
  have hnon := mul_nonneg hs.le hsq
  change 2*‖D‖^2+s*‖U‖^2 ≤ s*‖Z‖^2
  nlinarith only [hId,hnon]

/-- The Hodge potential has no more gradient energy than the original
one-form, so the penalty estimate only needs the actual test norm. -/
theorem hodge_gradient_energy_le {V : LocalAmbient n → LocalAmbient n}
    (hV : ContDiff ℝ ∞ V) {p : sphereMeanZeroSpace n} {z : OneFormJetL2 n}
    (hDec : sphereGradientVolume n p+oneFormValueL2 n z=oneFormValueL2 n (oneFormJetL2 V hV))
    (hOrth : ∀ φ : LocalAmbient n → ℝ, ContDiff ℝ ∞ φ →
      (∫ q, ⟪roundGradient φ q,oneFormValueL2 n z q⟫_ℝ ∂sphereVolume n)=0) :
    ‖sphereGradientVolume n p‖^2 ≤ ‖oneFormValueL2 n (oneFormJetL2 V hV)‖^2 := by
  rw [← hDec,norm_add_sq_real,coexact_orthogonal_centeredJets hOrth,mul_zero]
  linarith only [sq_nonneg ‖oneFormValueL2 n z‖]

end

end YauGap.Hodge
