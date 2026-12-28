module

public import YauGap.Spectral.NormalChainContinuousValue
public import YauGap.Spectral.NormalChainHessianPair
public import YauGap.Spectral.BesselTraceArea
public import YauGap.Spectral.BesselTraceSphereJet

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent YauGap.Regularity

namespace YauGap.Spectral

variable {n : ℕ} {M : Set (LocalAmbient n)}

/-- The true normalized harmonic extension and the actual
volume-centered Poisson jet, with the precise additive constant and
the pointwise area trace of the former. The regular Hessian identity
uses exactly these same chambers. -/
theorem normal_chain_bulk_continuous (hM : Hypersurface M) (hn : 0 < n)
    {r : ℝ} (hr : 0 < r) (g q : testSpace hM)
    (hPair : IsNormalPair hM (embed hM g).val (r • (embed hM q).val)) :
    ∃ (c : Separation.Round n → Bool) (hc : Separation.GlobalSides (Separation.wall M) c)
      (a : LocalAmbient n → ℝ) (ha : ContDiff ℝ ∞ a)
      (A : ActualChamberExtension hM hc a ha) (v w : LocalAmbient n → ℝ) (d : ℝ),
      (embed hM g).val = surfaceL2 hM a ha.continuous ∧
      Continuous v ∧ Continuous w ∧
      (∀ y, v y = w y+d) ∧
      EqOn v (fun x => (Real.sqrt r)⁻¹ * A.value x) (unitSphere n) ∧
      EqOn v (fun x => (Real.sqrt r)⁻¹ * a x) M ∧
      (sphereValueL2 n (normalChainBulkJet hM r q).val : LocalAmbient n → ℝ) =ᵐ[sphereVolume n] w ∧
      (∫ y, normalChainRegularEnergy M c A.chambers r y ∂sphereVolume n) = 2*B hM g q := by
  obtain ⟨c,hc,a,ha,F,hga,hF,hRep,hEn⟩ := normal_chain_regular_energy_of_pair hM hn hr g q hPair
  let A : ActualChamberExtension hM hc a ha := ⟨F,hF,hRep⟩
  obtain ⟨b,hb,hbRep⟩ := represent hM q
  have hbq : (embed hM q).val = surfaceL2 hM b hb.continuous := by
    change q.val.fst = _
    rw [hbRep, smoothPair_fst]
  let B : LocalAmbient n → ℝ := fun x => r*b x
  have hB : ContDiff ℝ ∞ B := contDiff_const.mul hb
  have hBq : surfaceL2 hM B hB.continuous = r • (embed hM q).val := by
    rw [hbq]
    exact surfaceL2_mul hM hb.continuous r
  have hP : IsNormalPair hM (surfaceL2 hM a ha.continuous) (surfaceL2 hM B hB.continuous) := by
    rw [← hga,hBq]
    exact hPair
  obtain ⟨G,hG,hSphere,hVolume,hTrace⟩ := normal_chain_centered_continuous_value hM hc hB A hP
  let d := (Real.sqrt r)⁻¹ * sphereJetAverage n (gluedHarmonicSideJet hM hc a ha)
  let w (x : LocalAmbient n) := (Real.sqrt r)⁻¹ * G x
  let v (x : LocalAmbient n) := w x+d
  refine ⟨c,hc,a,ha,A,v,w,d,hga,(continuous_const.mul hG).add continuous_const,
    continuous_const.mul hG,fun _ => rfl,?_,?_,?_,hEn⟩
  · intro x hx
    change (Real.sqrt r)⁻¹ * G x+d = _
    rw [hSphere hx]
    dsimp only [d]
    ring
  · intro x hx
    change (Real.sqrt r)⁻¹ * G x+d = _
    rw [hTrace hx]
    dsimp only [d]
    ring
  · have hScale : normalChainBulkJet hM r q =
      (Real.sqrt r)⁻¹ • spherePoissonJet hM (surfaceL2 hM B hB.continuous) := by
      rw [normalChainBulkJet,hBq,map_smul,map_smul,smul_smul]
      have h := Real.sq_sqrt hr.le
      congr 1
      field_simp [(Real.sqrt_pos.mpr hr).ne']
      nlinarith
    rw [hScale]
    change (sphereValueL2 n ((Real.sqrt r)⁻¹ • (spherePoissonJet hM (surfaceL2 hM B hB.continuous)).val) :
      LocalAmbient n → ℝ) =ᵐ[sphereVolume n] w
    rw [map_smul]
    have he := (Lp.coeFn_smul (Real.sqrt r)⁻¹
      (sphereValueL2 n (spherePoissonJet hM (surfaceL2 hM B hB.continuous)).val)).filter_mono
        (ae_mono (le_of_eq (sideMeasure_unitSphere n).symm))
    filter_upwards [he,hVolume] with x hx hy
    rw [hx,Pi.smul_apply,hy]
    rfl

/-- A bounded true spherical normal chain has uniformly bounded
volume-centered H¹ jets, using the fixed sphere coercivity and the
exact neighboring trace energy rather than a compactness premise. -/
theorem normal_chain_bulk_jet_norm_uniform (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Set (LocalAmbient n)} (hM : Hypersurface M)
      {r : ℝ} (hr : 0 < r) (g q : testSpace hM)
      (hPair : IsNormalPair hM (embed hM g).val (r • (embed hM q).val)),
      ‖normalChainBulkJet hM r q‖^2 ≤ C * (‖embed hM g‖ * ‖embed hM q‖) := by
  obtain ⟨c,hc,hco⟩ := sphereMeanZero_coercive n
  refine ⟨c⁻¹,inv_pos.mpr hc,fun hM r hr g q hPair => ?_⟩
  let p := normalChainBulkJet hM r q
  have H := hco p
  rw [variationForm_apply, real_inner_self_eq_norm_sq, mul_assoc, ← pow_two] at H
  have hBound := H.trans (normal_chain_bulk_gradient_bound hM hr g q hPair)
  change c * ‖normalChainBulkJet hM r q‖ ^ 2 ≤ ‖embed hM g‖ * ‖embed hM q‖ at hBound
  have hDiv : ‖normalChainBulkJet hM r q‖ ^ 2 ≤
      (‖embed hM g‖ * ‖embed hM q‖) / c :=
    (le_div_iff₀ hc).mpr (by rw [mul_comm (‖normalChainBulkJet hM r q‖ ^ 2) c]; exact hBound)
  calc
    _ ≤ _ := hDiv
    _ = _ := by rw [div_eq_mul_inv, mul_comm c⁻¹]

end YauGap.Spectral
