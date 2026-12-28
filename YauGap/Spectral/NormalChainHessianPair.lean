module

public import YauGap.Spectral.NormalChainBulkPair
public import YauGap.Spectral.NormalChainEnergy

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Spectral

open YauGap.Regularity YauGap.Normal YauGap.Limit YauGap.Resolvent YauGap.Harmonic YauGap.Geometry

variable {n : ℕ} {M : Set (E (n+2))}

/-- The actual squared regular Hessian energy, with the normalization
of the harmonic extension by (1/sqrt r). -/
noncomputable def normalChainRegularEnergy (M : Set (E (n+2))) (c : Separation.Round n → Bool)
    (F : Bool → E (n+2) → ℝ) (r : ℝ) (y : E (n+2)) : ℝ :=
  r⁻¹ * glueSphereRegions M c (sphereHessianSquared ∘ radialExtension ∘ F) y

/-- The true harmonic extensions of a neighboring smooth normal pair
satisfy the squared regular Hessian identity used by the finite chain. -/
theorem normal_chain_regular_energy_of_pair (hM : Hypersurface M) (hn : 0 < n)
    {r : ℝ} (hr : 0 < r) (g q : testSpace hM)
    (h : IsNormalPair hM (embed hM g).val (r • (embed hM q).val)) :
    ∃ (c : Separation.Round n → Bool), Separation.GlobalSides (Separation.wall M) c ∧
      ∃ (a : E (n+2) → ℝ) (ha : ContDiff ℝ ∞ a) (F : Bool → E (n+2) → ℝ),
        (embed hM g).val = surfaceL2 hM a ha.continuous ∧
        (∀ s, ContDiff ℝ ∞ (F s)) ∧
        (∀ s, ∀ᵐ y ∂sideMeasure (Separation.region M c s),
          valueSlot (harmonicSideJet (Separation.region M c s) a ha y) = F s y) ∧
        (∫ y, normalChainRegularEnergy M c F r y ∂sphereVolume n) = 2 * B hM g q := by
  obtain ⟨c, hc⟩ := Separation.exists_global_sides hM hn
  obtain ⟨a, ha, hg⟩ := represent hM g
  have hga : (embed hM g).val = surfaceL2 hM a ha.continuous := by
    change g.val.fst = _
    rw [hg, smoothPair_fst]
  choose F hF hRep using Extension.smooth_harmonicSideJet hM hc ha
  obtain ⟨b, hb, _, hbPair, _, _, hReilly, _⟩ :=
    normalPair_reilly_of_ae_valueSlot hM hc ha hF hRep
  have hq : surfaceL2 hM b hb.continuous = r • (embed hM q).val :=
    Reciprocal.unique (centered hM) (inverseNormal hM) hbPair (hga ▸ h)
  have hRepq : (r • q).val = smoothPair hM b hb := by
    apply repr_of_value hM (r • q) hb
    change (embed hM (r • q)).val = _
    rw [map_smul]
    exact hq.symm
  have hB : thresholdForm M a b = r * B hM g q := by
    rw [← B_eq hM hg hRepq, map_smul]
    rfl
  refine ⟨c, hc, a, ha, F, hga, hF, hRep, ?_⟩
  change (∫ y, r⁻¹ * glueSphereRegions M c (sphereHessianSquared ∘ radialExtension ∘ F) y
      ∂sphereVolume n) = _
  rw [integral_const_mul]
  change r⁻¹ * (∫ y, glueSphereRegions M c (sphereHessianSquared ∘ (radialExtension ∘ F)) y
    ∂sphereVolume n) = _
  rw [hReilly, hB]
  field_simp [hr.ne']

end YauGap.Spectral
