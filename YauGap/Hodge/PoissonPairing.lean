module

public import YauGap.Hodge.TraceField

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Resolvent

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)}

/-- The coexact component is orthogonal to gradients of all centered H¹ jets,
by the actual dense smooth graph, not merely to a chosen finite test list. -/
theorem coexact_orthogonal_centeredJets {z : OneFormJetL2 n}
    (hOrth : ∀ φ : LocalAmbient n → ℝ, ContDiff ℝ ∞ φ →
      (∫ q, ⟪roundGradient φ q,oneFormValueL2 n z q⟫_ℝ ∂sphereVolume n)=0)
    (p : sphereMeanZeroSpace n) :
    ⟪sphereGradientVolume n p,oneFormValueL2 n z⟫_ℝ=0 := by
  let S : Set (sphereMeanZeroSpace n) := {p | ⟪sphereGradientVolume n p,oneFormValueL2 n z⟫_ℝ=0}
  have hS : IsClosed S := isClosed_eq
    ((sphereGradientVolume n).continuous.inner continuous_const) continuous_const
  have hsub : range (centeredSphereJetIn n) ⊆ S := by
    rintro _ ⟨f,rfl⟩
    change ⟪sphereGradientVolume n (centeredSphereJetIn n f),oneFormValueL2 n z⟫_ℝ=0
    rw [L2.inner_def]
    have he : centerSphereTest f.val.val f.val.property = f := by
      apply Subtype.ext
      apply Subtype.ext
      funext q
      change f.val.val q-(∫ x,f.val.val x ∂sphereVolume n)/(sphereVolume n).real univ=f.val.val q
      have hz : (∫ x, f.val.val x ∂sphereVolume n) = 0 := f.property
      rw [hz,zero_div,sub_zero]
    have hp := sphereGradientVolume_smooth_ae f.val.val f.val.property
    rw [he] at hp
    refine (integral_congr_ae ?_).trans (hOrth f.val.val f.val.property)
    filter_upwards [hp] with q hq
    rw [hq]
  have hmem : p ∈ closure (range (centeredSphereJetIn n)) := by
    rw [(denseRange_centeredSphereJetIn n).closure_range]
    trivial
  exact closure_minimal hsub hS hmem

/-- Actual volume pairing identity for the whole-sphere weak Poisson solution
and the Hodge scalar potential. This is the cancellation of the coexact part
used in §3.2, with the exact surface trace in the integral. -/
theorem poissonPairing_of_hodge (hM : Hypersurface M)
    (G : ScalarL2 M) {p : sphereMeanZeroSpace n} {z : OneFormJetL2 n}
    {V : LocalAmbient n → LocalAmbient n} (hV : ContDiff ℝ ∞ V)
    (hDec : sphereGradientVolume n p+oneFormValueL2 n z=oneFormValueL2 n (oneFormJetL2 V hV))
    (hOrth : ∀ φ : LocalAmbient n → ℝ, ContDiff ℝ ∞ φ →
      (∫ q, ⟪roundGradient φ q,oneFormValueL2 n z q⟫_ℝ ∂sphereVolume n)=0) :
    ⟪G,sphereJetTrace hM p⟫_ℝ =
      ⟪sphereGradientVolume n (spherePoissonJet hM G), oneFormValueL2 n (oneFormJetL2 V hV)⟫_ℝ := by
  rw [← hDec,inner_add_right,coexact_orthogonal_centeredJets hOrth,add_zero]
  have he := spherePoissonJet_pairing hM G p
  change ⟪G,sphereJetTrace hM p⟫_ℝ =
    ⟪(vectorLpVolumeIso n) (sideGradientL2 (unitSphere n) (spherePoissonJet hM G).val),
       (vectorLpVolumeIso n) (sideGradientL2 (unitSphere n) p.val)⟫_ℝ
  rw [LinearIsometryEquiv.inner_map_map]
  exact he.symm

/-- The Hodge trace identity paired against an arbitrary actual surface L²
vector field. This requires no pointwise representative of the weak coexact form. -/
theorem hodge_tracePair_split (hM : Hypersurface M)
    {V : LocalAmbient n → LocalAmbient n} (hV : ContDiff ℝ ∞ V)
    {T : graphClosure hM} {η : VectorL2 M}
    (h : T.val.snd+η=surfaceTangentFieldL2 hM V hV) (u : VectorL2 M) :
    ⟪u,surfaceTangentFieldL2 hM V hV⟫_ℝ =
      ⟪u,T.val.snd⟫_ℝ+⟪u,η⟫_ℝ := by
  rw [← h,inner_add_right]

end

end YauGap.Hodge
