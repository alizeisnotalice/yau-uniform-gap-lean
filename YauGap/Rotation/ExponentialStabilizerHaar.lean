module

public import YauGap.Rotation.ExponentialHaarChart
public import YauGap.Rotation.ExponentialCoordinates
public import YauGap.Rotation.ExponentialStabilizer
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

open NormedSpace MeasureTheory Filter Metric Set
open scoped Topology ContDiff ENNReal

namespace YauGap.Rotation

noncomputable section

variable {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [FiniteDimensional ℝ F] [Fintype ι] [DecidableEq ι]

/-- The orthogonal stabilizer of a vector in the ambient operator group. -/
def orthogonalStabilizer (y : F) : Subgroup (unitary (F →L[ℝ] F)) where
  carrier := { U | (U : F →L[ℝ] F) y = y }
  one_mem' := rfl
  mul_mem' := by
    intro U V hU hV
    change (U : F →L[ℝ] F) ((V : F →L[ℝ] F) y) = y
    rw [show (V : F →L[ℝ] F) y = y from hV]
    exact hU
  inv_mem' := by
    intro U hU
    change (star (U : F →L[ℝ] F)) y = y
    have h : (U : F →L[ℝ] F) y = y := hU
    have hstar := congrArg (fun A : F →L[ℝ] F ↦ A y) ((Unitary.mem_iff.mp U.property).1)
    change (star (U : F →L[ℝ] F)) ((U : F →L[ℝ] F) y) = y at hstar
    simpa only [h] using hstar

def stabilizerValue (y : F) (U : orthogonalStabilizer y) : F →L[ℝ] F :=
  ((U : unitary (F →L[ℝ] F)) : F →L[ℝ] F)

omit [FiniteDimensional ℝ F] in
theorem isometry_stabilizerValue (y : F) : Isometry (stabilizerValue y) :=
  isometry_subtypeVal.comp isometry_subtypeVal

instance orthogonalStabilizerCompact (y : F) : CompactSpace (orthogonalStabilizer y) := by
  have h : IsClosed (orthogonalStabilizer y : Set (unitary (F →L[ℝ] F))) :=
    isClosed_eq (continuous_subtypeVal.clm_apply continuous_const) continuous_const
  exact isCompact_iff_compactSpace.mp h.isCompact

instance orthogonalStabilizerIsometric (y : F) :
    IsIsometricSMul (orthogonalStabilizer y) (orthogonalStabilizer y) where
  isometry_smul U := Isometry.of_dist_eq fun V W ↦ by
    change dist (stabilizerValue y U * stabilizerValue y V)
      (stabilizerValue y U * stabilizerValue y W) = dist (stabilizerValue y V) (stabilizerValue y W)
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
    exact CStarRing.norm_coe_unitary_mul (U : unitary (F →L[ℝ] F)) _

/-- Actual exponential into the orthogonal stabilizer, in trace-normalized coordinates. -/
def stabilizerExp (b : OrthonormalBasis ι ℝ F) (y : F) :
    stabilizerCoordinates b y → orthogonalStabilizer y := fun x ↦ by
  let : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ _
  exact ⟨⟨exp (stabilizerOperator b y x), exp_mem_unitary_of_mem_skewAdjoint
      (skewAdjoint.mem_iff.mpr (stabilizerOperator_skew b y x))⟩,
    exp_apply_of_apply_eq_zero (stabilizerOperator_apply_base b y x)⟩

/-- Ambient coordinate logarithm followed by orthogonal projection into the stabilizer
space. Near the identity and on the stabilizer the projection acts as the identity. -/
def projectedStabilizerLog (b : OrthonormalBasis ι ℝ F) (y : F)
    (U : F →L[ℝ] F) : stabilizerCoordinates b y :=
  (stabilizerCoordinates b y).orthogonalProjectionOnto
    ((normalizedCoordinates b).symm (localExpInverse (F →L[ℝ] F) U))

theorem stabilizerExp_zero (b : OrthonormalBasis ι ℝ F) (y : F) : stabilizerExp b y 0 = 1 := by
  apply (isometry_stabilizerValue y).injective
  change exp (stabilizerOperator b y 0) = 1
  rw [map_zero, exp_zero]

theorem continuous_stabilizerExp (b : OrthonormalBasis ι ℝ F) (y : F) :
    Continuous (stabilizerExp b y) := by
  let : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ _
  exact ((exp_continuous.comp (stabilizerOperator b y).continuous).subtype_mk _).subtype_mk _

theorem contDiffAt_projectedStabilizerLog (b : OrthonormalBasis ι ℝ F) (y : F) :
    ContDiffAt ℝ 2 (projectedStabilizerLog b y) 1 := by
  let P := (stabilizerCoordinates b y).orthogonalProjectionOnto
  let A := (normalizedCoordinates b).symm.toLinearMap.toContinuousLinearMap
  exact P.contDiff.contDiffAt.comp 1
    (A.contDiff.contDiffAt.comp 1 contDiffAt_localExpInverse_one)

theorem eventually_stabilizerLog_exp (b : OrthonormalBasis ι ℝ F) (y : F) :
    ∀ᶠ x in 𝓝 (0 : stabilizerCoordinates b y),
      projectedStabilizerLog b y (stabilizerValue y (stabilizerExp b y x)) = x := by
  have h := ((stabilizerOperator b y).continuous.continuousAt (x := 0)).tendsto
  rw [map_zero] at h
  filter_upwards [h.eventually (eventually_localExpInverse_left (B := F →L[ℝ] F))] with x hx
  change (stabilizerCoordinates b y).orthogonalProjectionOnto
    ((normalizedCoordinates b).symm (localExpInverse (F →L[ℝ] F) (exp (stabilizerOperator b y x)))) = x
  rw [hx]
  change (stabilizerCoordinates b y).orthogonalProjectionOnto
    ((normalizedCoordinates b).symm (normalizedCoordinates b x.1)) = x
  rw [LinearEquiv.symm_apply_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem eventually_stabilizerExp_log (b : OrthonormalBasis ι ℝ F) (y : F) :
    ∀ᶠ U in 𝓝 (1 : orthogonalStabilizer y),
      stabilizerExp b y (projectedStabilizerLog b y (stabilizerValue y U)) = U := by
  obtain ⟨ε, hε, hc⟩ := exists_stabilizer_exp_chart_radius y
  have h := (isometry_stabilizerValue y).continuous.continuousAt (x := 1) |>.tendsto
  have h' : Tendsto (stabilizerValue y) (𝓝 1) (𝓝 (1 : F →L[ℝ] F)) := h
  have hn : ∀ᶠ U in 𝓝 (1 : orthogonalStabilizer y), ‖stabilizerValue y U - 1‖ < ε := by
    have hball : ∀ᶠ A : F →L[ℝ] F in 𝓝 1, A ∈ ball 1 ε := ball_mem_nhds 1 hε
    exact (h'.eventually hball).mono fun _ hU ↦ by simpa only [mem_ball, dist_eq_norm] using hU
  filter_upwards [hn] with U hU
  obtain ⟨hexp, hsk, hfix⟩ := hc (stabilizerValue y U) hU U.1.property U.property
  obtain ⟨x, hx⟩ := exists_stabilizerOperator_eq b y hsk hfix
  have hx' : projectedStabilizerLog b y (stabilizerValue y U) = x := by
    rw [projectedStabilizerLog, ← hx]
    change (stabilizerCoordinates b y).orthogonalProjectionOnto
      ((normalizedCoordinates b).symm (normalizedCoordinates b x.1)) = x
    rw [LinearEquiv.symm_apply_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [hx']
  apply (isometry_stabilizerValue y).injective
  change exp (stabilizerOperator b y x) = stabilizerValue y U
  rw [hx, hexp]

/-- In normalized exponential coordinates, Haar and Euclidean volumes on a fixed
small stabilizer chart have uniform density bounds in measure form. -/
theorem exists_stabilizer_haar_chart (b : OrthonormalBasis ι ℝ F) (y : F)
    {μ : Measure (orthogonalStabilizer y)} [Measure.IsHaarMeasure μ] :
    ∃ u ∈ 𝓝 (0 : stabilizerCoordinates b y), IsOpen u ∧
      IsOpen (stabilizerExp b y '' u) ∧
      MeasurableEmbedding (fun x : u ↦ stabilizerExp b y x) ∧
      ∃ c₁ c₂ : ℝ≥0∞, 0 < c₁ ∧ c₁ ≠ ⊤ ∧ 0 < c₂ ∧ c₂ ≠ ⊤ ∧
      ∀ s ⊆ u, volume s ≤ c₁ * μ (stabilizerExp b y '' s) ∧
        μ (stabilizerExp b y '' s) ≤ c₂ * volume s := by
  let f := stabilizerExp b y
  let g : orthogonalStabilizer y → stabilizerCoordinates b y :=
    projectedStabilizerLog b y ∘ stabilizerValue y
  have hc : Continuous f := continuous_stabilizerExp b y
  have h0 : f 0 = 1 := stabilizerExp_zero b y
  have hgL := (contDiffAt_projectedStabilizerLog b y).of_le
    (by decide : (1 : ℕ∞ω) ≤ 2) |>.exists_lipschitzOnWith
  obtain ⟨L, t, ht, hLip⟩ := hgL
  have hst : Tendsto (stabilizerValue y) (𝓝 1) (𝓝 (1 : F →L[ℝ] F)) :=
    (isometry_stabilizerValue y).continuous.continuousAt.tendsto
  have htG : stabilizerValue y ⁻¹' t ∈ 𝓝 1 := hst ht
  have hgLip : LipschitzOnWith L g (stabilizerValue y ⁻¹' t) := by
    simpa only [mul_one] using
      hLip.comp (isometry_stabilizerValue y).lipschitzWith.lipschitzOnWith (mapsTo_preimage _ _)
  have hRight : ∀ᶠ U in 𝓝 1, f (g U) = U := eventually_stabilizerExp_log b y
  obtain ⟨v, hv, hvOpen, hvOne⟩ := _root_.mem_nhds_iff.mp
    (inter_mem htG hRight : stabilizerValue y ⁻¹' t ∩ {U | f (g U) = U} ∈ 𝓝 1)
  have hgV := hgLip.mono (hv.trans inter_subset_left)
  have hfDiff : ContDiffAt ℝ 1 (stabilizerValue y ∘ f) 0 := by
    have hExp : ContDiff ℝ 1 (exp : (F →L[ℝ] F) → (F →L[ℝ] F)) :=
      contDiff_iff_contDiffAt.mpr fun A ↦ (exp_analytic (𝕂 := ℝ) A).contDiffAt
    exact hExp.contDiffAt.comp 0 (stabilizerOperator b y).contDiff.contDiffAt
  obtain ⟨K, tE, htE, hLipE⟩ := hfDiff.exists_lipschitzOnWith
  have hfLip : LipschitzOnWith K f tE := by
    intro x hx y hy
    rw [← (isometry_stabilizerValue _).edist_eq]
    exact hLipE hx hy
  have hleft : ∀ᶠ x in 𝓝 0, g (f x) = x := eventually_stabilizerLog_exp b y
  obtain ⟨r, hr, hrl⟩ := Metric.eventually_nhds_iff_ball.mp
    (inter_mem htE hleft : tE ∩ {x | g (f x) = x} ∈ 𝓝 0)
  let u := ball 0 r ∩ f ⁻¹' v
  have hu : u ∈ 𝓝 0 :=
    inter_mem (ball_mem_nhds _ hr) (hc.continuousAt.preimage_mem_nhds (h0 ▸ hvOpen.mem_nhds hvOne))
  have huOpen : IsOpen u := isOpen_ball.inter (hvOpen.preimage hc)
  have huK : IsCompact (closure u) := (isCompact_closedBall _ _).closure_of_subset
    (inter_subset_left.trans ball_subset_closedBall)
  have huOne : 1 ∈ f '' u := ⟨0, mem_of_mem_nhds hu, h0⟩
  have huImage : f '' u = v ∩ g ⁻¹' ball 0 r := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hxV⟩, rfl⟩
      refine ⟨hxV, ?_⟩
      change g (f x) ∈ ball 0 r
      have he : g (f x) = x := (hrl x hx).2
      rwa [he]
    · rintro ⟨hz, hz'⟩
      have he : f (g z) = z := (hv hz).2
      refine ⟨g z, ⟨hz', ?_⟩, he⟩
      change f (g z) ∈ v
      rwa [he]
  have huImageOpen : IsOpen (f '' u) := by
    rw [huImage]
    exact hgV.continuousOn.isOpen_inter_preimage hvOpen isOpen_ball
  have hfU : LipschitzOnWith K f u := hfLip.mono fun x hx ↦ (hrl x hx.1).1
  have hgU : LipschitzOnWith L g (f '' u) := hgV.mono fun z hz ↦
    (show z ∈ v ∩ g ⁻¹' ball 0 r from huImage ▸ hz).1
  have hInv : LeftInvOn g f u := fun x hx ↦ (hrl x hx.1).2
  have hgMem (z : f '' u) : g (z : orthogonalStabilizer y) ∈ u := by
    obtain ⟨x, hx, he⟩ := z.property
    rw [← he, hInv hx]
    exact hx
  let e : u ≃ₜ (f '' u) :=
    { toFun := fun x ↦ ⟨f x, ⟨x, x.property, rfl⟩⟩
      invFun := fun z ↦ ⟨g z, hgMem z⟩
      left_inv := fun x ↦ Subtype.ext (hInv x.property)
      right_inv := fun z ↦ Subtype.ext (by
        have hz : (z : orthogonalStabilizer y) ∈ v ∩ g ⁻¹' ball 0 r := huImage ▸ z.property
        exact (hv hz.1).2)
      continuous_toFun := (hc.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp hgU.continuousOn).subtype_mk _ }
  have hem : MeasurableEmbedding (fun x : u ↦ f x) :=
    (MeasurableEmbedding.subtypeVal huImageOpen.measurableSet).comp e.measurableEmbedding
  have hfU' := hfU.weaken (le_max_left K 1)
  have hgU' := hgU.weaken (le_max_left L 1)
  obtain ⟨c₁, c₂, h₁, h₁t, h₂, h₂t, hcomp⟩ :=
    haar_coordinate_comparison (μ := μ) (μE := volume) huOpen huK huImageOpen huOne
      (zero_lt_one.trans_le (le_max_right K 1)) (zero_lt_one.trans_le (le_max_right L 1))
      hfU' hgU' hInv
  exact ⟨u, hu, huOpen, huImageOpen, hem, c₁, c₂, h₁, h₁t, h₂, h₂t, hcomp⟩

end

end YauGap.Rotation
