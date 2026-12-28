module
public import YauGap.Rotation.ExponentialGroupBall
public import YauGap.Rotation.ExponentialTangentOrbit
public import YauGap.Rotation.ExponentialUniformKernel

@[expose] public noncomputable section
open Set MeasureTheory MeasureTheory.Measure Metric NormedSpace TopologicalSpace
open scoped InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] {ι:Type*} [Fintype ι] [DecidableEq ι]
local notation "G" => orthogonalStabilizer (0:F)

theorem stabilizerExp_neg (b:OrthonormalBasis ι ℝ F) (x:stabilizerCoordinates b (0:F)):
    stabilizerExp b 0 (-x)=(stabilizerExp b 0 x)⁻¹:=by
  let : NormedAlgebra ℚ (F→L[ℝ]F):=.restrictScalars ℚ ℝ _
  apply (isometry_stabilizerValue (0:F)).injective
  change exp (stabilizerOperator b 0 (-x))=star (exp (stabilizerOperator b 0 x))
  rw [star_exp,stabilizerOperator_skew,map_neg]

/-- The actual short metric ball is inverse invariant, proved in its
true local exponential chart, not imposed as a probability axiom. -/
theorem shortRotationBall_inv (b:OrthonormalBasis ι ℝ F):
    ∃ δ:ℝ,0<δ∧∀ t:ℝ,0≤t→t<δ→(Inv.inv:G→G)⁻¹' shortRotationBall F t=shortRotationBall F t:=by
  obtain ⟨δ,hδ,hB⟩:=exists_shortRotationBall_eq_exp_image b
  refine ⟨δ,hδ,fun t ht htδ=>?_⟩
  rw [hB t ht htδ]
  have H (U:G):U∈stabilizerExp b 0 '' closedBall 0 t→U⁻¹∈stabilizerExp b 0 '' closedBall 0 t:=by
    rintro ⟨x,hx,rfl⟩
    refine ⟨-x,?_,stabilizerExp_neg b x⟩
    simpa [mem_closedBall,dist_zero_right,norm_neg] using hx
  ext U
  exact ⟨fun h=>by simpa using H U⁻¹ h,H U⟩

theorem orthogonalStabilizer_probability_inv (y:F) (μ:Measure (orthogonalStabilizer y))
    [IsHaarMeasure μ] [IsProbabilityMeasure μ] : IsInvInvariant μ:=by
  haveI : IsMulRightInvariant μ:=orthogonalStabilizer_haar_rightInvariant y μ
  let U:PositiveCompacts (orthogonalStabilizer y):=⟨⟨univ,isCompact_univ⟩,by simp⟩
  haveI : IsProbabilityMeasure μ.inv:=by
    rw [Measure.inv_def]
    exact (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr inferInstance
  have H1:(haarMeasure U)=μ.inv:=(haarMeasure_eq_iff U μ.inv).mpr measure_univ
  have H2:(haarMeasure U)=μ:=(haarMeasure_eq_iff U μ).mpr measure_univ
  constructor
  exact H1.symm.trans H2

theorem normalizedShortHaar_inv (b:OrthonormalBasis ι ℝ F):
    ∃ δ:ℝ,0<δ∧∀ {μ:Measure G} [IsHaarMeasure μ] [IsProbabilityMeasure μ]
      {t:ℝ},0≤t→t<δ→MeasurableSet (shortRotationBall F t)→
      MeasurePreserving (Inv.inv:G→G)
        ((μ (shortRotationBall F t))⁻¹ • μ.restrict (shortRotationBall F t))
        ((μ (shortRotationBall F t))⁻¹ • μ.restrict (shortRotationBall F t)) :=by
  obtain ⟨δ,hδ,hInv⟩:=shortRotationBall_inv b
  refine ⟨δ,hδ,?_⟩
  intro μ _ _ t ht htδ hB
  haveI : IsInvInvariant μ:=orthogonalStabilizer_probability_inv (0:F) μ
  have hP : MeasurePreserving (Inv.inv:G→G) μ μ:=measurePreserving_inv μ
  have hS:(Inv.inv:G→G)⁻¹' shortRotationBall F t=shortRotationBall F t:=hInv t ht htδ
  let B:=shortRotationBall F t
  have hR:MeasurePreserving (Inv.inv:G→G) (μ.restrict B) (μ.restrict B):=by
    refine ⟨measurable_inv,?_⟩
    ext s hs
    rw [Measure.map_apply measurable_inv hs,Measure.restrict_apply (measurable_inv hs),
      Measure.restrict_apply hs,←show (Inv.inv:G→G)⁻¹' B=B from hS,←preimage_inter,
      hP.measure_preimage (hs.inter hB).nullMeasurableSet]
    rw [show (Inv.inv:G→G)⁻¹' B=B from hS]
  exact hR.smul_measure _

end YauGap.Rotation
