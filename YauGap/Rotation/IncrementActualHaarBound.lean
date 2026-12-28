module
public import YauGap.Rotation.IncrementActualFixedBound
public import YauGap.Rotation.IncrementTensorEnergyContinuous
public import YauGap.Rotation.ExponentialGroupBall

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "T" => CovariantTensor n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V
set_option maxHeartbeats 1500000

theorem incrementTensorFixed_difference_norm_sq (U:G)(X:Lp T 2 ρ):
    ‖X-incrementTensorFixedLp U X‖^2=∫x:S,‖X x-incrementTensorPairRotate X (U,x)‖^2∂ρ:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub X (incrementTensorFixedLp U X),incrementTensorFixedLp_ae U X] with x hx hy
  rw [hx,Pi.sub_apply,hy,real_inner_self_eq_norm_sq]
  rfl

theorem incrementTensorEnergy_integrable_fixed (I:Measure G)[IsProbabilityMeasure I](X:Lp T 2 ρ):
    Integrable (fun U:G=>‖X-incrementTensorFixedLp U X‖^2) I:=by
  let D:=incrementTensorUnrotatedLp I X-incrementTensorRotatedLp I X
  have hAe:(fun z:G×S=>D z)=ᵐ[I.prod ρ] fun z=>X z.2-incrementTensorPairRotate X z:=by
    filter_upwards [Lp.coeFn_sub (incrementTensorUnrotatedLp I X) (incrementTensorRotatedLp I X),
      incrementTensorUnrotatedLp_ae I X,incrementTensorRotatedLp_ae I X] with z hx h₁ h₂
    change D z=incrementTensorUnrotatedLp I X z-incrementTensorRotatedLp I X z at hx
    rw [hx,h₁,h₂,Function.comp_apply]
  have hmem:MemLp (fun z:G×S=>X z.2-incrementTensorPairRotate X z) 2 (I.prod ρ):=
    MemLp.ae_eq hAe (Lp.memLp D)
  have hi:Integrable (fun z:G×S=>‖X z.2-incrementTensorPairRotate X z‖^2) (I.prod ρ):=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have h:=hi.integral_prod_left
  apply h.congr
  exact ae_of_all _ fun U=>(incrementTensorFixed_difference_norm_sq U X).symm

theorem incrementTensorEnergy_eq_fixed (I:Measure G)[IsProbabilityMeasure I](X:Lp T 2 ρ):
    incrementTensorEnergy I X=∫U:G,‖X-incrementTensorFixedLp U X‖^2∂I:=by
  rw [incrementTensorEnergy_actual]
  exact integral_congr_ae (ae_of_all _ fun U=>(incrementTensorFixed_difference_norm_sq U X).symm)

/-- Apply actual sharp Haar averaging to an arbitrary true L² tensor
fixed-rotation norm bound. The small-ball exponential chart gives the
genuine latent generator, and no density/independence is assumed. -/
theorem incrementTensorEnergy_short_bound (n:ℕ):
    ∃ δ:ℝ,0<δ∧∀ {μ:Measure (orthogonalStabilizer (0:LocalAmbient n))}[IsProbabilityMeasure μ]
      {t:ℝ},0<t→t<δ→∀ (hB:MeasurableSet (shortRotationBall (LocalAmbient n) t))
      (hMass:μ (shortRotationBall (LocalAmbient n) t)≠0),
      ∀ X:Lp (CovariantTensor n) 2 (sphericalProbability (LocalAmbient n)),
      ∀ A:ℝ,0≤A→
      (∀u:stabilizerCoordinates (EuclideanSpace.basisFun (Fin (n+2)) ℝ) (0:LocalAmbient n),
        ‖u‖≤t→‖X-incrementTensorFixedLp (stabilizerExp (EuclideanSpace.basisFun (Fin (n+2)) ℝ) 0 u) X‖≤A)→
      letI:=shortHaarProbability_isProbability (n:=n) μ hB hMass
      incrementTensorEnergy (n:=n) (shortHaarProbability μ t) X≤A^2:=by
  let basis:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  obtain ⟨δ,hδ,hBall⟩:=exists_shortRotationBall_eq_exp_image basis
  refine ⟨δ,hδ,?_⟩
  intro μ _ t ht htd hB hmass X A hA hNorm
  letI:=shortHaarProbability_isProbability μ hB hmass
  let I:=shortHaarProbability μ t
  have hSupp:∀ᵐ U∂I,U∈shortRotationBall (LocalAmbient n) t:=
    ae_smul_measure (ae_restrict_mem hB) ((μ (shortRotationBall (LocalAmbient n) t))⁻¹)
  have hBd:∀ᵐ U∂I,‖X-incrementTensorFixedLp U X‖^2≤A^2:=by
    filter_upwards [hSupp] with U hU
    rw [hBall t ht.le htd] at hU
    obtain ⟨u,hu,rfl⟩:=hU
    have h'u:‖u‖≤t:=by simpa only [mem_closedBall,dist_zero_right] using hu
    exact pow_le_pow_left₀ (norm_nonneg _) (hNorm u h'u) 2
  rw [incrementTensorEnergy_eq_fixed]
  exact (integral_mono_ae (incrementTensorEnergy_integrable_fixed I X) (integrable_const _) hBd).trans_eq
    (by simp)

end YauGap.Rotation
