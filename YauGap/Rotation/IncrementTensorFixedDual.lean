module
public import YauGap.Rotation.IncrementTensorEnergyL2
public import YauGap.Rotation.IncrementTensorComponentLoad
public import YauGap.Rotation.IncrementPolynomialTensorUnit

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "H" => CovariantTensor n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V
local notation "I" => Fin (n+2)×Fin (n+2)
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 1700000

def incrementTensorFixed (U:G)(T:S→H)(x:S):H:=incrementTensorPairRotate T (U,x)

theorem incrementTensorFixed_memLp (U:G){T:S→H}(hT:MemLp T 2 ρ):
    MemLp (incrementTensorFixed U T) 2 ρ:=
  (hT.comp_measurePreserving (measurePreserving_rotationProbability U⁻¹)).continuousLinearMap_comp (incrementTensorAction U)

def incrementTensorFixedLp (U:G)(T:Lp H 2 ρ):Lp H 2 ρ:=
  (incrementTensorFixed_memLp U (Lp.memLp T)).toLp _

theorem incrementTensorFixedLp_ae (U:G)(T:Lp H 2 ρ):
    (incrementTensorFixedLp U T:S→H)=ᵐ[ρ]incrementTensorFixed U T:=
  (incrementTensorFixed_memLp U (Lp.memLp T)).coeFn_toLp

theorem incrementTensorFixedLp_norm (U:G)(T:Lp H 2 ρ):‖incrementTensorFixedLp U T‖=‖T‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  have hEq:(∫x:S,⟪incrementTensorFixedLp U T x,incrementTensorFixedLp U T x⟫_ℝ∂ρ)=
      ∫x:S,‖T (rotationEvaluation x U⁻¹)‖^2∂ρ:=integral_congr_ae (by
        filter_upwards [incrementTensorFixedLp_ae U T] with x hx
        rw [hx,real_inner_self_eq_norm_sq]
        exact congrArg (fun r:ℝ=>r^2) (incrementTensorPairRotate_norm T (U,x)))
  rw [hEq]
  have hP:=measurePreserving_rotationProbability U⁻¹
  have hm:Measurable T:=(Lp.stronglyMeasurable T).measurable
  have h:=integral_map (μ:=ρ) hP.measurable.aemeasurable (hm.norm.pow_const 2).aestronglyMeasurable
  rw [hP.map_eq] at h
  rw [←h,←real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem incrementTensorFixed_adjoint (U:G)(T A:S→H)(hT:Measurable T)(hA:Measurable A):
    (∫x:S,⟪incrementTensorFixed U T x,A x⟫_ℝ∂ρ)=
      ∫x:S,⟪T x,incrementTensorFixed U⁻¹ A x⟫_ℝ∂ρ:=by
  have h:=rotationTensor_pair_fixed U (fun x=>incrementTensorInverse (A x)) (fun x=>incrementTensorInverse (T x))
    (incrementTensorInverse.continuous.measurable.comp hA) (incrementTensorInverse.continuous.measurable.comp hT)
  have h1:(∫x:S,⟪incrementTensorFixed U T x,A x⟫_ℝ∂ρ)=
      ∫x:S,⟪covariantCoordinates (incrementTensorInverse (A x)),rotateSphereTensor U (fun y=>incrementTensorInverse (T y)) x⟫_ℝ∂ρ:=by
    apply integral_congr_ae (ae_of_all _ fun x=>?_)
    rw [incrementTensorInverse_coords,real_inner_comm]
    change ⟪A x,incrementTensorAction U (T (rotationEvaluation x U⁻¹))⟫_ℝ=_
    rw [incrementTensorAction_apply];rfl
  have h2:(∫x:S,⟪T x,incrementTensorFixed U⁻¹ A x⟫_ℝ∂ρ)=
      ∫x:S,⟪rotateSphereTensor U⁻¹ (fun y=>incrementTensorInverse (A y)) x,covariantCoordinates (incrementTensorInverse (T x))⟫_ℝ∂ρ:=by
    apply integral_congr_ae (ae_of_all _ fun x=>?_)
    rw [incrementTensorInverse_coords,real_inner_comm]
    change ⟪incrementTensorAction U⁻¹ (A (rotationEvaluation x (U⁻¹)⁻¹)),T x⟫_ℝ=_
    rw [incrementTensorAction_apply];rfl
  rw [h1,h2]
  exact h

theorem increment_memLp_inner_integrable {X E:Type*}[MeasurableSpace X][NormedAddCommGroup E][InnerProductSpace ℝ E]
    [CompleteSpace E] {m:Measure X}{f g:X→E}(hf:MemLp f 2 m)(hg:MemLp g 2 m):
    Integrable (fun x=>⟪f x,g x⟫_ℝ) m:=by
  apply (L2.integrable_inner (𝕜:=ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]

theorem incrementTensorFixed_difference_dual (U:G)(T:Lp H 2 ρ){A:S→H}(hA:Measurable A)(hAL:MemLp A 2 ρ):
    (∫x:S,⟪(T-incrementTensorFixedLp U T) x,A x⟫_ℝ∂ρ)=
      ∫x:S,⟪T x,A x-incrementTensorFixed U⁻¹ A x⟫_ℝ∂ρ:=by
  have hT:Measurable T:=(Lp.stronglyMeasurable T).measurable
  have h1:Integrable (fun x:S=>⟪T x,A x⟫_ℝ) ρ:=increment_memLp_inner_integrable (Lp.memLp T) hAL
  have h2:Integrable (fun x:S=>⟪incrementTensorFixed U T x,A x⟫_ℝ) ρ:=
    increment_memLp_inner_integrable (incrementTensorFixed_memLp U (Lp.memLp T)) hAL
  have h3:Integrable (fun x:S=>⟪T x,incrementTensorFixed U⁻¹ A x⟫_ℝ) ρ:=
    increment_memLp_inner_integrable (Lp.memLp T) (incrementTensorFixed_memLp _ hAL)
  have hEq:(∫x:S,⟪(T-incrementTensorFixedLp U T) x,A x⟫_ℝ∂ρ)=
      ∫x:S,⟪T x-incrementTensorFixed U T x,A x⟫_ℝ∂ρ:=by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub T (incrementTensorFixedLp U T),incrementTensorFixedLp_ae U T] with x hx hy
    rw [Pi.sub_apply,hy] at hx
    rw [hx]
  rw [hEq]
  simp_rw [inner_sub_left,inner_sub_right]
  rw [integral_sub h1 h2,integral_sub h1 h3,incrementTensorFixed_adjoint U T A hT hA]

/-- Actual coordinate pairing of Hilbert-valued smooth tests against
an arbitrary true L² tensor. No boundedness hypothesis on T. -/
theorem incrementTensorFixed_difference_components (U:G)(T:Lp H 2 ρ)
    {A:V→H}(hA:ContDiff ℝ ∞ A):
    (∫x:S,⟪(T-incrementTensorFixedLp U T) x,A x⟫_ℝ∂ρ)=
      ∑ i:I,∫x:S,(T x i)*(A x i-(incrementTensorAction U⁻¹ (A (stabilizerValue 0 U x))) i)∂ρ:=by
  let a:S→H:=fun x=>A x
  have ha:Continuous a:=hA.continuous.comp continuous_subtypeVal
  have haL:MemLp a 2 ρ:=actual_normalized_test_memLp ha
  rw [incrementTensorFixed_difference_dual U T ha.measurable haL]
  let L:S→H:=fun x=>a x-incrementTensorFixed U⁻¹ a x
  have hL:MemLp L 2 ρ:=haL.sub (incrementTensorFixed_memLp U⁻¹ haL)
  have hPair(i:I):Integrable (fun x:S=>T x i*L x i) ρ:=by
    have ht:MemLp (fun x:S=>incrementTensorCoeff i (T x)) 2 ρ:=(Lp.memLp T).continuousLinearMap_comp _
    have hl:MemLp (fun x:S=>incrementTensorCoeff i (L x)) 2 ρ:=hL.continuousLinearMap_comp _
    simpa only [Real.inner_apply,incrementTensorCoeff_apply,mul_comm] using increment_memLp_inner_integrable ht hl
  have hEq:(∫x:S,⟪T x,L x⟫_ℝ∂ρ)=∫x:S,∑i:I,T x i*L x i∂ρ:=by
    apply integral_congr_ae (ae_of_all _ fun x=>?_)
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
  change (∫x:S,⟪T x,L x⟫_ℝ∂ρ)=_
  rw [hEq,integral_finsetSum _ (fun i _=>hPair i)]
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae (ae_of_all _ fun x=>?_)
  change T x i*(a x i-incrementTensorFixed U⁻¹ a x i)=_
  rw [incrementTensorFixed,incrementTensorPairRotate,inv_inv]
  rfl

end YauGap.Rotation
