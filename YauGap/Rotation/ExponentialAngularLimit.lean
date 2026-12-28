module
public import YauGap.Rotation.ExponentialAngularAlgebra
public import YauGap.Rotation.ExponentialAngularJoint
public import YauGap.Rotation.ExponentialSharpApproxLimit

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

abbrev AngularPairDomain (a:RoundSphere n) :=
  (RoundSphere n×RoundSphere n)×orthogonalStabilizer (a:LocalAmbient n)

/-- True signed pair charge, before weighting by a density on the same
actual Haar fiber. -/
def angularPairCharge {a:S} (w:V) (f g:S→ℝ) (N N':S→V) (p:AngularPairDomain a):ℝ:=
  f p.1.1*g p.1.2*(1-⟪N' p.1.2,stabilizerValue (0:V) (gaugeRotation a w p.1.1 p.1.2 p.2) (N p.1.1)⟫_ℝ^2)

theorem angularPairCharge_integrable {a:S} (w:V) (m m':Measure S) [IsFiniteMeasure m][IsFiniteMeasure m']
    (ν:Measure (orthogonalStabilizer (a:V)))[IsProbabilityMeasure ν]
    {f g:S→ℝ}{N N':S→V}(hf:Measurable f)(hg:Measurable g)(hN:Measurable N)(hN':Measurable N')
    {B:ℝ}(hB:0≤B)(hfB:∀x,‖f x‖≤B)(hgB:∀x,‖g x‖≤B)
    (hNu:∀x,‖N x‖=1)(hN'u:∀x,‖N' x‖=1):
    Integrable (angularPairCharge (a:=a) w f g N N') ((m.prod m').prod ν):=by
  let R(p:AngularPairDomain a):G:=gaugeRotation a w p.1.1 p.1.2 p.2
  have hR:Measurable R:=gaugeRotation_measurable a w
  have hU:Measurable (fun p:AngularPairDomain a=>stabilizerValue (0:V) (R p) (N p.1.1)):=
    (show Continuous (fun p:(V→L[ℝ]V)×V=>p.1 p.2) from continuous_fst.clm_apply continuous_snd).measurable.comp
      (((isometry_stabilizerValue (0:V)).continuous.measurable.comp hR).prodMk
        (hN.comp (measurable_fst.comp measurable_fst)))
  have hJ:Measurable (fun p:AngularPairDomain a=>⟪N' p.1.2,stabilizerValue (0:V) (R p) (N p.1.1)⟫_ℝ):=
    (show Continuous (fun p:V×V=>⟪p.1,p.2⟫_ℝ) from continuous_fst.inner continuous_snd).measurable.comp
      ((hN'.comp (measurable_snd.comp measurable_fst)).prodMk hU)
  have hm:Measurable (angularPairCharge (a:=a) w f g N N'):=
    ((hf.comp (measurable_fst.comp measurable_fst)).mul (hg.comp (measurable_snd.comp measurable_fst))).mul
      (measurable_const.sub (hJ.pow_const 2))
  apply Integrable.of_bound hm.aestronglyMeasurable (B^2)
  apply ae_of_all
  intro p
  have hN₁:‖stabilizerValue (0:V) (R p) (N p.1.1)‖=1:=(ContinuousLinearMap.norm_map_of_mem_unitary
    (R p).1.property _).trans (hNu _)
  have hi:=abs_real_inner_le_norm (N' p.1.2) (stabilizerValue (0:V) (R p) (N p.1.1))
  rw [hN₁,hN'u,one_mul] at hi
  have hQ:0≤1-⟪N' p.1.2,stabilizerValue (0:V) (R p) (N p.1.1)⟫_ℝ^2:=by
    nlinarith [abs_nonneg ⟪N' p.1.2,stabilizerValue (0:V) (R p) (N p.1.1)⟫_ℝ,
      sq_abs ⟪N' p.1.2,stabilizerValue (0:V) (R p) (N p.1.1)⟫_ℝ]
  change ‖f p.1.1*g p.1.2*(1-⟪N' p.1.2,stabilizerValue (0:V) (R p) (N p.1.1)⟫_ℝ^2)‖≤_
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hQ]
  have hQle:1-⟪N' p.1.2,stabilizerValue (0:V) (R p) (N p.1.1)⟫_ℝ^2≤1:=sub_le_self _ (sq_nonneg _)
  refine (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hQle).trans ?_
  rw [pow_two]
  exact mul_le_mul (hfB _) (hgB _) (norm_nonneg _) hB

/-- Actual sharp limit of the complete angular triple integral, for
arbitrary finite source and receiver measures and signed bounded charges.
The sharp indicator is retained even on boundary fibers. -/
theorem angularPairCharge_sharp_limit {a:S}{μ:Measure G}[IsProbabilityMeasure μ]{t:ℝ}
    (A:@SharpShortHaarApprox n μ t) (w:V)
    (m m':Measure S) [IsFiniteMeasure m][IsFiniteMeasure m']
    (ν:Measure (orthogonalStabilizer (a:V)))[IsProbabilityMeasure ν]
    {f g:S→ℝ}{N N':S→V}(hf:Measurable f)(hg:Measurable g)(hN:Measurable N)(hN':Measurable N')
    {B:ℝ}(hB:0≤B)(hfB:∀x,‖f x‖≤B)(hgB:∀x,‖g x‖≤B)
    (hNu:∀x,‖N x‖=1)(hN'u:∀x,‖N' x‖=1):
    Tendsto (fun i=>∫ p:AngularPairDomain a,A.groupDensity i (gaugeRotation a w p.1.1 p.1.2 p.2)*
      angularPairCharge (a:=a) w f g N N' p ∂(m.prod m').prod ν) atTop
      (𝓝 (∫ p:AngularPairDomain a,sharpShortHaarDensity (n:=n) μ t (gaugeRotation a w p.1.1 p.1.2 p.2)*
        angularPairCharge (a:=a) w f g N N' p ∂(m.prod m').prod ν)) :=
  A.integral_comp_limit ((m.prod m').prod ν) _ (gaugeRotation_measurable a w) _
    (angularPairCharge_integrable w m m' ν hf hg hN hN' hB hfB hgB hNu hN'u)

end YauGap.Rotation
