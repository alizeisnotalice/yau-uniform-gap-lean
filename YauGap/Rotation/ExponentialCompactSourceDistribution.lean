module
public import YauGap.Rotation.ExponentialCompactKernelDistribution
public import YauGap.Rotation.ExponentialPoissonScalarDistribution
public import YauGap.Rotation.ExponentialAngularScalarDifference

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

def compactChargePotential (m:Measure S)(K:ℝ→ℝ)(b:S→ℝ)(x:S):ℝ:=
  ∫y:S,b y*K (sphericalRotationDistance y x)∂m

theorem compactChargePotential_product_integrable (m:Measure S)[IsFiniteMeasure m]
    {K:ℝ→ℝ}(hK:Measurable K)(hK0:∀l,0≤K l)
    {C:ℝ}(hKi:∀y:S,Integrable (fun x:S=>K (sphericalRotationDistance y x)) ρ)
    (hKb:∀y:S,(∫x:S,K (sphericalRotationDistance y x)∂ρ)≤C):
    Integrable (fun z:S×S=>K (sphericalRotationDistance z.1 z.2)) (m.prod ρ):=by
  let F(z:S×S):ℝ:=K (sphericalRotationDistance z.1 z.2)
  have hFm:Measurable F:=hK.comp ((Real.continuous_arccos.comp
    ((continuous_subtypeVal.comp continuous_fst).inner (continuous_subtypeVal.comp continuous_snd))).measurable)
  apply (integrable_prod_iff hFm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ hKi,?_⟩
  apply (integrable_const C).mono' hFm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  apply ae_of_all
  intro y
  change ‖∫x:S,‖K (sphericalRotationDistance y x)‖∂ρ‖≤C
  rw [Real.norm_of_nonneg (integral_nonneg fun _=>norm_nonneg _)]
  simp_rw [Real.norm_of_nonneg (hK0 _)]
  exact hKb y

/-- True compact source convolution distribution. The Fubini kernel is
integrable using its actual uniform O(t²) spherical row. -/
theorem compactChargePotential_distribution (m:Measure S)[IsFiniteMeasure m]
    {K:ℝ→ℝ}(hK:Measurable K)(hK0:∀l,0≤K l)
    {C:ℝ}(hKi:∀y:S,Integrable (fun x:S=>K (sphericalRotationDistance y x)) ρ)
    (hKb:∀y:S,(∫x:S,K (sphericalRotationDistance y x)∂ρ)≤C)
    (I:Measure G)[IsProbabilityMeasure I]
    (hKD:∀y:S,∀ {φ:V→ℝ},ContDiff ℝ ∞ φ→
      (∫x:S,K (sphericalRotationDistance y x)*(-roundLaplacian φ x)∂ρ)=
        φ y-∫U:G,φ (rotationEvaluation y U)∂I)
    {b:S→ℝ}(hb:Measurable b){D:ℝ}(hbB:∀x,‖b x‖≤D)
    {φ:V→ℝ}(hφ:ContDiff ℝ ∞ φ):
    (∫x:S,compactChargePotential m K b x*(-roundLaplacian φ x)∂ρ)=
      (∫y:S,b y*φ y∂m)-
      ∫U:G,∫y:S,b y*φ (rotationEvaluation y U)∂m∂I:=by
  have hFi:=compactChargePotential_product_integrable m hK hK0 (C:=C) hKi hKb
  let L(x:S):ℝ:= -roundLaplacian φ x
  have hL:Continuous L:=((continuous_roundLaplacian hφ).comp continuous_subtypeVal).neg
  obtain ⟨A,hA,hLB⟩:=continuous_sphere_bounded hL
  have hI:Integrable (fun z:S×S=>b z.1*K (sphericalRotationDistance z.1 z.2)*L z.2) (m.prod ρ):=
    (hFi.bdd_mul (hb.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun z=>hbB z.1)).mul_bdd
      (hL.measurable.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun z=>hLB z.2)
  have hBφ:Measurable (fun x:S=>φ x):=(hφ.continuous.comp continuous_subtypeVal).measurable
  obtain ⟨E,hE,hEB⟩:=continuous_sphere_bounded (hφ.continuous.comp continuous_subtypeVal)
  let F(z:G×S):ℝ:=b z.2*φ (rotationEvaluation z.2 z.1)
  have hFm:Measurable F:=(hb.comp measurable_snd).mul (hBφ.comp continuous_rotation_eval_joint.measurable)
  have hF:Integrable F (I.prod m):=Integrable.of_bound hFm.aestronglyMeasurable (D*E)
    (ae_of_all _ fun z=>by
      change ‖b z.2*φ (rotationEvaluation z.2 z.1)‖≤_
      rw [norm_mul]
      exact mul_le_mul (hbB _) (hEB _) (norm_nonneg _) ((norm_nonneg (b z.2)).trans (hbB z.2)))
  have hBtest:Integrable (fun y:S=>b y*φ y) m:=Integrable.of_bound (hb.mul hBφ).aestronglyMeasurable (D*E)
    (ae_of_all _ fun y=>by change ‖b y*φ y‖≤_;rw [norm_mul];exact mul_le_mul (hbB _) (hEB _) (norm_nonneg _) ((norm_nonneg (b y)).trans (hbB y)))
  have hSwap:Integrable (fun y:S=>b y*(∫U:G,φ (rotationEvaluation y U)∂I)) m:=by
    refine hF.integral_prod_right.congr ?_
    exact ae_of_all _ fun y=>by change (∫U:G,b y*φ (rotationEvaluation y U)∂I)=_;rw [integral_const_mul]
  calc
    _=∫x:S,∫y:S,b y*K (sphericalRotationDistance y x)*L x∂m∂ρ:=by
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by
        change (∫y:S,b y*K (sphericalRotationDistance y x)∂m)*L x=∫y:S,b y*K (sphericalRotationDistance y x)*L x∂m
        rw [integral_mul_const]
    _=∫y:S,∫x:S,b y*K (sphericalRotationDistance y x)*L x∂ρ∂m:=(integral_integral_swap hI).symm
    _=∫y:S,b y*(φ y-∫U:G,φ (rotationEvaluation y U)∂I)∂m:=by
      apply integral_congr_ae
      apply ae_of_all
      intro y
      calc
        _=b y*(∫x:S,K (sphericalRotationDistance y x)*L x∂ρ):=by
          simp_rw [mul_assoc,integral_const_mul]
        _=_:=by rw [show (∫x:S,K (sphericalRotationDistance y x)*L x∂ρ)=_ from hKD y hφ]
    _=(∫y:S,b y*φ y∂m)-(∫y:S,b y*(∫U:G,φ (rotationEvaluation y U)∂I)∂m):=by
      simp_rw [mul_sub]
      rw [integral_sub hBtest hSwap]
    _=_:=by
      have he:(∫y:S,b y*(∫U:G,φ (rotationEvaluation y U)∂I)∂m)=∫y:S,∫U:G,F (U,y)∂I∂m:=by
        apply integral_congr_ae
        exact ae_of_all _ fun y=>by change b y*(∫U:G,φ (rotationEvaluation y U)∂I)=∫U:G,b y*φ (rotationEvaluation y U)∂I; rw [integral_const_mul]
      rw [he,(integral_integral_swap hF).symm]

end YauGap.Rotation
