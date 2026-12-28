module
public import YauGap.Rotation.ExponentialGreenAngleMeasure
public import YauGap.Hodge.SphereScalar

@[expose] public noncomputable section
open Set Metric MeasureTheory MeasureTheory.Measure Real
open YauGap.Geometry YauGap.Hodge
open scoped InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

def sphereGlobalGreenKernel (p x:S):ℝ:=
  sphericalGlobalGreenRadial V n (sphericalRotationDistance p x)

theorem sphereGlobalGreenKernel_measurable:
    Measurable (fun p:S×S=>sphereGlobalGreenKernel p.1 p.2):=
  (sphericalGlobalGreen_measurable n).comp
    (Real.continuous_arccos.comp ((continuous_subtypeVal.comp continuous_fst).inner
      (continuous_subtypeVal.comp continuous_snd))).measurable

theorem sphereGlobalGreenKernel_symm (p x:S):
    sphereGlobalGreenKernel p x=sphereGlobalGreenKernel x p:=by
  rw [sphereGlobalGreenKernel,sphereGlobalGreenKernel,sphericalRotationDistance,sphericalRotationDistance,real_inner_comm]

theorem sphereGlobalGreenKernel_L1 (p:S):
    Integrable (sphereGlobalGreenKernel p) ρ ∧ (∫ x,|sphereGlobalGreenKernel p x| ∂ρ)≤π^2/2 :=
  sphericalGlobalGreen_L1 n (EuclideanSpace.basisFun (Fin (n+2)) ℝ) p

/-- Fubini for the singular actual kernel with arbitrary bounded measurable
multipliers on both true probability spheres. -/
theorem sphereGlobalGreen_two_weights_integrable {a b:S→ℝ}
    (ha:Measurable a) (hb:Measurable b) {A B:ℝ} (hA:0≤A) (hB:0≤B)
    (hAb:∀ x,‖a x‖≤A) (hBb:∀ x,‖b x‖≤B):
    Integrable (fun p:S×S=>a p.1*sphereGlobalGreenKernel p.1 p.2*b p.2) (Measure.prod ρ ρ):=by
  let G (p:S×S):ℝ:=a p.1*sphereGlobalGreenKernel p.1 p.2*b p.2
  have hG:Measurable G:=((ha.comp measurable_fst).mul sphereGlobalGreenKernel_measurable).mul
    (hb.comp measurable_snd)
  have hslice (z:S):Integrable (fun x=>G (z,x)) ρ:=
    (((sphereGlobalGreenKernel_L1 z).1).const_mul (a z)).mul_bdd hb.aestronglyMeasurable
      (ae_of_all _ hBb)
  have hbound (z:S):(∫ x,‖G (z,x)‖ ∂ρ)≤A*B*(π^2/2):=by
    have hdom (x:S):‖G (z,x)‖≤(A*B)* |sphereGlobalGreenKernel z x| :=by
      simp only [G,norm_mul,Real.norm_eq_abs (sphereGlobalGreenKernel z x)]
      calc
        _≤(A* |sphereGlobalGreenKernel z x|) *B:=
          mul_le_mul (mul_le_mul_of_nonneg_right (hAb z) (abs_nonneg _)) (hBb x)
            (norm_nonneg _) (mul_nonneg hA (abs_nonneg _))
        _=_:=by ring
    calc
      _≤∫ x,(A*B)* |sphereGlobalGreenKernel z x| ∂ρ:=integral_mono (hslice z).norm
        ((sphereGlobalGreenKernel_L1 z).1.abs.const_mul _) hdom
      _≤_:=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left (sphereGlobalGreenKernel_L1 z).2 (mul_nonneg hA hB)
  apply (integrable_prod_iff hG.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ hslice,?_⟩
  apply Integrable.of_bound hG.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable (A*B*(π^2/2))
  exact ae_of_all _ fun z=>by
    rw [Real.norm_of_nonneg (integral_nonneg (fun x=>norm_nonneg (G (z,x))))]
    exact hbound z

/-- The actual global Green potential of an arbitrary bounded density. -/
def sphereGlobalGreenAverage (a:S→ℝ) (x:S):ℝ:=
  ∫ z,a z*sphereGlobalGreenKernel z x ∂ρ

theorem sphereGlobalGreenAverage_integrable {a:S→ℝ} (ha:Measurable a)
    {A:ℝ} (hA:0≤A) (hAb:∀x,‖a x‖≤A):
    Integrable (sphereGlobalGreenAverage a) ρ:=by
  have h:=sphereGlobalGreen_two_weights_integrable ha (b:=fun _=>1) measurable_const hA
    zero_le_one hAb fun _=>by simp
  change Integrable (fun x:S=>∫ z,a z*sphereGlobalGreenKernel z x∂ρ) ρ
  simpa only [mul_one] using h.integral_prod_right

/-- Exact exchange of the bounded receiver through the true Green convolution. -/
theorem sphereGlobalGreenAverage_pair {a b:S→ℝ} (ha:Measurable a) (hb:Measurable b)
    {A B:ℝ} (hA:0≤A) (hB:0≤B) (hAb:∀x,‖a x‖≤A) (hBb:∀x,‖b x‖≤B):
    (∫ x,sphereGlobalGreenAverage a x*b x ∂ρ)=
      ∫ z,a z*(∫ x,sphereGlobalGreenKernel z x*b x ∂ρ) ∂ρ:=by
  let G (p:S×S):ℝ:=a p.1*sphereGlobalGreenKernel p.1 p.2*b p.2
  have hG:Integrable G (Measure.prod ρ ρ):=sphereGlobalGreen_two_weights_integrable ha hb hA hB hAb hBb
  calc
    _=∫ x,(∫ z,G (z,x)∂ρ) ∂ρ:=by
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by
        change (∫ z,a z*sphereGlobalGreenKernel z x∂ρ)*b x=∫ z,G (z,x)∂ρ
        rw [←integral_mul_const]
    _=∫ p,G p ∂(Measure.prod ρ ρ):=(integral_prod_symm _ hG).symm
    _=∫ z,(∫ x,G (z,x)∂ρ)∂ρ:=integral_prod _ hG
    _=_:=by
      apply integral_congr_ae
      exact ae_of_all _ fun z=>by
        simp only [G]
        simp_rw [mul_assoc]
        rw [integral_const_mul]

theorem sphereGlobalGreenAverage_mean {a:S→ℝ} (ha:Measurable a)
    {A:ℝ} (hA:0≤A) (hAb:∀x,‖a x‖≤A) (hm:∫ x,a x∂ρ=1) (y:S):
    (∫ x,sphereGlobalGreenAverage a x ∂ρ)=∫ x,sphereGlobalGreenKernel y x ∂ρ:=by
  have H:=sphereGlobalGreenAverage_pair (a:=a) (b:=fun _=>1) ha measurable_const hA zero_le_one hAb
    (fun _=>by simp)
  simp only [mul_one] at H
  rw [H]
  have hconst(z:S):(∫ x,sphereGlobalGreenKernel z x∂ρ)=∫ x,sphereGlobalGreenKernel y x∂ρ:=
    sphericalGlobalGreen_mean_independent n (EuclideanSpace.basisFun (Fin (n+2)) ℝ) z y
  simp_rw [hconst]
  rw [integral_mul_const,hm,one_mul]

end YauGap.Rotation
