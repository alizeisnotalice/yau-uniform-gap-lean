module
public import YauGap.Rotation.ExponentialCompactKernelDistribution
public import YauGap.Rotation.ExponentialAngularCompactIdentity

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

/-- All inputs of the actual compact angular identity, produced at a
single uniformly small scale on the real normalized short Haar law. -/
structure ActualCompactAngularKernel (μ:Measure G) {a:S}
    (ν:Measure (orthogonalStabilizer (a:V))) (w:V) (t C:ℝ) where
  sharp:SharpShortHaarApprox μ t
  t_pi:t≤Real.pi/2
  inv:MeasurePreserving (Inv.inv:G→G) (shortHaarProbability μ t) (shortHaarProbability μ t)
  radial_integrable:IntegrableOn (fun l=>shortHaarKernel μ ν w t l*
    (sphericalRadialAreaRatio V n*Real.sin l^n)) (Icc 0 t)
  kernel_measurable:Measurable (radialCompactGreen n (sphericalRadialAreaRatio V n) t (shortHaarKernel μ ν w t))
  nonnegative:∀l,0≤radialCompactGreen n (sphericalRadialAreaRatio V n) t (shortHaarKernel μ ν w t) l
  size:∀l∈Ioo 0 t,|radialCompactGreen n (sphericalRadialAreaRatio V n) t (shortHaarKernel μ ν w t) l|≤C*l^(1-(n:ℝ))
  deriv:∀l∈Ioo 0 t,|deriv (radialCompactGreen n (sphericalRadialAreaRatio V n) t (shortHaarKernel μ ν w t)) l|
      ≤C*edgeWeight n (l/t)/l^n
  row_integrable:∀y:S,Integrable (fun x:S=>radialCompactGreen n (sphericalRadialAreaRatio V n) t
    (shortHaarKernel μ ν w t) (sphericalRotationDistance y x)) ρ
  row_bound:∀y:S,(∫x:S,radialCompactGreen n (sphericalRadialAreaRatio V n) t
    (shortHaarKernel μ ν w t) (sphericalRotationDistance y x)∂ρ)≤C*t^2
  distribution:∀y:S,∀{φ:V→ℝ},ContDiff ℝ ∞ φ→
      (∫x:S,radialCompactGreen n (sphericalRadialAreaRatio V n) t (shortHaarKernel μ ν w t)
        (sphericalRotationDistance y x)*(-roundLaplacian φ x)∂ρ)=
        φ y-∫U:G,φ (rotationEvaluation y U)∂shortHaarProbability μ t

theorem exists_actualCompactAngularKernel (hn:2≤n)(μ:Measure G)[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν]:
    ∃ δ C:ℝ,0<δ∧0<C∧∀ t:ℝ,0<t→t<δ→Nonempty (ActualCompactAngularKernel μ ν w t C):=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  obtain ⟨δ₁,C₁,hδ₁,hC₁,H₁⟩:=exists_universal_compact_kernel_distribution hn μ hw haw ν
  obtain ⟨δ₂,hδ₂,H₂⟩:=normalizedShortHaar_inv e
  obtain ⟨δ₃,hδ₃,H₃⟩:=exists_sharpShortHaarApprox (n:=n) μ
  obtain ⟨δ₄,C₄,hδ₄,hC₄,H₄⟩:=radialCompactGreen_shortHaarKernel_bounds n hn
  let δ:=min δ₁ (min δ₂ (min δ₃ (min δ₄ (Real.pi/2))))
  let C:=max C₁ C₄
  refine ⟨δ,C,lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ (lt_min hδ₄ Real.pi_div_two_pos))),
    hC₁.trans_le (le_max_left _ _),?_⟩
  intro t ht hδ
  have ht₁:t<δ₁:=hδ.trans_le (min_le_left _ _)
  have ht₂:t<δ₂:=hδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht₃:t<δ₃:=hδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht₄:t<δ₄:=hδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have htπ:t≤Real.pi/2:=hδ.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨Q⟩:=H₃ t ht ht₃
  obtain ⟨hKm,hK0,_,hKsz,hKrows⟩:=H₁ t ht ht₁
  let wgt:=sphericalRadialAreaRatio V n
  have hwgt:0<wgt:=sphericalRadialAreaRatio_pos n
  have hR:=integrableOn_shortHaarKernel_radialElement (v:=w) μ ν hwgt.le htπ Q.ball_measurable n
  have hInv:=H₂ (μ:=μ) ht.le ht₂ Q.ball_measurable
  have hy:‖(a:V)‖=1:=mem_sphere_zero_iff_norm.mp a.property
  have hD:=H₄ e hy hw haw (μ:=μ) (ν:=ν) («ω»:=wgt) hwgt ht ht₄ Q.ball_measurable
  refine ⟨⟨Q,htπ,hInv,hR,hKm,hK0,?_,?_,fun y=>(hKrows y).1,?_,fun y=> (hKrows y).2.2⟩⟩
  · intro l hl
    rw [abs_of_nonneg (hK0 l)]
    exact (hKsz l hl).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hl.1.le _))
  · intro l hl
    refine ((hD.1 l hl).2.2).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (edgeWeight_nonneg _ _)) (pow_nonneg hl.1.le _)
  · intro y
    exact (hKrows y).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

end YauGap.Rotation
