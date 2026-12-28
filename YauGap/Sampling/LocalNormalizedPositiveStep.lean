module
public import YauGap.Sampling.LocalInnerMeasureScale

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic
open Metric Set Filter MeasureTheory
open scoped ENNReal

/-- Derived actual nested upper step of the physical positive equation.
The two powers normalize the actual same profile and its preceding
profile, rather than defining a new independent source. -/
theorem localNormalized_positive_step (n : ℕ) (hn : 2≤n) :
    ∃ A B : ℝ,0<A∧0<B∧
      ∀ (ρ η : Measure (E (n+2))) [IsFiniteMeasure ρ]
      (hρ : ∀ᵐ y ∂ρ,y∈unitSphere n) (hη : ∀ᵐ y ∂η,y∈unitSphere n)
      (hAtom : ∀ z,ρ {z}=0)
      (p z : E (n+2)) {R r : ℝ} (hR : 0<R) (hR1 : R≤1) (hr : 0<r) (hrR : r≤R/16)
      (hz : z∈localSphereCapSet p (r/2))
      (δ α β V : ℝ≥0∞) (hα : α*δ=β)
      (hScale : ρ.restrict (localSphereCapSet p (R/16))=(δ*ENNReal.ofReal (R^((n:ℝ)-1)))•η)
      (Z W : E (n+2)→ℝ) (hZ : ContinuousOn Z (unitSphere n)) (hW : ContinuousOn W (unitSphere n))
      (hZm : Measurable Z) (hWm : Measurable W)
      (hZ0 : ∀ y∈unitSphere n,0≤Z y) (hW0 : ∀ y∈unitSphere n,0≤W y)
      (U : Set (E (n+2)))
      (hEq : localPositiveSourceDistribution ρ U Z (fun y=>W y-Z y))
      (hU : closedBall p R∩unitSphere n⊆U)
      (hV : (∫⁻ y,α*ENNReal.ofReal (Z y) ∂localNormalizedVolume p R)≤V),
      α*ENNReal.ofReal (Z z)≤ENNReal.ofReal (A*(R/(r/2))^(n+1))*V+
        ENNReal.ofReal B*localKernelAction η (localScaledInversePower ((n:ℝ)-1) R)
          ((localSphereCapSet p r).indicator (fun y=>β*ENNReal.ofReal (W y))) z := by
  obtain ⟨A,B,hA,hB,hUpper⟩:=localPositiveSource_scaled_upper n hn
  refine ⟨A,B,hA,hB,?_⟩
  intro ρ η _ hρ hη hAtom p z R r hR hR1 hr hrR hz δ α β V hα hScale Z W hZ hW hZm hWm hZ0 hW0 U hEq hU hV
  have hUz : closedBall z (r/2)∩unitSphere n⊆U := by
    intro y hy
    apply hU
    refine ⟨mem_closedBall.mpr ?_,hy.2⟩
    linarith [dist_triangle y z p,mem_closedBall.mp hy.1,mem_ball.mp hz.1]
  have hUpper' := hUpper ρ hρ U Z W hZ hW hWm hZ0 hW0 hEq z hz.2 (hAtom z)
    (show 0<r/2 by positivity) (show r/2≤1 by linarith) hUz
  have hVol:=localNormalized_volume_step n p z hR hr hrR hA.le hz.1 Z hZ hZm hZ0 α V hV
  have hSrc:=localNormalized_source_step n ρ η hρ hη p z hR hr hrR hz.1 δ α β hα hScale
    (fun y=>ENNReal.ofReal (W y)) hWm.ennreal_ofReal
  have h' := mul_le_mul_right hUpper' α
  rw [mul_add] at h'
  refine h'.trans (add_le_add hVol ?_)
  rw [show α*(ENNReal.ofReal B*localKernelAction ρ (localInversePower ((n:ℝ)-1) (r/2/2))
      (fun y=>ENNReal.ofReal (W y)) z)=ENNReal.ofReal B*(α*localKernelAction ρ
      (localInversePower ((n:ℝ)-1) (r/4)) (fun y=>ENNReal.ofReal (W y)) z) by
      rw [show r/2/2=r/4 by ring];ac_rfl]
  exact mul_le_mul_right hSrc _

end YauGap.Sampling
