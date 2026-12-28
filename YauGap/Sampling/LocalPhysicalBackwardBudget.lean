module
public import YauGap.Sampling.LocalPhysicalMixedHarnack

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic
open Metric Set Filter MeasureTheory
open scoped ENNReal

variable {n : ℕ}

noncomputable def localNormalizedTrace (ρ : Measure (E (n+2))) (p : E (n+2)) (R : ℝ) :
    Measure (E (n+2)) := ENNReal.ofReal ((R^(n-1))⁻¹)•ρ.restrict (localSphereCapSet p (R/4))

noncomputable def localNormalizedVolume (p : E (n+2)) (R : ℝ) :
    Measure (E (n+2)) := ENNReal.ofReal ((R^(n+1))⁻¹)•(sphereVolume n).restrict (localSphereCapSet p (R/4))

theorem localNormalizedTrace_integral (ρ : Measure (E (n+2))) (p : E (n+2)) (R : ℝ) (f : E (n+2)→ℝ≥0∞) :
    (∫⁻ y,f y ∂localNormalizedTrace ρ p R)=ENNReal.ofReal ((R^(n-1))⁻¹)*(∫⁻ y in localSphereCapSet p (R/4),f y ∂ρ) := by
  rw [localNormalizedTrace,lintegral_smul_measure]
  rfl

theorem localNormalizedVolume_integral (p : E (n+2)) (R : ℝ) (f : E (n+2)→ℝ≥0∞) :
    (∫⁻ y,f y ∂localNormalizedVolume p R)=ENNReal.ofReal ((R^(n+1))⁻¹)*(∫⁻ y in localSphereCapSet p (R/4),f y ∂sphereVolume n) := by
  rw [localNormalizedVolume,lintegral_smul_measure]
  rfl

/-- The actual common sequence normalized at its output index m, from
the exact mixed Harnack on the physical inner cap. This converts the
two proved budgets into the original simultaneous backward integral
bounds without requiring positivity of the center value. -/
theorem localPhysical_backward_budget (ρ : Measure (E (n+2))) [IsFiniteMeasure ρ]
    (p : E (n+2)) (R : ℝ) (hp : ‖p‖=1) (hR : 0<R)
    (m : ℕ) (hm : 1≤m) (C : ℝ≥0∞) (hC : 1≤C) (hCt : C≠⊤)
    (F : ℕ→E (n+2)→ℝ≥0∞) (hF : ∀ j,Measurable (F j))
    (hH : ∀ j,1≤j→j≤m→∀ z∈localSphereCapSet p (R/4),
      (∫⁻ y,F j y ∂localNormalizedVolume p R)+(∫⁻ y,F (j-1) y ∂localNormalizedTrace ρ p R)≤C*F j z) :
    let μ:=localNormalizedTrace ρ p R
    let ν:=localNormalizedVolume p R
    let δ:=μ univ
    (∀ j<m,(∫⁻ y,δ^(m-j)*F j y ∂μ)≤δ*(C^m*F m p)) ∧
    (∀ j,1≤j→j≤m→(∫⁻ y,δ^(m-j)*F j y ∂ν)≤C^m*F m p) := by
  dsimp only
  let μ:=localNormalizedTrace ρ p R
  let ν:=localNormalizedVolume p R
  let δ:=μ univ
  let I:=fun j=>∫⁻ y,F j y ∂μ
  let V:=fun j=>∫⁻ y,F j y ∂ν
  have hOn : ∀ᵐ y ∂μ,y∈localSphereCapSet p (R/4):=Measure.ae_smul_measure
    (ae_restrict_mem (measurableSet_localSphereCapSet p (R/4))) _
  have hTop : V m+I (m-1)≤C*F m p := hH m hm le_rfl p ⟨mem_ball_self (by positivity),hp⟩
  have hStep (j:ℕ) (hj:1≤j) (hjm:j<m) : δ*(V j+I (j-1))≤C*I j :=
    localPositive_backward_step μ (V j) (I (j-1)) C (F j) hCt
      (hOn.mono fun z hz=>hH j hj hjm.le z hz) (hF j)
  obtain ⟨hI,hV⟩:=localPositive_backward_budget m hm δ C (F m p) hC I V hTop hStep
  constructor
  · intro j hj
    change (∫⁻ y,δ^(m-j)*F j y ∂μ)≤_
    rw [lintegral_const_mul _ (hF j)]
    change δ^(m-j)*I j≤δ*(C^m*F m p)
    have he : m-j=m-1-j+1:=by omega
    rw [he,pow_succ]
    exact (by
      calc
        _=δ*(δ^(m-1-j)*I j):=by ac_rfl
        _≤_:=mul_le_mul_right (hI j hj) _)
  · intro j hj hjm
    change (∫⁻ y,δ^(m-j)*F j y ∂ν)≤_
    rw [lintegral_const_mul _ (hF j)]
    exact hV j hj hjm

end YauGap.Sampling
