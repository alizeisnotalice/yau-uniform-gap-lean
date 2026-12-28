module
public import YauGap.Sampling.LocalNormalizedVolumeStep

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic
open Metric Set Filter MeasureTheory
open scoped ENNReal

variable {n : ℕ}

theorem localCap_ball_mass_eq (ρ : Measure (E (n+2))) (hρ : ∀ᵐ y ∂ρ,y∈unitSphere n)
    (p : E (n+2)) (r : ℝ) :
    ρ (localSphereCapSet p r)=ρ (ball p r) := by
  apply measure_congr
  filter_upwards [hρ] with y hy
  simp [localSphereCapSet,hy]

theorem localNormalizedTrace_mass (ρ : Measure (E (n+2))) (hρ : ∀ᵐ y ∂ρ,y∈unitSphere n)
    (p : E (n+2)) (R : ℝ) :
    localNormalizedTrace ρ p R univ = ENNReal.ofReal ((R^(n-1))⁻¹)*ρ (ball p (R/4)) := by
  rw [localNormalizedTrace,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    localCap_ball_mass_eq ρ hρ,smul_eq_mul]

theorem localInnerMeasure_scale_exact (ρ : Measure (E (n+2))) [IsFiniteMeasure ρ]
    (hρ : ∀ᵐ y ∂ρ,y∈unitSphere n) (p : E (n+2)) {R : ℝ} (hR : 0<R) (hn : 1≤n) :
    let δ:=localNormalizedTrace ρ p R univ
    let η:=localInnerMeasure ρ p R
    (∀ᵐ y ∂η,y∈unitSphere n)∧
      ρ.restrict (localSphereCapSet p (R/16))=(δ*ENNReal.ofReal (R^((n:ℝ)-1)))•η := by
  dsimp only
  let δ:=localNormalizedTrace ρ p R univ
  let η:=localInnerMeasure ρ p R
  let m:=ρ (ball p (R/4))
  let D:=localSphereCapSet p (R/16)
  have hSub:D⊆ball p (R/4):=fun y hy=>ball_subset_ball (by linarith) hy.1
  have hη : ∀ᵐ y ∂η,y∈unitSphere n :=
    Measure.ae_smul_measure (ae_restrict_of_ae hρ) _
  have hRp : 0<R^(n-1):=pow_pos hR _
  have hRcast : R^((n:ℝ)-1)=R^(n-1) := by
    have hh:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by push_cast [Nat.cast_sub hn];rfl
    rw [←hh,Real.rpow_natCast]
  have hδ : δ*ENNReal.ofReal (R^((n:ℝ)-1))=m := by
    change localNormalizedTrace ρ p R univ*ENNReal.ofReal (R^((n:ℝ)-1))=m
    rw [localNormalizedTrace_mass ρ hρ,hRcast,mul_comm _ (ENNReal.ofReal (R^(n-1))),←mul_assoc,
      ←ENNReal.ofReal_mul hRp.le,mul_inv_cancel₀ hRp.ne',ENNReal.ofReal_one,one_mul]
  refine ⟨hη,?_⟩
  change ρ.restrict D=(δ*ENNReal.ofReal (R^((n:ℝ)-1)))•η
  rw [hδ]
  by_cases hm:m=0
  · have hD : ρ D=0 := (measure_mono hSub).trans_eq hm |>.antisymm bot_le
    rw [hm,zero_smul,Measure.restrict_eq_zero.mpr hD]
  · change ρ.restrict D=m•(m⁻¹•ρ.restrict D)
    rw [smul_smul,ENNReal.mul_inv_cancel hm (measure_ne_top _ _),one_smul]

/-- A normalized surface L¹ budget controls the actual probability-scale
input on the smaller patch after dividing by its exact mass. -/
theorem localInnerMeasure_trace_budget (ρ : Measure (E (n+2))) [IsFiniteMeasure ρ]
    (hρ : ∀ᵐ y ∂ρ,y∈unitSphere n) (p : E (n+2)) {R : ℝ} (hR : 0<R)
    (hMass : ρ (ball p (R/4))≠0)
    (f : E (n+2)→ℝ≥0∞) (V : ℝ≥0∞)
    (hBudget : (∫⁻ y,f y ∂localNormalizedTrace ρ p R)≤localNormalizedTrace ρ p R univ*V) :
    (∫⁻ y,f y ∂localInnerMeasure ρ p R)≤V := by
  let m:=ρ (ball p (R/4))
  let δ:=localNormalizedTrace ρ p R univ
  let C:=ENNReal.ofReal ((R^(n-1))⁻¹)
  have hC : C≠0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hR _))).ne'
  have hCt : C≠⊤:=ENNReal.ofReal_ne_top
  have hD : localSphereCapSet p (R/16)⊆localSphereCapSet p (R/4) :=
    fun y hy=>⟨ball_subset_ball (by linarith) hy.1,hy.2⟩
  have hδ : δ=C*m:=localNormalizedTrace_mass ρ hρ p R
  have hI : C*(∫⁻ y,f y ∂ρ.restrict (localSphereCapSet p (R/16)))≤C*(m*V) := by
    calc
      _≤C*(∫⁻ y,f y ∂ρ.restrict (localSphereCapSet p (R/4))) :=
        mul_le_mul_right (lintegral_mono' (Measure.restrict_mono hD le_rfl) le_rfl) _
      _≤δ*V := by simpa only [localNormalizedTrace_integral] using hBudget
      _=_:=by rw [hδ,mul_assoc]
  have hI' : (∫⁻ y,f y ∂ρ.restrict (localSphereCapSet p (R/16)))≤m*V := by
    have h:=mul_le_mul_right hI C⁻¹
    rw [←mul_assoc,←mul_assoc,ENNReal.inv_mul_cancel hC hCt,one_mul,one_mul] at h
    exact h
  rw [localInnerMeasure,lintegral_smul_measure]
  change m⁻¹*(∫⁻ y,f y ∂ρ.restrict (localSphereCapSet p (R/16)))≤V
  exact (mul_le_mul_right hI' _).trans_eq (by rw [←mul_assoc,ENNReal.inv_mul_cancel hMass (measure_ne_top _ _),one_mul])

end YauGap.Sampling
