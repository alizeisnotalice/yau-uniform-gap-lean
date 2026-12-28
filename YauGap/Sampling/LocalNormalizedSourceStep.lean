module
public import YauGap.Sampling.LocalPhysicalBackwardBudget
public import YauGap.Sampling.LocalNormalizedInnerGrowth
public import YauGap.Sampling.LocalPositiveSourceScale

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic
open Metric Set Filter MeasureTheory
open scoped ENNReal

variable {n : ℕ}

theorem localInversePower_lt_radius_mono (a : ℝ) {r R : ℝ} (hr : r≤R) (x y : E (n+2)) :
    localInversePower a r x y≤localInversePower a R x y := by
  unfold localInversePower
  by_cases h:(x,y)∈{q:E (n+2)×E (n+2)|0<dist q.2 q.1∧dist q.2 q.1<2*r}
  · rw [indicator_of_mem h,indicator_of_mem (show (x,y)∈
      {q:E (n+2)×E (n+2)|0<dist q.2 q.1∧dist q.2 q.1<2*R} from ⟨h.1,h.2.trans_le (by linarith)⟩)]
  · rw [indicator_of_notMem h];exact bot_le

/-- True physical first-order potential on a nested cap: exactly the
same preceding function and the same actual source, normalized by
the inner mass. No model kernel replaces the original kernel. -/
theorem localNormalized_source_step (n : ℕ) (ρ η : Measure (E (n+2)))
    (hρ : ∀ᵐ y ∂ρ,y∈unitSphere n) (hη : ∀ᵐ y ∂η,y∈unitSphere n)
    (p z : E (n+2)) {R r : ℝ} (hR : 0<R) (hr : 0<r) (hrR : r≤R/16)
    (hz : z∈ball p (r/2)) (δ α β : ℝ≥0∞) (hα : α*δ=β)
    (hScale : ρ.restrict (localSphereCapSet p (R/16))=
      (δ*ENNReal.ofReal (R^((n:ℝ)-1)))•η)
    (W : E (n+2)→ℝ≥0∞) (hW : Measurable W) :
    α*localKernelAction ρ (localInversePower ((n:ℝ)-1) (r/4)) W z≤
      localKernelAction η (localScaledInversePower ((n:ℝ)-1) R)
        ((localSphereCapSet p r).indicator (fun y=>β*W y)) z := by
  let D:=localSphereCapSet p (R/16)
  let D':=localSphereCapSet p r
  let k := localInversePower (X:=E (n+2)) ((n:ℝ)-1) (r/4)
  let A:=ENNReal.ofReal (R^((n:ℝ)-1))
  let K:=localScaledInversePower (X:=E (n+2)) ((n:ℝ)-1) R
  have hKm : Measurable (fun y=>k z y):=(measurable_localInversePower _ _).comp (measurable_const.prodMk measurable_id)
  have hSupp (y:E (n+2)) (hy:y∈unitSphere n) (hyOut:y∉D') : k z y=0 := by
    unfold k localInversePower
    apply indicator_of_notMem _ _
    intro h
    have hd : dist y z<r/2:=by have hh:=h.2;dsimp at hh;linarith
    have hp : dist y p<r := (dist_triangle y z p).trans_lt (by linarith [mem_ball.mp hz])
    exact hyOut ⟨mem_ball.mpr hp,hy⟩
  have hSub:D'⊆D:=fun y hy=>⟨ball_subset_ball hrR hy.1,hy.2⟩
  have hI : localKernelAction ρ k W z=∫⁻ y,k z y*W y ∂ρ.restrict D := by
    unfold localKernelAction
    rw [←lintegral_indicator (measurableSet_localSphereCapSet p (R/16))]
    apply lintegral_congr_ae
    filter_upwards [hρ] with y hy
    by_cases h:y∈D
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,hSupp y hy (fun h'=>h (hSub h')),zero_mul]
  have hS : ∀ y, W y*k z y = W y*k z y := fun _=>rfl
  calc
    _=α*(∫⁻ y,k z y*W y ∂ρ.restrict D) := by rw [hI]
    _=α*((δ*A)*(∫⁻ y,k z y*W y ∂η)) := by rw [hScale,lintegral_smul_measure];rfl
    _=A*β*(∫⁻ y,k z y*W y ∂η) := by rw [←mul_assoc,←mul_assoc,hα];ac_rfl
    _=∫⁻ y,A*β*(k z y*W y) ∂η := (lintegral_const_mul _ (hKm.mul hW)).symm
    _≤_ := by
      unfold localKernelAction
      apply lintegral_mono_ae
      filter_upwards [hη] with y hy
      by_cases hyD:y∈D'
      · rw [indicator_of_mem hyD]
        have hk:=localInversePower_lt_radius_mono ((n:ℝ)-1) (show r/4≤R by linarith) z y
        change A*β*(k z y*W y)≤(A*localInversePower ((n:ℝ)-1) R z y)*(β*W y)
        rw [show A*β*(k z y*W y)=(A*k z y)*(β*W y) by ac_rfl]
        exact mul_le_mul_left (mul_le_mul_right hk _) _
      · rw [indicator_of_notMem hyD,hSupp y hy hyD]
        simp

end YauGap.Sampling
