module
public import YauGap.Sampling.LocalCapMajorantMean

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic
open Metric Set Filter MeasureTheory
open scoped ENNReal

variable {n : ℕ}

theorem localCapMajorant_source_lower (n : ℕ) (hn : 2≤n) (μ : Measure (E (n+2))) [IsFiniteMeasure μ]
    (hAtom : ∀ z,μ {z}=0) {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (p : sphere (0:E (n+2)) 1) (u w : E (n+2)→ℝ≥0∞) (hw : Measurable w)
    (z : E (n+2)) (hz : z∈localSphereCapSet p.val (R/4)) :
    ENNReal.ofReal (capInnerRowNearConstant n*R^(-((n:ℝ)-1)))*
      (∫⁻ y in localSphereCapSet p.val (R/4),w y ∂μ)≤localCapMajorant n R p μ u w z := by
  let D:=localSphereCapSet p.val R
  let D₀:=localSphereCapSet p.val (R/4)
  let η:=μ.restrict D₀
  let μD:=μ.restrict D
  let G:=localSphereCapKernel n R p.val
  let A:=ENNReal.ofReal (capInnerRowNearConstant n*R^(-((n:ℝ)-1)))
  have hp:=mem_sphere_zero_iff_norm.mp p.property
  have hη : ∀ᵐ y ∂η,y∈D₀:=ae_restrict_mem (measurableSet_localSphereCapSet p.val (R/4))
  have hηA : η {z}=0 := (Measure.restrict_le_self {z}).trans_eq (hAtom z) |>.antisymm bot_le
  have hOff : ∀ᵐ y ∂η,y≠z := ae_iff.mpr (by simpa using hηA)
  have hSub : D₀⊆D := fun y hy=>⟨ball_subset_ball (by linarith) hy.1,hy.2⟩
  have hRow : ∀ᵐ y ∂η,A≤G z y := by
    filter_upwards [hη,hOff] with y hy hne
    change A≤localSphereCapKernel n R p.val z y
    rw [localSphereCapKernel_eq n R p.val z y (hSub hz) (hSub hy)]
    exact ENNReal.ofReal_le_ofReal (capInnerRow_near n hn p.val z y hp hz.2 hy.2 hR hR1 hz.1
      (ball_subset_ball (by linarith) hy.1) hne.symm)
  calc
    _=∫⁻ y,A*w y ∂η := (lintegral_const_mul _ hw).symm
    _≤∫⁻ y,G z y*w y ∂η := lintegral_mono_ae (hRow.mono fun y hy=>mul_le_mul_left hy _)
    _≤∫⁻ y,G z y*w y ∂μD := lintegral_mono' (Measure.restrict_mono hSub le_rfl) le_rfl
    _≤_ := by
      unfold localCapMajorant localPositiveHarnackMajorant localKernelAction
      exact le_self_add.trans le_self_add

theorem localCapMajorant_source_normalized (n : ℕ) (hn : 2≤n) (μ : Measure (E (n+2))) [IsFiniteMeasure μ]
    (hAtom : ∀ z,μ {z}=0) {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (p : sphere (0:E (n+2)) 1) (u w : E (n+2)→ℝ≥0∞) (hw : Measurable w)
    (z : E (n+2)) (hz : z∈localSphereCapSet p.val (R/4)) :
    ENNReal.ofReal ((R^(n-1))⁻¹)*(∫⁻ y in localSphereCapSet p.val (R/4),w y ∂μ)≤
      (ENNReal.ofReal (capInnerRowNearConstant n))⁻¹*localCapMajorant n R p μ u w z := by
  have hC:=capInnerRowNearConstant_pos n hn
  have he : R^(-((n:ℝ)-1))=(R^(n-1))⁻¹ := by
    have he : ((n-1:ℕ):ℝ)=(n:ℝ)-1:=by push_cast [Nat.cast_sub (show 1≤n by omega)];rfl
    rw [Real.rpow_neg hR.le,←he,Real.rpow_natCast]
  have h := localCapMajorant_source_lower n hn μ hAtom hR hR1 p u w hw z hz
  rw [he,ENNReal.ofReal_mul hC.le] at h
  have h' := mul_le_mul_right h (ENNReal.ofReal (capInnerRowNearConstant n))⁻¹
  rw [←mul_assoc,←mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top,one_mul] at h'
  exact h'

end YauGap.Sampling
