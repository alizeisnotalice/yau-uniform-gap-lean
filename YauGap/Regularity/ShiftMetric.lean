module

public import YauGap.Regularity.Shift
public import YauGap.Green.Gradient

/-! # Smoothness of the metric under parameter translations -/

@[expose] public noncomputable section

namespace YauGap.Regularity

open Geometry Filter Function Set
open scoped ContDiff Topology InnerProductSpace Matrix

variable {n : ℕ} {M : Set (E (n+2))} {U : Set (E n)} {X : E n → E (n+2)}
    {η : E n → ℝ} {h x : E n}

/-- The parameter and the coordinate vary together in these determinant rules. -/
theorem joint_det {A : E n × E n → Matrix (Fin n) (Fin n) ℝ} {z : E n × E n}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) z) :
    ContDiffAt ℝ ∞ (fun y => (A y).det) z := by
  simp_rw [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (contDiffAt_prod (fun i _ => hA (σ i) i))

theorem joint_inverse_entry {A : E n × E n → Matrix (Fin n) (Fin n) ℝ} {z : E n × E n}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) z) (hdet : (A z).det ≠ 0)
    (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun y => (A y)⁻¹ i j) z := by
  have hAdj : ContDiffAt ℝ ∞ (fun y => (A y).adjugate i j) z := by
    simp_rw [Matrix.adjugate_apply]
    apply joint_det
    intro a b
    by_cases ha : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact contDiffAt_const
    · simpa only [Matrix.updateRow_ne ha] using hA a b
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((joint_det hA).inv hdet).mul hAdj

/-- Jointly smooth deformed parametrization. -/
def shiftedChart (X : E n → E (n+2)) (η : E n → ℝ) (z : E n × E n) : E (n+2) :=
  X (shift η z.1 z.2)

theorem smooth_shiftedChart (hX : Patch M U X) (hη : ContDiff ℝ ∞ η)
    (hx : shift η h x ∈ U) : ContDiffAt ℝ ∞ (shiftedChart X η) (h,x) :=
  (hX.2.1.contDiffAt (hX.1.mem_nhds hx)).comp (h,x) (smooth_shift_joint hη).contDiffAt

theorem shift_fderiv_eq (hX : Patch M U X) (hη : ContDiff ℝ ∞ η)
    (hx : shift η h x ∈ U) :
    fderiv ℝ (X ∘ shift η h) x =
      (fderiv ℝ (shiftedChart X η) (h,x)).comp (ContinuousLinearMap.inr ℝ (E n) (E n)) := by
  have hd := ((smooth_shiftedChart hX hη hx).differentiableAt (by simp)).hasFDerivAt
  exact (hd.comp x ((hasFDerivAt_const h x).prodMk (hasFDerivAt_id x))).fderiv


theorem smooth_shift_fderiv (hX : Patch M U X) (hη : ContDiff ℝ ∞ η)
    (hx : shift η h x ∈ U) :
    ContDiffAt ℝ ∞ (fun z : E n × E n => fderiv ℝ (X ∘ shift η z.1) z.2) (h,x) := by
  have he := (smooth_shift_joint hη).continuous.continuousAt
    (x := (h,x)) |>.eventually (hX.1.eventually_mem hx)
  have hd := (smooth_shiftedChart hX hη hx).fderiv_right (m := ∞) (by simp)
  refine (hd.clm_comp (contDiffAt_const (c := ContinuousLinearMap.inr ℝ (E n) (E n)))).congr_of_eventuallyEq ?_
  exact he.mono fun _ hy => shift_fderiv_eq hX hη hy

theorem smooth_shift_metric_entry (hX : Patch M U X) (hη : ContDiff ℝ ∞ η)
    (hx : shift η h x ∈ U) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun z : E n × E n => metric (X ∘ shift η z.1) z.2 i j) (h,x) := by
  have hd := smooth_shift_fderiv hX hη hx
  have hv (k : Fin n) := hd.clm_apply (contDiffAt_const (c := coordinateVector k))
  exact (hv i).inner ℝ (hv j)

theorem smooth_shift_jacobian (hX : Patch M U X) (hη : ContDiff ℝ ∞ η)
    (hx : shift η h x ∈ U) (hreg : Injective (fderiv ℝ (X ∘ shift η h) x)) :
    ContDiffAt ℝ ∞ (fun z : E n × E n => Area.jacobian (X ∘ shift η z.1) z.2) (h,x) :=
  (joint_det (A := fun z => metric (X ∘ shift η z.1) z.2)
    (smooth_shift_metric_entry hX hη hx)).sqrt (localGram_det_ne_zero hreg)

end YauGap.Regularity
