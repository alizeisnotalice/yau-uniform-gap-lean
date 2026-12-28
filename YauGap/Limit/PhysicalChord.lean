module

public import YauGap.Limit.PhysicalNormalData
public import YauGap.Limit.GluedSegment

@[expose] public noncomputable section

open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology NNReal
open MeasureTheory Set Filter Function Metric
open YauGap.Harmonic YauGap.Geometry YauGap.Separation

namespace YauGap.Limit

variable {n : ℕ}

def physicalChord (x y : E (n+2)) (t : ℝ) : E (n+2) := x+t • (y-x)

theorem physicalChord_eq (x y : E (n+2)) (t : ℝ) :
    physicalChord x y t = (1-t) • x + t • y := by
  simp only [physicalChord,smul_sub,sub_smul,one_smul]
  abel

theorem physicalChord_norm_le {x y : E (n+2)} (hx : ‖x‖=1) (hy : ‖y‖=1)
    {t:ℝ} (ht:t∈Icc 0 1) : ‖physicalChord x y t‖≤1 := by
  rw [physicalChord_eq]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),
    abs_of_nonneg ht.1,hx,hy]
  ring

theorem normalizedPhysicalChord_unit {z : E (n+2)} (hz : z≠0) : ‖radialRetraction z‖=1 := by
  rw [radialRetraction,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

theorem physicalChord_inner_cap {p x y : E (n+2)} (hp : ‖p‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    {R:ℝ} (hR:0<R) (hRx:dist x p<R) (hRy:dist y p<R) {t:ℝ} (ht:t∈Icc 0 1) :
    1-R^2/2 < ⟪p,physicalChord x y t⟫_ℝ := by
  have hX:1-R^2/2<⟪p,x⟫_ℝ:=by
    rw [dist_eq_norm] at hRx
    have hSq := norm_sub_sq_real x p
    rw [hx,hp,real_inner_comm] at hSq
    nlinarith [sq_nonneg (‖x-p‖-R),mul_pos (sub_pos.mpr hRx) (add_pos_of_nonneg_of_pos (norm_nonneg (x-p)) hR)]
  have hY:1-R^2/2<⟪p,y⟫_ℝ:=by
    rw [dist_eq_norm] at hRy
    have hSq := norm_sub_sq_real y p
    rw [hy,hp,real_inner_comm] at hSq
    nlinarith [mul_pos (sub_pos.mpr hRy) (add_pos_of_nonneg_of_pos (norm_nonneg (y-p)) hR)]
  rw [physicalChord_eq,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  by_cases hT:t=1
  · simpa [hT] using hY
  · have hT':0<1-t:=sub_pos.mpr (lt_of_le_of_ne ht.2 hT)
    nlinarith [mul_pos hT' (sub_pos.mpr hX),mul_nonneg ht.1 (sub_nonneg.mpr hY.le)]

theorem physicalChord_cap {p x y : E (n+2)} (hp : ‖p‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    {R:ℝ} (hR:0<R) (hR1:R≤1) (hRx:dist x p<R) (hRy:dist y p<R)
    {t:ℝ} (ht:t∈Icc 0 1) :
    1/2<‖physicalChord x y t‖ ∧
      ‖radialRetraction (physicalChord x y t)‖=1 ∧
      dist (radialRetraction (physicalChord x y t)) p<R := by
  let z:=physicalChord x y t
  have hDot:=physicalChord_inner_cap hp hx hy hR hRx hRy ht
  have hMid:1/2<⟪p,z⟫_ℝ:=by
    have hR2:R^2≤1:=by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hR1)]
    dsimp [z]
    linarith
  have hDn:⟪p,z⟫_ℝ≤‖z‖:=by simpa only[hp,one_mul] using real_inner_le_norm p z
  have hZn:1/2<‖z‖:=hMid.trans_le hDn
  have hZ:0<‖z‖:=by linarith
  have hz:z≠0:=norm_ne_zero_iff.mp hZ.ne'
  have hU:=normalizedPhysicalChord_unit hz
  refine ⟨hZn,hU,?_⟩
  have hLE:‖z‖≤1:=physicalChord_norm_le hx hy ht
  have hDotU:⟪p,z⟫_ℝ≤⟪p,radialRetraction z⟫_ℝ:=by
    rw [radialRetraction,real_inner_smul_right]
    exact le_mul_of_one_le_left (by linarith) ((one_le_inv₀ hZ).2 hLE)
  have hSq := norm_sub_sq_real (radialRetraction z) p
  rw[hU,hp,real_inner_comm] at hSq
  change ‖radialRetraction z-p‖<R
  have hSquare:‖radialRetraction z-p‖^2<R^2:=by linarith [hDot.trans_le hDotU]
  exact lt_of_not_ge (fun h=> (not_lt_of_ge (pow_le_pow_left₀ hR.le h 2)) hSquare)

theorem fderiv_radialExtension_at_radius {f : E (n+2)→ℝ} {z:E (n+2)} (hz:z≠0)
    (v : E (n+2)) :
    ‖z‖ * fderiv ℝ (radialExtension f) z v =
      fderiv ℝ (radialExtension f) (radialRetraction z) v := by
  have hP:0<‖z‖:=norm_pos_iff.mpr hz
  have hEq:(fun u:E (n+2)=>radialExtension f (‖z‖ • u))=radialExtension f:=by
    funext u
    exact congrArg f (radialRetraction_smul_pos hP u)
  have hScale:‖z‖ • radialRetraction z=z:=by
    rw[radialRetraction,smul_inv_smul₀ hP.ne']
  have h : fderiv ℝ (fun u:E (n+2)=>radialExtension f (‖z‖ • u)) (radialRetraction z) = ‖z‖ • fderiv ℝ (radialExtension f) (‖z‖ • radialRetraction z) := fderiv_comp_smul ‖z‖
  rw[hEq,hScale] at h
  have hh:=congrArg (fun L:E (n+2)→L[ℝ]ℝ=>L v) h
  simpa only [smul_apply,smul_eq_mul] using hh.symm

theorem fderiv_radialExtension_bound {f : E (n+2)→ℝ} {z:E (n+2)} (hz:1/2<‖z‖)
    (hf : ContDiff ℝ ∞ f) {K:ℝ} (hK:0≤K) (hGrad:‖roundGradient f (radialRetraction z)‖≤K)
    (v:E (n+2)) : |fderiv ℝ (radialExtension f) z v|≤2*K*‖v‖:=by
  have hzP:0<‖z‖:=by linarith
  have hz0:z≠0:=norm_ne_zero_iff.mp hzP.ne'
  have h := fderiv_radialExtension_at_radius (f:=f) hz0 v
  have hU:=normalizedPhysicalChord_unit hz0
  have hI : fderiv ℝ (radialExtension f) (radialRetraction z) v = ⟪roundGradient f (radialRetraction z),v⟫_ℝ := by
    rw [←inner_gradient_left,gradient_radialExtension_eq_sphereProjectedGradient hU
      (hf.differentiable (by simp) _)]
    rfl
  have hh:=congrArg abs (h.trans hI)
  rw [abs_mul,abs_of_nonneg (norm_nonneg _)] at hh
  have hB:‖z‖*|fderiv ℝ (radialExtension f) z v|≤K*‖v‖:=hh.le.trans
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hGrad (norm_nonneg _)))
  nlinarith [mul_nonneg (sub_nonneg.mpr hz.le) (abs_nonneg (fderiv ℝ (radialExtension f) z v))]

end YauGap.Limit
