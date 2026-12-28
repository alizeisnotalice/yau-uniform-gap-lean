module
public import YauGap.Rotation.ProfileTangentialDualCutoff

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem profileFar_chord_sq {x y:V}(hx:‖x‖=1)(hy:‖y‖=1):
    dist x y^2=2*(1-⟪x,y⟫_ℝ):=by
  rw [dist_eq_norm,norm_sub_sq_real,hx,hy];ring

theorem profileFar_chord_le_angle {x y:V}(hx:‖x‖=1)(hy:‖y‖=1):
    dist x y≤Real.arccos ⟪x,y⟫_ℝ:=by
  let X:sphere (0:V) 1:=⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  let Y:sphere (0:V) 1:=⟨y,mem_sphere_zero_iff_norm.mpr hy⟩
  have h:=root_wedge_chord_le_angle Y X
  change dist y x≤Real.arccos ⟪x,y⟫_ℝ at h
  rwa [dist_comm] at h

theorem profileFar_angle_size {weight t δ D:ℝ}{k:ℝ→ℝ}(hn:2≤n)(hδ:0<δ)(hD:0≤D)
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {x y:V}(hx:‖x‖=1)(hy:‖y‖=1):
    |profileFarAngle n weight t δ k ⟪x,y⟫_ℝ|≤D/δ^(n-1):=by
  let s:=⟪x,y⟫_ℝ
  let l:=Real.arccos s
  have hC:=profileFarCutoff_bounds δ s
  by_cases hz:profileFarCutoff δ s=0
  · simp [profileFarAngle,s,hz]
    positivity
  · have hsq:δ^2<1-s:=lt_of_not_ge (fun h=>hz (profileFarCutoff_zero hδ h))
    have hdist:δ≤dist x y:=by
      have he:=profileFar_chord_sq hx hy
      nlinarith [sq_nonneg (δ-dist x y),dist_nonneg (x:=x) (y:=y)]
    have hδl:=hdist.trans (profileFar_chord_le_angle hx hy)
    by_cases hlt:l<t
    · change |profileFarCutoff δ s * radialCompactGreen n weight t k l|≤_
      rw [abs_mul,abs_of_nonneg hC.1]
      refine (mul_le_of_le_one_left (abs_nonneg _) hC.2).trans ((hK l ⟨hδ.trans_le hδl,hlt⟩).trans ?_)
      rw [root_wedge_value_rpow_to_nat (n:=n) (by omega) (hδ.trans_le hδl),←mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_left hD (pow_pos hδ _) (pow_le_pow_left₀ hδ.le hδl _)
    · change |profileFarCutoff δ s*radialCompactGreen n weight t k l|≤_
      rw [radialCompactGreen_outer n weight t k (le_of_not_gt hlt),mul_zero,abs_zero]
      positivity

theorem profileFar_angle_derivative_tangent {weight t δ D E B:ℝ}{k:ℝ→ℝ}(hn:2≤n)
    (hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hδ:0<δ)(hD:0≤D)(hE:0≤E)(hB:0≤B)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀ l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    (hDer:∀ s,|deriv Real.smoothTransition s|≤B)
    {x y w:V}(hx:‖x‖=1)(hy:‖y‖=1)(hwT:⟪y,w⟫_ℝ=0):
    |deriv (profileFarAngle n weight t δ k) ⟪x,y⟫_ℝ*⟪x,w⟫_ℝ|≤
      ((2*B*D+E)/δ^n)*‖w‖:=by
  let s:=⟪x,y⟫_ℝ
  let l:=Real.arccos s
  let J:=profileFarCutoff δ
  let K:=wedgeAngleScalar n weight t k
  have hC:=profileFarCutoff_bounds δ s
  by_cases hlt:l<t
  · have hs0:0<s:=by
      by_contra! hs0
      have hh:π/2≤l:=by rw [←arccos_zero];exact arccos_le_arccos hs0
      exact not_lt_of_ge (htπ.trans hh) hlt
    by_cases hdiag:s=1
    · have hxy:dist x y=0:=by
        have hh:=profileFar_chord_sq hx hy
        change dist x y^2=2*(1-s) at hh
        rw [hdiag] at hh
        nlinarith [dist_nonneg (x:=x) (y:=y)]
      have he:x=y:=dist_eq_zero.mp hxy
      subst x
      rw [hwT,mul_zero,abs_zero]; positivity
    have hs1:s<1:=(abs_le.mp (by simpa [hx,hy] using abs_real_inner_le_norm x y)).2.lt_of_ne hdiag
    have hl:0<l:=Real.arccos_pos.mpr hs1
    have hDk:=((wedgeAngleScalar_C1 (n:=n) hw ht htπ hI).contDiffAt (Iio_mem_nhds hs1)).differentiableAt_one
    have hDj:=((profileFarCutoff_smooth δ).differentiable (by simp) s)
    have he:deriv (profileFarAngle n weight t δ k) s=deriv J s*K s+J s*deriv K s:=by
      unfold profileFarAngle
      rw [deriv_fun_mul hDj hDk]
    have hPair:deriv K s*⟪x,w⟫_ℝ=⟪roundGradient (wedgeActualGreen weight t k x) y,w⟫_ℝ:=by
      rw [inner_roundGradient_of_tangent _ hwT]
      have hh:HasFDerivAt (wedgeAngleScalar n weight t k ∘ (innerSL ℝ x)) _ y:=
        hDk.hasDerivAt.comp_hasFDerivAt y (innerSL ℝ x).hasFDerivAt
      change deriv K s*⟪x,w⟫_ℝ=fderiv ℝ (wedgeAngleScalar n weight t k ∘ (innerSL ℝ x)) y w
      rw [hh.fderiv];rfl
    have hPairB:|deriv K s*⟪x,w⟫_ℝ|≤|deriv (radialCompactGreen n weight t k) l| * ‖w‖:=by
      rw [hPair,wedgeActualGreen_gradient_direction hw ht htπ hI hx hy (by
        intro h;subst x;exact hdiag (by dsimp[s];rw [real_inner_self_eq_norm_sq,hy,one_pow]))]
      rw [real_inner_smul_left,abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans_eq
        (by rw [wedge_direction_norm hy hx (by rw [real_inner_comm x y];dsimp[s] at hs0;linarith [hs0]) (by rw [real_inner_comm x y];exact hs1),one_mul])) (abs_nonneg _)
    have hDist:δ^2≤1-s→δ≤l:=by
      intro h
      have hdist:δ≤dist x y:=by
        have hh:=profileFar_chord_sq hx hy
        nlinarith [sq_nonneg (δ-dist x y),dist_nonneg (x:=x) (y:=y)]
      exact hdist.trans (profileFar_chord_le_angle hx hy)
    have h1:|deriv J s*K s*⟪x,w⟫_ℝ|≤(2*B*D/δ^n)*‖w‖:=by
      by_cases hz:deriv J s=0
      · rw [hz,zero_mul,zero_mul,abs_zero];positivity
      · have hh:=profileFarCutoff_deriv_support hδ hz
        have hδl:=hDist hh.1
        have hdist:dist x y≤2*δ:=by
          have hsq:=profileFar_chord_sq hx hy
          nlinarith [sq_nonneg (dist x y-2*δ),dist_nonneg (x:=x) (y:=y)]
        have hInner:|⟪x,w⟫_ℝ|≤2*δ*‖w‖:=by
          rw [←show ⟪x-y,w⟫_ℝ=⟪x,w⟫_ℝ by rw [inner_sub_left,hwT,sub_zero]]
          exact (abs_real_inner_le_norm _ _).trans (by rw [←dist_eq_norm];exact mul_le_mul_of_nonneg_right hdist (norm_nonneg _))
        have hJb:|deriv J s|≤B/δ^2:=by
          change |deriv (profileFarCutoff δ) s|≤_
          rw [profileFarCutoff_deriv,abs_mul,abs_div,abs_neg,abs_one,abs_of_nonneg (sq_nonneg _)]
          exact (mul_le_mul_of_nonneg_left (hDer _) (by positivity)).trans_eq (by ring)
        have hKb:|K s|≤D/δ^(n-1):=by
          refine (hK l ⟨hl,hlt⟩).trans ?_
          rw [root_wedge_value_rpow_to_nat (n:=n) (by omega) hl,←mul_div_assoc,mul_one]
          exact div_le_div_of_nonneg_left hD (pow_pos hδ _) (pow_le_pow_left₀ hδ.le hδl _)
        rw [abs_mul,abs_mul]
        refine (mul_le_mul (mul_le_mul hJb hKb (abs_nonneg _) (by positivity)) hInner (abs_nonneg _) (by positivity)).trans_eq ?_
        rw [show δ^n=δ^(n-1)*δ by rw [←pow_succ,Nat.sub_add_cancel (by omega:1≤n)]]
        field_simp [hδ.ne'] <;> ring
    have h2:|J s*deriv K s*⟪x,w⟫_ℝ|≤(E/δ^n)*‖w‖:=by
      by_cases hz:J s=0
      · rw [hz,zero_mul,zero_mul,abs_zero];positivity
      · have hδl:=hDist (lt_of_not_ge (fun h=>hz (profileFarCutoff_zero hδ h))).le
        rw [mul_assoc,abs_mul,abs_of_nonneg hC.1]
        refine (mul_le_of_le_one_left (abs_nonneg _) hC.2).trans (hPairB.trans ?_)
        exact mul_le_mul_of_nonneg_right ((hKd l ⟨hl,hlt⟩).trans
          (div_le_div_of_nonneg_left hE (pow_pos hδ _) (pow_le_pow_left₀ hδ.le hδl _))) (norm_nonneg _)
    change |deriv (profileFarAngle n weight t δ k) s*⟪x,w⟫_ℝ|≤_
    rw [he,add_mul]
    exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  · rw [profileFarAngle_deriv_support hw ht htπ hδ hI (le_of_not_gt hlt),zero_mul,abs_zero]
    positivity

end YauGap.Rotation
