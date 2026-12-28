module

public import YauGap.Sampling.LocalRadialCancellationBounds

/-! # The quantitative pointwise budgets for the three stationary rows -/

@[expose] public noncomputable section

namespace YauGap.Sampling

open Filter Set Function MeasureTheory Metric Geometry
open scoped ENNReal InnerProductSpace Topology

variable {n : ℕ} {M : Set (E (n+2))}

theorem localCancellation_rpow_squared (p y:E (n+2)) (a:ℝ) :
    (volumeSquaredChord p y)^a=(dist y p)^(2*a) := by
  rw [volumeSquaredChord,dist_eq_norm,←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
  norm_num

theorem localCancellation_weight_abs_mul {e b R a m d:ℝ} (he:0<e) (hb:0<b)
    (hbR:b≤R) (hExponent:2*a+m= -d)
    (p y:E (n+2)) (F:ℝ) (hF:|F|≤(dist y p)^m) :
    |radialPowerWeight e b a p y*F| ≤
      {z:E (n+2)|0<dist z p ∧ dist z p<R}.indicator (fun z=>dist z p ^ (-d)) y := by
  classical
  let ρ := dist y p
  let q := volumeSquaredChord p y
  have hq : q=ρ^2 := by change ‖y-p‖^2=(dist y p)^2; rw [dist_eq_norm]
  by_cases H : 0<ρ ∧ ρ<R
  · rw [indicator_of_mem H]
    change |localCancellationCutoff e b q*q^a*F| ≤ ρ^(-d)
    have hχ := localCancellationCutoff_range e b q
    rw [abs_mul,abs_mul,abs_of_nonneg hχ.1,abs_of_nonneg (Real.rpow_nonneg (show 0≤q from hq.symm ▸ sq_nonneg ρ) _)]
    calc
      _ ≤ 1*q^a*ρ^m := by
        have hq0 : 0≤q := hq.symm ▸ sq_nonneg ρ
        exact mul_le_mul (mul_le_mul_of_nonneg_right hχ.2 (Real.rpow_nonneg hq0 _)) hF
          (abs_nonneg _) (mul_nonneg zero_le_one (Real.rpow_nonneg hq0 _))
      _ = _ := by
        rw [one_mul,show q^a=ρ^(2*a) from localCancellation_rpow_squared p y a,
          ←Real.rpow_add H.1,hExponent]
  · rw [indicator_of_notMem H]
    have hz : q≤e^2/4 ∨ b^2≤q := by
      rcases not_and_or.mp H with h₁|h₂
      · left
        have H₁ : ρ=0 := le_antisymm (le_of_not_gt h₁) dist_nonneg
        rw [hq,H₁]; norm_num; positivity
      · right
        rw [hq]
        exact pow_le_pow_left₀ hb.le (hbR.trans (le_of_not_gt h₂)) _
    change |localCancellationCutoff e b q*q^a*F|≤0
    rw [localCancellationCutoff_zero he hb hz,zero_mul,zero_mul,abs_zero]

theorem localCancellation_endpoint_indicator_mul {D s:ℝ} (hD:0≤D) (hs:0<s)
    (p y:E (n+2)) :
    (Icc (s^2/4) (s^2)).indicator (fun _=>D/(3*s^2/4)) (volumeSquaredChord p y) *
      (dist y p)^(2-(n:ℝ)) ≤
        (closedBall p s).indicator (fun _=>2*D*2^n/s^n) y := by
  classical
  let ρ := dist y p
  let q := volumeSquaredChord p y
  have hq : q=ρ^2 := by change ‖y-p‖^2=(dist y p)^2; rw [dist_eq_norm]
  by_cases H : q∈Icc (s^2/4) (s^2)
  · have hlow : s/2≤ρ := by
      have H' := H.1
      rw [hq] at H'
      apply le_of_not_gt
      intro h
      have h₀ : 0≤ρ := dist_nonneg
      nlinarith only [H',mul_pos (sub_pos.mpr h) (show 0<s/2+ρ by positivity)]
    have hρ : 0<ρ := (half_pos hs).trans_le hlow
    have hu : ρ≤s := (pow_le_pow_iff_left₀ dist_nonneg hs.le (by decide : (2:ℕ)≠0)).1 (hq ▸ H.2)
    rw [indicator_of_mem H,indicator_of_mem (mem_closedBall.mpr hu)]
    change D/(3*s^2/4)*ρ^(2-(n:ℝ))≤2*D*2^n/s^n
    have hinv : ρ^(-(n:ℝ))≤(2:ℝ)^n/s^n := by
      refine (Real.rpow_le_rpow_of_nonpos (half_pos hs) hlow (neg_nonpos.mpr (Nat.cast_nonneg _))).trans_eq ?_
      rw [Real.rpow_neg (half_pos hs).le,Real.rpow_natCast,div_pow]
      field_simp
    rw [show (2-(n:ℝ))=(2:ℝ)+(-(n:ℝ)) by ring,Real.rpow_add hρ,Real.rpow_two]
    calc
      _ ≤ (D/(3*s^2/4))*(s^2*((2:ℝ)^n/s^n)) := by
        gcongr
      _ = (4*D/3)*((2:ℝ)^n/s^n) := by field_simp <;> ring
      _ ≤ _ := by
        rw [show 2*D*2^n/s^n=(2*D)*((2:ℝ)^n/s^n) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [indicator_of_notMem H,zero_mul]
    by_cases H' : y∈closedBall p s
    · rw [indicator_of_mem H']
      positivity
    · rw [indicator_of_notMem H']

theorem localCancellation_derivative_abs_mul {e b D a m:ℝ} (he:0<e) (hb:0<b)
    (hD:0≤D) (hDbound:∀ t,|deriv Real.smoothTransition t|≤D)
    (hExponent:2*a+m=2-(n:ℝ)) (p y:E (n+2)) (F:ℝ)
    (hF:|F|≤(dist y p)^m) :
    |radialDerivativeWeight e b a p y*F| ≤
      (closedBall p e).indicator (fun _=>2*D*2^n/e^n) y +
      (closedBall p b).indicator (fun _=>2*D*2^n/b^n) y := by
  classical
  let ρ := dist y p
  let q := volumeSquaredChord p y
  have hq : q=ρ^2 := by change ‖y-p‖^2=(dist y p)^2; rw [dist_eq_norm]
  by_cases hρ : ρ=0
  · have H : q<e^2/4 := by rw [hq,hρ]; norm_num; positivity
    change |deriv (localCancellationCutoff e b) q*q^a*F|≤_
    rw [localCancellationCutoff_deriv_zero_below he hb H,zero_mul,zero_mul,abs_zero]
    exact add_nonneg (indicator_nonneg (fun _ _ => by positivity) _) (indicator_nonneg (fun _ _ => by positivity) _)
  · have hρ' : 0<ρ := lt_of_le_of_ne dist_nonneg (Ne.symm hρ)
    change |deriv (localCancellationCutoff e b) q*q^a*F|≤_
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg (show 0≤q from hq.symm ▸ sq_nonneg ρ) _)]
    calc
      _ ≤ |deriv (localCancellationCutoff e b) q| * q^a*ρ^m :=
        mul_le_mul_of_nonneg_left hF (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hq.symm ▸ sq_nonneg ρ) _))
      _ = |deriv (localCancellationCutoff e b) q| * ρ^(2-(n:ℝ)) := by
        rw [show q^a=ρ^(2*a) from localCancellation_rpow_squared p y a,mul_assoc,←Real.rpow_add hρ',hExponent]
      _ ≤ ((Icc (e^2/4) (e^2)).indicator (fun _=>D/(3*e^2/4)) q +
          (Icc (b^2/4) (b^2)).indicator (fun _=>D/(3*b^2/4)) q)*ρ^(2-(n:ℝ)) :=
        mul_le_mul_of_nonneg_right (localCancellationCutoff_deriv_bound hD hDbound he hb q)
          (Real.rpow_nonneg hρ'.le _)
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (localCancellation_endpoint_indicator_mul hD he p y)
          (localCancellation_endpoint_indicator_mul hD hb p y)

theorem radialTangentLinear_abs_le (hM:Hypersurface M) (p h:E (n+2)) (hh:‖h‖=1)
    {y:E (n+2)} (hy:y∈M) : |radialTangentLinear M p h y|≤dist y p := by
  rw [radialTangentLinear,dist_eq_norm]
  exact (abs_real_inner_le_norm _ _).trans (by rw [hh,one_mul]; exact radialTangent_norm_le hM p hy)

theorem radialChordLinear_abs_le (p h:E (n+2)) (hh:‖h‖=1) (y:E (n+2)) :
    |radialChordLinear p h y|≤dist y p := by
  rw [radialChordLinear,dist_eq_norm]
  simpa only [hh,one_mul] using abs_real_inner_le_norm h (y-p)

theorem radialTangentialSq_le_dist_sq (hM:Hypersurface M) (p:E (n+2)) {y:E (n+2)}
    (hy:y∈M) : |radialTangentialSq M p y|≤dist y p ^ (2:ℝ) := by
  rw [radialTangentialSq,abs_of_nonneg (sq_nonneg _),Real.rpow_two,dist_eq_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (radialTangent_norm_le hM p hy) _

theorem radialChordTangential_abs_le_dist_cube (hM:Hypersurface M) (p h:E (n+2))
    (hh:‖h‖=1) {y:E (n+2)} (hy:y∈M) :
    |radialChordLinear p h y*radialTangentialSq M p y|≤dist y p ^ (3:ℝ) := by
  rw [abs_mul,show (3:ℝ)=1+2 by norm_num,Real.rpow_add_of_nonneg dist_nonneg (by norm_num) (by norm_num),
    Real.rpow_one]
  exact mul_le_mul (radialChordLinear_abs_le p h hh y) (radialTangentialSq_le_dist_sq hM p hy)
    (abs_nonneg _) dist_nonneg

end YauGap.Sampling
