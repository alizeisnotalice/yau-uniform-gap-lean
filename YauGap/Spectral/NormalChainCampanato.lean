module

public import YauGap.Spectral.NormalChainLocal
public import YauGap.Spectral.NormalChainContinuity
public import YauGap.Spectral.NormalChainBallMean
public import YauGap.Spectral.NormalChainRepresentatives
public import YauGap.Poincare.Variance

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal MeasureTheory Topology

namespace YauGap.Spectral

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

noncomputable def normalChainMean (μ : Measure X) (f : X → ℝ) (x : X) (r : ℝ) :=
  Poincare.center μ (ball x r) f

theorem normal_chain_mean_eq (μ : Measure X) (f : X → ℝ) (x : X) (r : ℝ)
    (hVol : 0<μ.real (ball x r)) :
    (∫ y in ball x r,f y ∂μ)=μ.real (ball x r)*normalChainMean μ f x r := by
  unfold normalChainMean Poincare.center
  field_simp [hVol.ne']

/-- Exact nested-ball increment from the local mean-square
oscillation and lower volume. -/
theorem normal_chain_mean_half_increment (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : MemLp f 2 μ) (n q : ℕ)
    (x : X) {r c D : ℝ} (hr : 0<r) (hc : 0<c) (hD : 0≤D)
    (hVol : c*(r/2)^(n+1)≤μ.real (ball x (r/2)))
    (hOsc : Poincare.errorSq μ (ball x r) f (normalChainMean μ f x r)≤D*r^(q+2)) :
    dist (normalChainMean μ f x r) (normalChainMean μ f x (r/2)) ≤
      Real.sqrt (D*(2:ℝ)^(n+1)/c)*r^(((q:ℝ)+1-(n:ℝ))/2) := by
  let A := normalChainMean μ f x r
  let B := normalChainMean μ f x (r/2)
  let ν := μ.restrict (ball x (r/2))
  have hm : 0<μ.real (ball x (r/2)) := (mul_pos hc (pow_pos (by positivity) _)).trans_le hVol
  have hm' : 0<ν.real univ := by simpa only [ν,measureReal_restrict_apply_univ] using hm
  have hSub : ν≤μ.restrict (ball x r) :=
    Measure.restrict_mono_set μ (ball_subset_ball (by linarith))
  have hInt : Integrable (fun y=>(f y-A)^2) (μ.restrict (ball x r)) :=
    ((hf.sub (memLp_const A)).integrable_sq).restrict
  have hBound : (∫ y,(f y-A)^2 ∂ν)≤D*r^(q+2) :=
    (integral_mono_measure hSub (ae_of_all _ fun _=>sq_nonneg _) hInt).trans hOsc
  have hM := normal_chain_mean_difference ν f A B (hf.mono_measure Measure.restrict_le_self) hm'
    (by rw [show ν.real univ=μ.real (ball x (r/2)) from measureReal_restrict_apply_univ _];exact normal_chain_mean_eq μ f x (r/2) hm)
  have hRat : (∫ y,(f y-A)^2 ∂ν)/ν.real univ ≤
      (D*(2:ℝ)^(n+1)/c)*r^((q:ℝ)+1-(n:ℝ)) := by
    calc
      _ ≤ D*r^(q+2)/(c*(r/2)^(n+1)) :=
        div_le_div₀ (by positivity) hBound (by positivity)
          (by simpa only [ν,measureReal_restrict_apply_univ] using hVol)
      _ = _ := by
        rw [div_pow,← Real.rpow_natCast r (q+2),← Real.rpow_natCast r (n+1)]
        have hEq : r^((q+2:ℕ):ℝ)/r^((n+1:ℕ):ℝ) = r^((q:ℝ)+1-(n:ℝ)) := by
          rw [← Real.rpow_sub hr]
          push_cast
          congr 1
          ring
        rw [← hEq]
        field_simp [hc.ne', Real.rpow_pos_of_pos hr _ |>.ne']

  have hS := Real.sqrt_le_sqrt hRat
  rw [Real.sqrt_mul (by positivity : 0≤D*(2:ℝ)^(n+1)/c)] at hS
  have he : Real.sqrt (r^((q:ℝ)+1-(n:ℝ))) = r^(((q:ℝ)+1-(n:ℝ))/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hr.le]
    congr 1
    ring
  rw [he] at hS
  rw [Real.dist_eq,abs_sub_comm]
  exact hM.trans hS

/-- The oscillation hypotheses at integer power q<n imply the weaker,
but sufficient, full (q+1) local value-mass growth. We use a uniformly
subcritical bound on increments, including the borderline q=n−1; this
avoids a separate logarithmic estimate without changing the claimed gain. -/
theorem normal_chain_campanato_l2_growth (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : MemLp f 2 μ) (n q : ℕ) (hq : q<n)
    (c U D : ℝ) (hc : 0<c) (hU : 0≤U) (hD : 0≤D)
    (hVol : ∀ x r,0<r → r≤1/2 →  c*r^(n+1)≤μ.real (ball x r) ∧ μ.real (ball x r)≤U*r^(n+1))
    (hOsc : ∀ x r,0<r → r≤1/8 →  Poincare.errorSq μ (ball x r) f (normalChainMean μ f x r)≤D*r^(q+2)) :
    ∃ C : ℝ,0≤C ∧ ∀ x r,0<r → r≤1/8 →  (∫ y in ball x r,(f y)^2 ∂μ)≤C*r^(q+1) := by
  let θ : ℝ := ((q:ℝ)-(n:ℝ))/2
  have hθ : θ<0 := by dsimp [θ]; exact div_neg_of_neg_of_pos (sub_neg.mpr (by exact_mod_cast hq)) (by norm_num)
  let R : ℝ := 1/8
  let T := (1/2:ℝ)^θ
  have hT : 1<T := Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by norm_num) (by norm_num) hθ
  let E₀ := Real.sqrt (D*(2:ℝ)^(n+1)/c)
  let E := E₀*((R/2)^θ)
  let H := Real.sqrt ((∫ y,(f y)^2 ∂μ)/(c*(R/2)^(n+1)))
  let C₀ := H+E/(T-1)
  have hE₀ : 0≤E₀ := Real.sqrt_nonneg _
  have hE : 0≤E := mul_nonneg hE₀ (Real.rpow_nonneg (by norm_num [R]) _)
  have hH : 0≤H := Real.sqrt_nonneg _
  have hC₀ : 0≤C₀ := add_nonneg hH (div_nonneg hE (sub_nonneg.mpr hT.le))
  refine ⟨D+U*C₀^2,by positivity,?_⟩
  intro x t ht htR
  -- Start the backwards dyadic comparison at an actual radius in
  -- [R/2,R] and end at the desired arbitrary radius t.
  have hExists : ∃ k:ℕ,R/2≤t*(2:ℝ)^k := by
    have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_mul_atTop ht
    exact (h.eventually (eventually_ge_atTop (R/2))).exists
  let k := Nat.find hExists
  let s := t*(2:ℝ)^k
  have hs : R/2≤s := Nat.find_spec hExists
  have hsR : s≤R := by
    by_cases hk:k=0
    · simpa only [s,hk,pow_zero,mul_one] using htR
    · have hk₀ : 0<k := Nat.pos_of_ne_zero hk
      have hmin := lt_of_not_ge (Nat.find_min hExists (show k-1<k by omega))
      have hPow : t*(2:ℝ)^k=2*(t*(2:ℝ)^(k-1)) := by
        calc
          t*(2:ℝ)^k=t*(2:ℝ)^(k-1+1) := congrArg (fun m:ℕ => t*(2:ℝ)^m) (by omega)
          _ = _ := by rw [pow_succ];ring
      change t*(2:ℝ)^k≤R
      rw [hPow]
      change t*(2:ℝ)^(k-1)<R/2 at hmin
      calc
        _ ≤ 2*(R/2) := mul_le_mul_of_nonneg_left hmin.le (by norm_num)
        _ = R := by ring
  have hs₀ : 0<s := (by norm_num [R] : 0<R/2).trans_le hs
  let rad (j : ℕ) := s*(1/2:ℝ)^j
  let A (j : ℕ) := normalChainMean μ f x (rad j)
  have hrad (j : ℕ) : 0<rad j := mul_pos hs₀ (pow_pos (by norm_num) _)
  have hradR (j : ℕ) : rad j≤R := by
    calc
      _ ≤ s*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) hs₀.le
      _ ≤ _ := by simpa only [mul_one] using hsR
  have hstepR (j : ℕ) : rad (j+1)=rad j/2 := by
    simp only [rad,pow_succ]
    ring
  have hInit : |A 0|≤H := by
    have hsHalf : s≤1/2 := hsR.trans (by norm_num [R])
    have hVol₀ : 0<μ.real (ball x s) := (mul_pos hc (pow_pos hs₀ _)).trans_le (hVol x s hs₀ hsHalf).1
    have hMean := normal_chain_mean_difference (μ.restrict (ball x s)) f 0 (normalChainMean μ f x s)
      (hf.mono_measure Measure.restrict_le_self) (by simpa only [measureReal_restrict_apply_univ] using hVol₀)
      (by rw [measureReal_restrict_apply_univ];exact normal_chain_mean_eq μ f x s hVol₀)
    change |normalChainMean μ f x (s*(1/2:ℝ)^0)|≤H
    rw [pow_zero,mul_one]
    simp only [sub_zero,measureReal_restrict_apply_univ] at hMean
    apply hMean.trans (Real.sqrt_le_sqrt ?_)
    apply div_le_div₀
    · exact integral_nonneg fun _ => sq_nonneg _
    · exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _=>sq_nonneg _) hf.integrable_sq
    · exact mul_pos hc (pow_pos (by norm_num [R]) _)
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num [R]) hs _) hc.le).trans (hVol x s hs₀ hsHalf).1
  have hStep (j : ℕ) : dist (A (j+1)) (A j)≤E*T^j := by
    have hvol := (hVol x (rad j/2) (div_pos (hrad j) (by norm_num)) ((div_le_div_of_nonneg_right (hradR j) (by norm_num)).trans (by norm_num [R]))).1
    have hh := normal_chain_mean_half_increment μ f hf n q x (hrad j) hc hD hvol
      (hOsc x (rad j) (hrad j) (hradR j))
    rw [dist_comm]
    change dist (normalChainMean μ f x (rad j)) (normalChainMean μ f x (rad (j+1)))≤_
    rw [hstepR]
    refine hh.trans ?_
    have hExp : ((q:ℝ)+1-(n:ℝ))/2=θ+1/2 := by dsimp [θ];ring
    rw [hExp,Real.rpow_add (hrad j)]
    have hPow : (rad j)^(1/2:ℝ)≤1 :=
      Real.rpow_le_one (hrad j).le ((hradR j).trans (by norm_num [R])) (by norm_num)
    have hRpow : (rad j)^θ=s^θ*T^j := by
      change (s*(1/2:ℝ)^j)^θ=s^θ*((1/2:ℝ)^θ)^j
      rw [Real.mul_rpow hs₀.le (pow_nonneg (by norm_num:0≤(1/2:ℝ)) _),← Real.rpow_pow_comm (by norm_num:0≤(1/2:ℝ))]
    calc
      _ ≤ E₀*((rad j)^θ*1) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg (hrad j).le _)) hE₀
      _ ≤ E*T^j := by
        rw [mul_one,hRpow,← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num [R]) hs hθ.le) hE₀)
          (pow_nonneg (zero_le_one.trans hT.le) _)
  have hAk := dyadic_mean_growth_geometric A hT hInit hStep k
  have hEnd : rad k=t := by
    dsimp [rad,s]
    rw [mul_assoc,← mul_pow]
    norm_num
  have hTk : T^k≤t^θ := by
    have hRpow : (rad k)^θ=s^θ*T^k := by
      change (s*(1/2:ℝ)^k)^θ=s^θ*((1/2:ℝ)^θ)^k
      rw [Real.mul_rpow hs₀.le (pow_nonneg (by norm_num:0≤(1/2:ℝ)) _),← Real.rpow_pow_comm (by norm_num:0≤(1/2:ℝ))]
    rw [hEnd] at hRpow
    have hsPow : 1≤s^θ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs₀ (hsR.trans (by norm_num [R])) hθ.le
    rw [hRpow]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsPow (pow_nonneg (by linarith) _)
  have hTk₁ : 1≤T^k := one_le_pow₀ hT.le
  have hMeanBound : |normalChainMean μ f x t|≤C₀*t^θ := by
    have hAeq : A k=normalChainMean μ f x t := by simp only [A,hEnd]
    rw [← hAeq]
    calc
      _ ≤ _ := hAk
      _ ≤ C₀*T^k := by
        dsimp only [C₀]
        have h₁ : H≤H*T^k := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hTk₁ hH
        have h₂ : E*(T^k-1)/(T-1)≤E/(T-1)*T^k := by
          rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (div_nonneg hE (sub_nonneg.mpr hT.le))
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hTk hC₀
  have hVolT := hVol x t ht (htR.trans (by norm_num [R]))
  have hm : 0<μ.real (ball x t) := (mul_pos hc (pow_pos ht _)).trans_le hVolT.1
  have hASq := pow_le_pow_left₀ (abs_nonneg _) hMeanBound 2
  rw [sq_abs,mul_pow,← Real.rpow_natCast (t^θ) 2,← Real.rpow_mul ht.le] at hASq
  have hθ2 : θ*2=(q:ℝ)-(n:ℝ) := by dsimp [θ];ring
  norm_num at hASq
  rw [hθ2] at hASq
  have hPow : t^(n+1)*t^((q:ℝ)-(n:ℝ))=t^(q+1) := by
    calc
      _ = t^((n+1:ℕ):ℝ)*t^((q:ℝ)-(n:ℝ)) := by rw [Real.rpow_natCast]
      _ = t^((q+1:ℕ):ℝ) := by rw [← Real.rpow_add ht];congr 1 <;> push_cast <;> ring
      _ = _ := Real.rpow_natCast _ _
  let ν := μ.restrict (ball x t)
  have hDec := normal_chain_mean_square_decomposition ν f (hf.mono_measure Measure.restrict_le_self) (normalChainMean μ f x t)
    (by rw [measureReal_restrict_apply_univ]; exact normal_chain_mean_eq μ f x t hm)
  change (∫ y,(f y)^2 ∂ν) ≤ _
  rw [hDec]
  have h₁ : t^(q+2)≤t^(q+1) := by
    rw [show q+2=q+1+1 by omega,pow_succ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (htR.trans (by norm_num : (1/8:ℝ)≤1)) (pow_nonneg ht.le _)
  calc
    _ ≤ D*t^(q+2)+(U*t^(n+1))*(C₀^2*t^((q:ℝ)-(n:ℝ))) :=
      add_le_add (hOsc x t ht htR) (mul_le_mul (by simpa only [ν,measureReal_restrict_apply_univ] using hVolT.2)
        hASq (sq_nonneg _) (by positivity))
    _ = D*t^(q+2)+U*C₀^2*(t^(n+1)*t^((q:ℝ)-(n:ℝ))) := by ring
    _ ≤ _ := by rw [hPow,add_mul];exact add_le_add (mul_le_mul_of_nonneg_left h₁ hD) le_rfl

end YauGap.Spectral
