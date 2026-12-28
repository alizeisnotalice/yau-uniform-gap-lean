module

public import YauGap.Sampling.LocalGreenDerivative

/-! # Exact dimension-dependent inverse-power leading term and remainder -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Real
open scoped InnerProductSpace Topology ENNReal

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Rotation

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

def localGreenNearCoefficient (n : ℕ) (x y : F) : ℝ :=
  localGreenTail F n (localGreenAngle x y)/(localGreenGamma (dist x y))^(n+1)

theorem one_sub_pow_le_linear {z : ℝ} (hz : 0≤z) (hz1 : z≤1) (k : ℕ) :
    1-z^k≤(k:ℝ)*(1-z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    have hp : 0≤1-z^k := sub_nonneg.mpr (by
      simpa [one_pow] using pow_le_pow_left₀ hz hz1 k)
    nlinarith only [ih,mul_nonneg hz hp,mul_nonneg (sub_nonneg.mpr hz1) hp]

/-- Coefficient comparison with the singular Euclidean derivative. The
linear error suffices for an integrable first-order correction. -/
theorem localGreenNearCoefficient_bounds (n : ℕ)
    (b : OrthonormalBasis (Fin (n+2)) ℝ F)
    {x y : F} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hr : 0<dist x y) (hr1 : dist x y≤1) :
    let A := localGreenNearCoefficient n x y
    0≤A ∧ A≤(2:ℝ)^(n+1) ∧
      |A-1|≤(2:ℝ)^(n+1)*(sphericalRadialAreaRatio F n*(π/2)+(n+1:ℕ)/4)*dist x y := by
  let r := dist x y
  let γ := localGreenGamma r
  let ω := sphericalRadialAreaRatio F n
  let T := localGreenTail F n (localGreenAngle x y)
  let A := T/γ^(n+1)
  have hr2 : r<2 := hr1.trans_lt (by norm_num)
  have hγ := localGreenGamma_near hr hr1
  change 1/2≤γ ∧ γ≤1 ∧ 1-γ≤r/4 at hγ
  have hγ0 : 0<γ := (by norm_num : 0<(1:ℝ)/2).trans_le hγ.1
  have hGpow : 0<γ^(n+1) := pow_pos hγ0 _
  have hGinv : (γ^(n+1))⁻¹≤(2:ℝ)^(n+1) := by
    have h := pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)/2) hγ.1 (n+1)
    have hh := inv_anti₀ (pow_pos (by norm_num : 0<(1:ℝ)/2) (n+1)) h
    simpa only [←inv_pow,inv_div,div_one] using hh
  have ha := localGreen_angle_mem hx hy hr hr2
  have hT := localGreenTail_bounds n b ⟨y,mem_sphere_zero_iff_norm.mpr hy⟩ ha
  change 0≤T ∧ T≤1 ∧ 1-T≤ω*localGreenAngle x y at hT
  have hω : 0<ω := sphericalRadialAreaRatio_pos n
  have hTclose : 1-T≤ω*(π/2)*r := by
    exact hT.2.2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (localGreen_angle_chord_bound hx hy hr hr1) hω.le)
  have hGclose : 1-γ^(n+1)≤(n+1:ℝ)*r/4 := by
    have h := one_sub_pow_le_linear hγ0.le hγ.2.1 (n+1)
    exact h.trans (by push_cast; linarith [mul_le_mul_of_nonneg_left hγ.2.2 (show 0≤(n:ℝ)+1 by positivity)])
  have hGle : γ^(n+1)≤1 := by simpa only [one_pow] using pow_le_pow_left₀ hγ0.le hγ.2.1 (n+1)
  have hDiff : |T-γ^(n+1)|≤(ω*(π/2)+(n+1:ℝ)/4)*r := by
    have htri := abs_sub (1-γ^(n+1)) (1-T)
    rw [show 1-γ^(n+1)-(1-T)=T-γ^(n+1) by ring,
      abs_of_nonneg (sub_nonneg.mpr hGle),abs_of_nonneg (sub_nonneg.mpr hT.2.1)] at htri
    linarith [hTclose,hGclose]
  change 0≤A ∧ A≤(2:ℝ)^(n+1) ∧ |A-1|≤_
  refine ⟨div_nonneg hT.1 hGpow.le,?_,?_⟩
  · unfold A
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right hT.2.1 (inv_nonneg.mpr hGpow.le)).trans (by simpa only [one_mul] using hGinv)
  · have he : A-1=(T-γ^(n+1))/γ^(n+1) := by
      unfold A
      field_simp [hGpow.ne']
    rw [he,abs_div,abs_of_pos hGpow,div_eq_mul_inv]
    have h := mul_le_mul hDiff hGinv (inv_nonneg.mpr hGpow.le) (by positivity)
    push_cast
    exact h.trans_eq (by ring)

theorem localGreenGradient_chord_exact (n : ℕ) {x y : F} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hr : 0<dist x y) (hr2 : dist x y<2) :
    localGreenGradient n x y =
      (localGreenNearCoefficient n x y/(sphericalRadialAreaRatio F n*dist x y^(n+1))) •
        ((y-x)+(dist x y^2/2) • x) := by
  rw [localGreenGradient_exact n hx hy hr hr2,localGreen_sin_chord hx hy hr2,
    localGreen_inner_chord hx hy,mul_pow]
  have he : y-(1-dist x y^2/2) • x=(y-x)+(dist x y^2/2) • x := by module
  rw [he]
  congr 1
  unfold localGreenNearCoefficient
  rw [div_div]
  congr 1
  ring

def localGreenLeading (n : ℕ) (x y : F) : F :=
  (sphericalRadialAreaRatio F n*dist x y^(n+1))⁻¹ • (y-x)

def localGreenRemainderConst (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (n : ℕ) : ℝ :=
  (2:ℝ)^(n+1)*(sphericalRadialAreaRatio F n*(π/2)+(n+1:ℕ)/4+1/2)/
    sphericalRadialAreaRatio F n

theorem localGreenRemainderConst_pos (n : ℕ) : 0<localGreenRemainderConst F n := by
  have hω : 0<sphericalRadialAreaRatio F n := sphericalRadialAreaRatio_pos n
  unfold localGreenRemainderConst
  positivity

/-- Actual local derivative minus its constant leading chord kernel is
bounded by order n−1, uniformly in the sphere point and the source point. -/
theorem localGreenGradient_remainder (n : ℕ) (hn : 1≤n)
    (b : OrthonormalBasis (Fin (n+2)) ℝ F)
    {x y : F} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hr : 0<dist x y) (hr1 : dist x y≤1) :
    ‖localGreenGradient n x y-localGreenLeading n x y‖≤
      localGreenRemainderConst F n/(dist x y)^(n-1) := by
  let r := dist x y
  let ω := sphericalRadialAreaRatio F n
  let A := localGreenNearCoefficient n x y
  let D := ω*r^(n+1)
  let C := (2:ℝ)^(n+1)*(ω*(π/2)+(n+1:ℕ)/4)
  have hω : 0<ω := sphericalRadialAreaRatio_pos n
  have hD : 0<D := mul_pos hω (pow_pos hr _)
  have hA := localGreenNearCoefficient_bounds n b hx hy hr hr1
  change 0≤A ∧ A≤(2:ℝ)^(n+1) ∧ |A-1|≤C*r at hA
  have hEq : localGreenGradient n x y-localGreenLeading n x y =
      ((A-1)/D) • (y-x)+(A/D*(r^2/2)) • x := by
    rw [localGreenGradient_chord_exact n hx hy hr (hr1.trans_lt (by norm_num))]
    change (A/D) • ((y-x)+(r^2/2) • x)-D⁻¹ • (y-x)=_
    have hcoef : (A-1)/D = A/D-D⁻¹ := by ring
    rw [hcoef]
    module
  rw [hEq]
  calc
    _ ≤ ‖((A-1)/D) • (y-x)‖+‖(A/D*(r^2/2)) • x‖ := norm_add_le _ _
    _ = |A-1|/D*r+(A/D*(r^2/2)) := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_pos hD,
        abs_of_nonneg (mul_nonneg (div_nonneg hA.1 hD.le) (by positivity) : 0≤A/D*(r^2/2)),hx,mul_one,norm_sub_rev,←dist_eq_norm]
    _ ≤ C*r/D*r+((2:ℝ)^(n+1))/D*(r^2/2) := by
      exact add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA.2.2 hD.le) hr.le)
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA.2.1 hD.le) (by positivity))
    _ = localGreenRemainderConst F n/r^(n-1) := by
      have he : n+1=(n-1)+2 := by omega
      change C*r/D*r+((2:ℝ)^(n+1))/D*(r^2/2) =
        (2:ℝ)^(n+1)*(ω*(π/2)+(n+1:ℕ)/4+1/2)/ω/r^(n-1)
      unfold C D
      rw [show r^(n+1)=r^(n-1)*r^2 by rw [←pow_add,←he]]
      field_simp [hr.ne',hω.ne'] <;> ring_nf
      all_goals rw [mul_inv_cancel₀ (show r≠0 from hr.ne'),one_mul]

end YauGap.Sampling
