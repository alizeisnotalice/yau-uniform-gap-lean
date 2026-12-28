module
public import YauGap.Sampling.LocalKernelIteration

@[expose] public section
namespace YauGap.Sampling
open Set MeasureTheory
open scoped ENNReal

/-- Exact backward mass arithmetic of the original local resolvent
argument. It does not divide by the center value (which may vanish).
All scaled earlier trace and volume budgets refer to a single sequence. -/
theorem localPositive_backward_budget (m : ℕ) (hm : 1≤m)
    (δ C U : ℝ≥0∞) (hC : 1≤C) (I V : ℕ→ℝ≥0∞)
    (hTop : V m+I (m-1)≤C*U)
    (hStep : ∀ j,1≤j→j<m→δ*(V j+I (j-1))≤C*I j) :
    (∀ j<m,δ^(m-1-j)*I j≤C^m*U) ∧
    (∀ j,1≤j→j≤m→δ^(m-j)*V j≤C^m*U) := by
  have hI (k : ℕ) : ∀ hk:k≤m-1, δ^k*I (m-1-k)≤C^(k+1)*U := by
    induction k with
    | zero =>
      intro hk
      simpa only [pow_zero,one_mul,Nat.sub_zero,zero_add,pow_one] using
        ((show I (m-1)≤V m+I (m-1) from le_add_self).trans hTop)
    | succ k ih =>
      intro hk
      have hk' : k≤m-1:=by omega
      have hj : 1≤m-1-k:=by omega
      have hjm : m-1-k<m:=by omega
      have he : m-1-(k+1)=m-1-k-1:=by omega
      rw [he,pow_succ]
      calc
        _=δ^k*(δ*I (m-1-k-1)):=by ac_rfl
        _≤δ^k*(δ*(V (m-1-k)+I (m-1-k-1))) :=
          mul_le_mul_right (mul_le_mul_right le_add_self _) _
        _≤δ^k*(C*I (m-1-k)):=mul_le_mul_right (hStep _ hj hjm) _
        _=C*(δ^k*I (m-1-k)):=by ac_rfl
        _≤C*(C^(k+1)*U):=mul_le_mul_right (ih hk') _
        _=C^(k+1+1)*U:=by simp only [pow_succ,←Nat.add_assoc];ac_rfl
  have hPow (k : ℕ) (hk:k≤m) : C^k≤C^m := pow_le_pow_right₀ hC hk
  constructor
  · intro j hj
    let k:=m-1-j
    have hk : k≤m-1:=by dsimp [k];omega
    have hj':m-1-k=j:=by dsimp [k];omega
    have h := hI k hk
    rw [hj'] at h
    exact h.trans (mul_le_mul_left (hPow (k+1) (by omega)) _)
  · intro j hj hjm
    by_cases he:j=m
    · subst j
      rw [Nat.sub_self,pow_zero,one_mul]
      exact (show V m≤V m+I (m-1) from le_self_add).trans (hTop.trans
        (mul_le_mul_left (by simpa using hPow 1 hm) _))
    · have hj' : j<m:=lt_of_le_of_ne hjm he
      let k:=m-1-j
      have hk : k≤m-1:=by dsimp [k];omega
      have hj'':m-1-k=j:=by dsimp [k];omega
      have h:=hI k hk
      rw [hj''] at h
      have hpow : m-j=k+1:=by dsimp [k];omega
      rw [hpow,pow_succ]
      calc
        _=δ^k*(δ*V j):=by ac_rfl
        _≤δ^k*(δ*(V j+I (j-1))) := mul_le_mul_right (mul_le_mul_right le_self_add _) _
        _≤δ^k*(C*I j):=mul_le_mul_right (hStep j hj hj') _
        _=C*(δ^k*I j):=by ac_rfl
        _≤C*(C^(k+1)*U):=mul_le_mul_right h _
        _=C^(k+1+1)*U:=by simp only [pow_succ,←Nat.add_assoc];ac_rfl
        _≤C^m*U:=mul_le_mul_left (hPow (k+1+1) (by dsimp [k];omega)) _

/-- Derive the scalar recurrence from pointwise mixed Harnack and the
actual same area measure. This retains the possibility δ=0. -/
theorem localPositive_backward_step {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (V I C : ℝ≥0∞) (u : X→ℝ≥0∞)
    (hC : C≠⊤) (h : ∀ᵐ x ∂μ,V+I≤C*u x) (hu : Measurable u) :
    μ univ*(V+I)≤C*∫⁻ x,u x ∂μ := by
  calc
    _=∫⁻ x,V+I ∂μ:=by rw [lintegral_const];ac_rfl
    _≤∫⁻ x,C*u x ∂μ:=lintegral_mono_ae h
    _=_:=lintegral_const_mul C hu

end YauGap.Sampling
