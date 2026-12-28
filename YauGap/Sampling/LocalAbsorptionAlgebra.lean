module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace YauGap.Sampling

/-- Scalar conclusion of the actual mean-defect and heat comparison,
with every scale factor cancelling and a uniform strict loss. -/
theorem localAbsorption_scalar_loss {m D T E B a γ d r σ Zp I J A : ℝ}
    (hm : 0<m) (hD : 0<D) (hT : 0<T) (hE : 0<E) (hB : 0≤B)
    (ha : 0<a) (hγ : 0<γ) (hr : 0<r) (hσ : 0<σ)
    (hZ : Zp≤1) (hMass : a*σ*d≤A) (hd : 0<d)
    (hJ : γ/σ*J≤E*d*(1-Zp)) (hI : I≤J/A)
    (hReverse : m*(1/2-I)≤m/8 + (D*T+B*E)*(1-Zp)) :
    Zp≤1-min (1/2) (m/(8*(1+D*T+B*E+m*E/(a*γ)))) := by
  have hA : 0<A := (by positivity : 0<a*σ*d).trans_le hMass
  have hJ' : J≤(E*d*(1-Zp))*σ/γ := by
    apply (le_div_iff₀ hγ).2
    have h := mul_le_mul_of_nonneg_right hJ hσ.le
    rw [show γ/σ*J*σ=J*γ by field_simp [hσ.ne']] at h
    exact h
  have hI' : I≤E/(a*γ)*(1-Zp) := by
    apply hI.trans
    apply (div_le_iff₀ hA).2
    refine hJ'.trans ?_
    have h0 : 0≤E/(a*γ)*(1-Zp) := mul_nonneg (by positivity) (sub_nonneg.mpr hZ)
    have h := mul_le_mul_of_nonneg_left hMass h0
    calc
      _=E/(a*γ)*(1-Zp)*(a*σ*d) := by field_simp [ha.ne',hγ.ne']
      _≤_ := h
  have hCoeff : 0≤D*T+B*E+m*E/(a*γ) := by positivity
  have hL : m/8≤(1+D*T+B*E+m*E/(a*γ))*(1-Zp) := by
    have h:=mul_le_mul_of_nonneg_left hI' hm.le
    have heq : m*(E/(a*γ)*(1-Zp))=(m*E/(a*γ))*(1-Zp) := by ring
    rw [heq] at h
    have h' : m/8≤(D*T+B*E)*(1-Zp)+(m*E/(a*γ))*(1-Zp) := by linarith
    refine h'.trans ?_
    have heq' : (1+D*T+B*E+m*E/(a*γ))*(1-Zp)=
      (D*T+B*E)*(1-Zp)+(m*E/(a*γ))*(1-Zp)+(1-Zp) := by ring
    rw [heq'];linarith
  have hP : 0<8*(1+D*T+B*E+m*E/(a*γ)) := by positivity
  have hLoss : m/(8*(1+D*T+B*E+m*E/(a*γ)))≤1-Zp := by
    apply (div_le_iff₀ hP).2
    linarith
  linarith [(min_le_right (1/2:ℝ) (m/(8*(1+D*T+B*E+m*E/(a*γ))))).trans hLoss]

end YauGap.Sampling
