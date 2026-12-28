module
public import YauGap.Rotation.IncrementWeakPoissonTensorScale
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public noncomputable section
open Filter Set Function MeasureTheory
open scoped Topology BigOperators
namespace YauGap.Rotation

variable {ι:Type*}

/-- Finite compensation of the actual per-scale trace factor sqrt(κ t).
Here κ is σ/r and the rotation t may be chosen separately for every scale. -/
theorem increment_grouped_trace_factor (I:Finset ι){σ b:ℝ}(hσ:0≤σ)(hb:0≤b)
    (r t J:ι→ℝ)(hr:∀i∈I,0<r i)(ht:∀i∈I,0≤t i∧t i≤b*r i):
    (∑i∈I,(Real.sqrt ((σ/r i)*t i)*J i)^2)≤b*σ*(∑i∈I,J i^2):=by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (div_nonneg hσ (hr i hi).le) (ht i hi).1)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _≤(σ/r i)*(b*r i):=mul_le_mul_of_nonneg_left (ht i hi).2 (div_nonneg hσ (hr i hi).le)
    _=b*σ:=by field_simp [(hr i hi).ne'] <;> ring

/-- Finite compensation of t sqrt(κ/r) from the actual p/T localized load
estimate; no cardinality factor appears. -/
theorem increment_grouped_load_factor (I:Finset ι){σ b:ℝ}(hσ:0≤σ)(hb:0≤b)
    (r t G:ι→ℝ)(hr:∀i∈I,0<r i)(ht:∀i∈I,0≤t i∧t i≤b*r i):
    (∑i∈I,(t i*Real.sqrt ((σ/r i)/r i)*G i)^2)≤b^2*σ*(∑i∈I,G i^2):=by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hκ:0≤σ/r i/r i:=div_nonneg (div_nonneg hσ (hr i hi).le) (hr i hi).le
  rw [mul_pow,mul_pow,Real.sq_sqrt hκ]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _≤(b*r i)^2*(σ/r i/r i):=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ht i hi).1 (ht i hi).2 2) hκ
    _=b^2*σ:=by field_simp [(hr i hi).ne'] <;> ring

/-- Source mass on a physical local support, with the inverse radius
exactly canceled by the squared rotation length. -/
theorem increment_grouped_constant_factor (I:Finset ι){σ b K:ℝ}(hσ:0≤σ)(hb:0≤b)(hK:0≤K)
    (r t d G:ι→ℝ)(hr:∀i∈I,0<r i)(ht:∀i∈I,0≤t i∧t i≤b*r i)
    (hd:∀i∈I,d i^2≤K*σ/(r i)^2*G i^2):
    (∑i∈I,(t i*d i)^2)≤K*b^2*σ*(∑i∈I,G i^2):=by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_pow]
  calc
    _≤(b*r i)^2*(K*σ/(r i)^2*G i^2):=
      mul_le_mul (pow_le_pow_left₀ (ht i hi).1 (ht i hi).2 2) (hd i hi) (sq_nonneg _) (sq_nonneg _)
    _=K*b^2*σ*G i^2:=by field_simp [(hr i hi).ne'] <;> ring

/-- One source bound for local p_f: the physical support volume and true
normalized area scale are kept as separate multiplicative inputs. -/
theorem increment_grouped_local_p_factor (I:Finset ι){σ b K:ℝ}(hσ:0≤σ)(hb:0≤b)(hK:0≤K)
    (r t P V:ι→ℝ)(hr:∀i∈I,0<r i)(ht:∀i∈I,0≤t i∧t i≤b*r i)
    (hV:∀i∈I,0≤V i)(hp:∀i∈I,P i^2≤K*(σ/r i)^2*V i):
    (∑i∈I,(t i*P i)^2)≤K*b^2*σ^2*(∑i∈I,V i):=by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_pow]
  calc
    _≤(b*r i)^2*(K*(σ/r i)^2*V i):=
      mul_le_mul (pow_le_pow_left₀ (ht i hi).1 (ht i hi).2 2) (hp i hi) (sq_nonneg _) (sq_nonneg _)
    _=K*b^2*σ^2*V i:=by field_simp [(hr i hi).ne'] <;> ring

/-- Weighted derivative terms: t≤br and the factor r in the local derivative
of ξ cancels before summing volume overlap. -/
theorem increment_grouped_multiplier_factor (I:Finset ι){b K:ℝ}(hb:0≤b)(hK:0≤K)
    (r t P V:ι→ℝ)(hr:∀i∈I,0<r i)(ht:∀i∈I,0≤t i∧t i≤b*r i)
    (hp:∀i∈I,(r i*P i)^2≤K*V i):
    (∑i∈I,(t i*P i)^2)≤K*b^2*(∑i∈I,V i):=by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  calc
    _=(t i)^2*(P i)^2:=mul_pow _ _ _
    _≤(b*r i)^2*(P i)^2:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ht i hi).1 (ht i hi).2 2) (sq_nonneg _)
    _=b^2*(r i*P i)^2:=by ring
    _≤b^2*(K*V i):=mul_le_mul_of_nonneg_left (hp i hi) (sq_nonneg _)
    _=K*b^2*V i:=by ring

end YauGap.Rotation
