module
public import YauGap.Rotation.RootWedgeDerivativeSchur
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace YauGap.Rotation

/-- Finite weighted Cauchy for ENNReal, valid even for infinite summands.
The weights are positive finite geometric values. -/
theorem root_wedge_ennreal_weighted (N:ℕ)(u:ℕ→ℝ≥0∞):
    (∑ j∈Finset.range N,u j)^2≤4*(∑ j∈Finset.range N,(ENNReal.ofReal ((3/4:ℝ)^j))⁻¹*u j^2) := by
  let s:=Finset.range N
  let w j:=ENNReal.ofReal ((3/4:ℝ)^j)
  have hW(j:ℕ):w j*(w j)⁻¹=1:=ENNReal.mul_inv_cancel (by simp[w]) ENNReal.ofReal_ne_top
  have h₁ (j:ℕ):w j*(u j*(w j)⁻¹)=u j:=by rw [mul_left_comm,hW,mul_one]
  have h₂ (j:ℕ):w j*(u j*(w j)⁻¹)^2=(w j)⁻¹*u j^2:=by
    calc
      _=(w j*(w j)⁻¹)*((w j)⁻¹*u j^2):=by ring
      _=_:=by rw [hW,one_mul]
  have h:=root_wedge_weighted_sq (Measure.count.restrict (↑s:Set ℕ)) w
    (fun j=>u j*(w j)⁻¹) (measurable_of_countable _) (measurable_of_countable _)
  simp_rw [h₁,h₂] at h
  simp only [lintegral_finset,Measure.count_singleton,mul_one] at h
  refine h.trans (mul_le_mul_left ?_ _)
  change (∑ j∈s,ENNReal.ofReal ((3/4:ℝ)^j))≤4
  rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>by positivity)]
  have hR : (∑ j∈Finset.range N,(3/4:ℝ)^j)≤4:=by
    convert root_wedge_geom_sum_le (3/4) (by norm_num) (by norm_num) N using 1 <;>norm_num
  simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hR

/-- Geometric integration of a literal nonnegative dyadic kernel sum, with
no assumption that any pointwise kernel action is finite beforehand. -/
theorem root_wedge_ennreal_dyadic {X:Type*}[MeasurableSpace X](ν:Measure X)
    (u:ℕ→X→ℝ≥0∞)(hm:∀j,Measurable (u j))(B:ℝ≥0∞)
    (hBudget:∀j,(∫⁻ x,(u j x)^2∂ν)≤ENNReal.ofReal ((1/2:ℝ)^j)*B):
    (∫⁻ x,(∑' j,u j x)^2∂ν)≤12*B:=by
  have hFin (N:ℕ):(∫⁻ x,(∑ j∈Finset.range N,u j x)^2∂ν)≤12*B:=by
    calc
      _≤∫⁻ x,4*(∑ j∈Finset.range N,(ENNReal.ofReal ((3/4:ℝ)^j))⁻¹*(u j x)^2)∂ν:=
        lintegral_mono (fun x=>root_wedge_ennreal_weighted N (fun j=>u j x))
      _=4*(∑ j∈Finset.range N,(ENNReal.ofReal ((3/4:ℝ)^j))⁻¹*(∫⁻ x,(u j x)^2∂ν)):=by
        have hM (j:ℕ):Measurable (fun x=>(ENNReal.ofReal ((3/4:ℝ)^j))⁻¹*(u j x)^2):=measurable_const.mul ((hm j).pow_const 2)
        have hS : Measurable (fun x=>∑ j∈Finset.range N,(ENNReal.ofReal ((3/4:ℝ)^j))⁻¹*(u j x)^2) := Finset.measurable_sum _ (fun j _=>hM j)
        rw [lintegral_const_mul _ hS,lintegral_finsetSum _ (f:=fun j x=>(ENNReal.ofReal ((3/4:ℝ)^j))⁻¹*(u j x)^2) (fun j _=>hM j)]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        exact lintegral_const_mul _ ((hm j).pow_const 2)
      _≤4*(∑ j∈Finset.range N,ENNReal.ofReal ((2/3:ℝ)^j)*B):=by
        apply mul_le_mul_right
        apply Finset.sum_le_sum
        intro j hj
        calc
          _≤(ENNReal.ofReal ((3/4:ℝ)^j))⁻¹*(ENNReal.ofReal ((1/2:ℝ)^j)*B):=mul_le_mul_right (hBudget j) _
          _=ENNReal.ofReal ((2/3:ℝ)^j)*B:=by
            rw [←ENNReal.ofReal_inv_of_pos (by positivity),←mul_assoc,←ENNReal.ofReal_mul (by positivity),mul_comm (((3/4:ℝ)^j)⁻¹),←div_eq_mul_inv,←div_pow]
            norm_num
      _=4*(ENNReal.ofReal (∑ j∈Finset.range N,(2/3:ℝ)^j)*B):=by
        rw [←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun j _=>by positivity)]
      _≤_:=by
        have hR : (∑ j∈Finset.range N,(2/3:ℝ)^j)≤3:=by
          convert root_wedge_geom_sum_le (2/3) (by norm_num) (by norm_num) N using 1 <;> norm_num
        have H:ENNReal.ofReal (∑ j∈Finset.range N,(2/3:ℝ)^j)≤(3:ℝ≥0∞):=by
          simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hR
        calc
          _≤4*(3*B):=mul_le_mul_right (mul_le_mul_left H _) _
          _=12*B:=by ring
  let q (N:ℕ)(x:X):=(∑ j∈Finset.range N,u j x)^2
  have hQ(N:ℕ):Measurable (q N):=(Finset.measurable_sum _ (fun j _=>hm j)).pow_const 2
  have hLim(x:X):(∑' j,u j x)^2=liminf (fun N=>q N x) atTop:=
    ((ENNReal.continuous_pow 2).continuousAt.tendsto.comp (ENNReal.tendsto_nat_tsum (fun j=>u j x))).liminf_eq.symm
  simp_rw [hLim]
  exact (lintegral_liminf_le hQ).trans (liminf_le_of_frequently_le' ((Eventually.of_forall hFin).frequently))

end YauGap.Rotation
