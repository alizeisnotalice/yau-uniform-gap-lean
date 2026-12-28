module
public import YauGap.Rotation.AngularScaleGeometrySupremum

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators
namespace YauGap.Rotation

/-- Actual scalar absorption, based on the true real finite angular
supremum. The constants accommodate the source cross-term 2. -/
theorem angularScale_young_cross {x m q:ℝ}(hm:0≤m)(hq:0≤q)(h:x^2≤q*m):
    2*|x|≤m/2+2*q :=by
  have hx:0≤2*|x|:=by positivity
  have hy:0≤m/2+2*q:=by positivity
  have hsq:(2*|x|)^2≤(m/2+2*q)^2:=by
    rw [mul_pow,sq_abs]
    nlinarith [sq_nonneg (m/2-2*q)]
  by_contra! hbad
  nlinarith [mul_pos (sub_pos.mpr hbad) (show 0<(2*|x|)+(m/2+2*q) by linarith)]

/-- Simultaneous true real-supremum absorption over a finite collection.
Base controls the actual increment, order-zero and tangential parts.
Normal cross estimate is the verified derivative-square bound. The
radius and area factor compensation is κ_r r≤Kσ, not a uniform radius. -/
theorem angularScale_simultaneous_absorption {ι:Type*}(I:Finset ι)
    (F X:ι→ℝ→ℝ)(r κ E U:ι→ℝ)
    {b σ C K E₀ U₀:ℝ}(hb:0<b)(hσ:0<σ)(hC:0≤C)(hK:0≤K)(hE₀:0≤E₀)
    (hNonneg:∀i∈I,0<r i∧0≤κ i∧0≤E i)
    (hScale:∀i∈I,κ i*r i≤K*σ)
    (hE:∑i∈I,E i≤E₀)(hU:∑i∈I,U i≤U₀)
    (hFinite:∀i∈I,∃ B:ℝ,∀t,0<t→t≤b*r i→0≤F i t∧F i t≤B)
    (hCross:∀i∈I,∀t,0<t→t≤b*r i→(X i t)^2≤C*κ i*t*angularScaleLocalSup (F i) (b*r i)*E i)
    (hPoint:∀i∈I,∀t,0<t→t≤b*r i→F i t≤U i+2*|X i t|):
    ∑i∈I,angularScaleLocalSup (F i) (b*r i)≤2*U₀+4*C*K*E₀*b*σ :=by
  let M(i:ι):=angularScaleLocalSup (F i) (b*r i)
  have hM(i:ι)(hi:i∈I):0≤M i:=by
    obtain ⟨B,hB⟩:=hFinite i hi
    exact (angularScaleLocalSup_spec (F i) (mul_pos hb (hNonneg i hi).1) hB).1
  have hp(i:ι)(hi:i∈I):M i≤U i+M i/2+2*C*K*b*σ*E i:=by
    obtain ⟨hr,hκ,hE'⟩:=hNonneg i hi
    apply angularScaleLocalSup_le _ (mul_pos hb hr)
    intro t ht htr
    have hScale':κ i*t≤K*b*σ:=by
      calc
        _≤κ i*(b*r i):=mul_le_mul_of_nonneg_left htr hκ
        _=b*(κ i*r i):=by ring
        _≤b*(K*σ):=mul_le_mul_of_nonneg_left (hScale i hi) hb.le
        _=_:=by ring
    have hX:(X i t)^2≤(C*K*b*σ*E i)*M i:=by
      calc
        _≤C*κ i*t*M i*E i:=hCross i hi t ht htr
        _=C*(κ i*t)*M i*E i:=by ring
        _≤C*(K*b*σ)*M i*E i:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hScale' hC) (hM i hi)) hE'
        _=_:=by ring
    have hY:=angularScale_young_cross (hM i hi) (show 0≤C*K*b*σ*E i by positivity) hX
    linarith [hPoint i hi t ht htr,hY]
  have hsum:=Finset.sum_le_sum hp
  simp only [Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum] at hsum
  have hEE:2*C*K*b*σ*(∑i∈I,E i)≤2*C*K*b*σ*E₀:=mul_le_mul_of_nonneg_left hE (by positivity)
  change ∑i∈I,M i≤_
  linarith [hsum,hEE,hU]

end YauGap.Rotation
