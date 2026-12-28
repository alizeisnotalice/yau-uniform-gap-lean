module
public import YauGap.Rotation.IncrementGroupedScale

@[expose] public noncomputable section
open Filter Set Function MeasureTheory
open scoped Topology BigOperators
namespace YauGap.Rotation

variable {ι:Type*}

/-- The eight actual terms of the scalar-column increment estimate are kept
separate before finite summation. The two fixed-list errors can eventually
be o(σ); the leading constants do not depend on the number of radii. -/
theorem increment_eight_sq (a b c d e f g h:ℝ):
    (a+b+c+d+e+f+g+h)^2≤8*(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2):=by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (a-e),
    sq_nonneg (a-f),sq_nonneg (a-g),sq_nonneg (a-h),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (b-e),sq_nonneg (b-f),sq_nonneg (b-g),sq_nonneg (b-h),
    sq_nonneg (c-d),sq_nonneg (c-e),sq_nonneg (c-f),sq_nonneg (c-g),sq_nonneg (c-h),
    sq_nonneg (d-e),sq_nonneg (d-f),sq_nonneg (d-g),sq_nonneg (d-h),
    sq_nonneg (e-f),sq_nonneg (e-g),sq_nonneg (e-h),sq_nonneg (f-g),sq_nonneg (f-h),sq_nonneg (g-h)]

/-- Group the exact per-radius increment receiver. J is the leading trace
part; G the actual source L²; C0 the constant source compensation; P the
local ξp_f volume term; D the differentiated ξT_f term; X the undifferentiated
ξT_f term; E the projected trace small pairing and Z any remaining low-order
L² error. Each quantity is real and distinct. -/
theorem increment_grouped_budget (I:Finset ι){σ b K:ℝ}(hσ:0≤σ)(hb:0≤b)(hK:0≤K)
    (r t J G C0 P D X E Z W V:ι→ℝ)
    (hr:∀i∈I,0<r i)(ht:∀i∈I,0≤t i∧t i≤b*r i)
    (hJ:∀i∈I,0≤J i)(hG:∀i∈I,0≤G i)(hC0:∀i∈I,0≤C0 i)
    (hP:∀i∈I,0≤P i)(hD:∀i∈I,0≤D i)(hX:∀i∈I,0≤X i)
    (hE:∀i∈I,0≤E i)(hZ:∀i∈I,0≤Z i)(hW:∀i∈I,0≤W i)(hV:∀i∈I,0≤V i)
    (hconst:∀i∈I,C0 i^2≤K*σ/(r i)^2*G i^2)
    (hloc:∀i∈I,P i^2≤K*(σ/r i)^2*V i)
    (hderiv:∀i∈I,(r i*D i)^2≤K*Z i^2)
    (hIncrement:∀i∈I,W i≤K*(Real.sqrt ((σ/r i)*t i)*J i+
      t i*Real.sqrt ((σ/r i)/r i)*G i+t i*C0 i+t i*P i+t i*D i+X i+E i+Z i)):
    (∑i∈I,W i^2)≤8*K^2*(
      b*σ*(∑i∈I,J i^2)+(1+K)*b^2*σ*(∑i∈I,G i^2)+
      K*b^2*σ^2*(∑i∈I,V i)+(∑i∈I,X i^2)+(∑i∈I,E i^2)+
      (1+K*b^2)*(∑i∈I,Z i^2)):=by
  let A i:=Real.sqrt ((σ/r i)*t i)*J i
  let B i:=t i*Real.sqrt ((σ/r i)/r i)*G i
  let C i:=t i*C0 i
  let L i:=t i*P i
  let T i:=t i*D i
  have hPoint(i:ι)(hi:i∈I):W i^2≤8*K^2*(A i^2+B i^2+C i^2+L i^2+T i^2+X i^2+E i^2+Z i^2):=by
    have h:=hIncrement i hi
    change W i≤K*(A i+B i+C i+L i+T i+X i+E i+Z i) at h
    calc
      _≤(K*(A i+B i+C i+L i+T i+X i+E i+Z i))^2:=pow_le_pow_left₀ (hW i hi) h 2
      _=K^2*(A i+B i+C i+L i+T i+X i+E i+Z i)^2:=mul_pow _ _ _
      _≤K^2*(8*(A i^2+B i^2+C i^2+L i^2+T i^2+X i^2+E i^2+Z i^2)):=
        mul_le_mul_of_nonneg_left (increment_eight_sq ..) (sq_nonneg _)
      _=_:=by ring
  have hA:=increment_grouped_trace_factor I hσ hb r t J hr ht
  have hB:=increment_grouped_load_factor I hσ hb r t G hr ht
  have hC:=increment_grouped_constant_factor I hσ hb hK r t C0 G hr ht hconst
  have hL:=increment_grouped_local_p_factor I hσ hb hK r t P V hr ht hV hloc
  have hT:=increment_grouped_multiplier_factor I hb hK r t D (fun i=>Z i^2) hr ht hderiv
  calc
    _≤∑i∈I,8*K^2*(A i^2+B i^2+C i^2+L i^2+T i^2+X i^2+E i^2+Z i^2):=Finset.sum_le_sum hPoint
    _=8*K^2*((∑i∈I,A i^2)+(∑i∈I,B i^2)+(∑i∈I,C i^2)+(∑i∈I,L i^2)+
        (∑i∈I,T i^2)+(∑i∈I,X i^2)+(∑i∈I,E i^2)+(∑i∈I,Z i^2)):=by
      rw [←Finset.mul_sum]
      simp only [Finset.sum_add_distrib]
    _≤_:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change (∑i∈I,A i^2)≤_ at hA
      change (∑i∈I,B i^2)≤_ at hB
      change (∑i∈I,C i^2)≤_ at hC
      change (∑i∈I,L i^2)≤_ at hL
      change (∑i∈I,T i^2)≤_ at hT
      calc
        _≤b*σ*(∑i∈I,J i^2)+b^2*σ*(∑i∈I,G i^2)+K*b^2*σ*(∑i∈I,G i^2)+
          K*b^2*σ^2*(∑i∈I,V i)+K*b^2*(∑i∈I,Z i^2)+(∑i∈I,X i^2)+(∑i∈I,E i^2)+(∑i∈I,Z i^2):=by
            exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hA hB) hC) hL) hT) le_rfl) le_rfl) le_rfl
        _=_:=by ring

end YauGap.Rotation
