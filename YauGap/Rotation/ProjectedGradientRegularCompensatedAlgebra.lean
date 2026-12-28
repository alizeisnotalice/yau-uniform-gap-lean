module
public import YauGap.Rotation.ProjectedGradientRegularActualPatch

@[expose] public noncomputable section
open scoped ENNReal
namespace YauGap.Rotation

/-- All three true physical factors are kept separate. In particular
the density multiplier in the projected H energy cancels the local
charge's inverse density using the improved source density, not a
fictional uniformly bounded H jump. -/
theorem projectedRegular_compensated_algebra
    (E G H:ℝ≥0∞){d σ r t Δ Δ₀ K B L C D m Tθ:ℝ}
    (hd:0<d)(hσ:0<σ)(hr:0<r)(ht:0<t)(htr:t≤r)(hΔ:0<Δ)(hΔ₀:Δ≤Δ₀)
    (hK:0≤K)(hB:0≤B)(hL:0≤L)(hC:0≤C)(hD:0≤D)(hm:0≤m)(hT:0≤Tθ)
    (hE:let κ:=Δ*(K*σ/d/r)
        let b:=B*d/(σ*Δ)
        E≤ENNReal.ofReal C*(G+ENNReal.ofReal ((D*t*(L/r))^2)*ENNReal.ofReal m+
          ENNReal.ofReal (κ*2*t)*H+ENNReal.ofReal (κ*2*t*(2*b^2*(Tθ+120*κ*t*m))))):
    ENNReal.ofReal d*ENNReal.ofReal Δ*E≤ENNReal.ofReal C*(
      ENNReal.ofReal Δ₀*(ENNReal.ofReal d*G)+
      ENNReal.ofReal (((D*L)^2+480*K^2*B^2)*Δ₀)*ENNReal.ofReal (d*m)+
      ENNReal.ofReal (2*K*Δ₀^2*σ)*H+
      ENNReal.ofReal (4*K*B^2*d^2/σ)*ENNReal.ofReal Tθ) :=by
  let κ:=Δ*(K*σ/d/r)
  let b:=B*d/(σ*Δ)
  have hκ:0≤κ:=by dsimp [κ];positivity
  have hb:0≤b:=by dsimp[b];positivity
  have hΔn:0≤Δ₀:=hΔ.le.trans hΔ₀
  have hu:0≤t/r:=div_nonneg ht.le hr.le
  have hu1:t/r≤1:=(div_le_one hr).mpr htr
  have h1:d*Δ*(D*t*(L/r))^2*m ≤ (D*L)^2*Δ₀*(d*m):=by
    calc
      _=d*Δ*((D*L)^2*(t/r)^2)*m:=by ring
      _≤d*Δ₀*((D*L)^2*(1:ℝ)^2)*m:=by
        exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hΔ₀ hd.le)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hu1 2) (sq_nonneg _)) (by positivity) (by positivity)) hm
      _=_:=by ring
  have h2:d*Δ*(κ*2*t)≤2*K*Δ₀^2*σ:=by
    calc
      _=2*K*Δ^2*σ*(t/r):=by dsimp[κ];field_simp [hd.ne',hr.ne'] <;> ring
      _≤2*K*Δ₀^2*σ*1:=mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΔ.le hΔ₀ 2) (by positivity)) hσ.le) hu1 hu (by positivity)
      _=_:=by ring
  have h3:d*Δ*(κ*2*t*2*b^2)*Tθ≤(4*K*B^2*d^2/σ)*Tθ:=by
    calc
      _=(4*K*B^2*d^2/σ)*(t/r)*Tθ:=by dsimp[κ,b];field_simp [hd.ne',hr.ne',hσ.ne',hΔ.ne'] <;> ring
      _≤(4*K*B^2*d^2/σ)*1*Tθ:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu1 (by positivity)) hT
      _=_:=by ring
  have h4:d*Δ*(κ*2*t*2*b^2)*(120*κ*t*m)≤480*K^2*B^2*Δ₀*(d*m):=by
    calc
      _=480*K^2*B^2*Δ*(t/r)^2*(d*m):=by dsimp[κ,b];field_simp [hd.ne',hr.ne',hσ.ne',hΔ.ne'] <;> ring
      _≤480*K^2*B^2*Δ₀*(1:ℝ)^2*(d*m):=by
        exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hΔ₀ (by positivity))
          (pow_le_pow_left₀ hu hu1 2) (by positivity) (by positivity)) (by positivity)
      _=_:=by ring
  let Q:=ENNReal.ofReal C
  let w:=ENNReal.ofReal d*ENNReal.ofReal Δ
  have hE':E≤Q*(G+ENNReal.ofReal ((D*t*(L/r))^2)*ENNReal.ofReal m+
      ENNReal.ofReal (κ*2*t)*H+ENNReal.ofReal (κ*2*t*(2*b^2*(Tθ+120*κ*t*m)))):=hE
  have hG:w*G≤ENNReal.ofReal Δ₀*(ENNReal.ofReal d*G):=by
    dsimp[w]
    calc
      _≤ENNReal.ofReal d*ENNReal.ofReal Δ₀*G:=mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal hΔ₀) _) _
      _=_:=by ring
  have hMass:w*(ENNReal.ofReal ((D*t*(L/r))^2)*ENNReal.ofReal m)≤
      ENNReal.ofReal ((D*L)^2*Δ₀*(d*m)):=by
    dsimp[w]
    rw [←mul_assoc,←mul_assoc,←ENNReal.ofReal_mul hd.le,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [mul_assoc] using h1)
  have hBulk:w*(ENNReal.ofReal (κ*2*t)*H)≤ENNReal.ofReal (2*K*Δ₀^2*σ)*H:=by
    dsimp[w]
    rw [←mul_assoc,←ENNReal.ofReal_mul hd.le,←ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h2) _
  have hJump:w*ENNReal.ofReal (κ*2*t*(2*b^2*(Tθ+120*κ*t*m)))≤
      ENNReal.ofReal ((4*K*B^2*d^2/σ)*Tθ)+ENNReal.ofReal (480*K^2*B^2*Δ₀*(d*m)):=by
    dsimp[w]
    rw [←ENNReal.ofReal_mul hd.le,←ENNReal.ofReal_mul (by positivity),show d*Δ*(κ*2*t*(2*b^2*(Tθ+120*κ*t*m)))=
      d*Δ*(κ*2*t*2*b^2)*Tθ+d*Δ*(κ*2*t*2*b^2)*(120*κ*t*m) by ring,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (ENNReal.ofReal_le_ofReal h3) (ENNReal.ofReal_le_ofReal h4)
  calc
    _≤w*(Q*(G+ENNReal.ofReal ((D*t*(L/r))^2)*ENNReal.ofReal m+
        ENNReal.ofReal (κ*2*t)*H+ENNReal.ofReal (κ*2*t*(2*b^2*(Tθ+120*κ*t*m))))):=mul_le_mul_right hE' _
    _=Q*(w*G+w*(ENNReal.ofReal ((D*t*(L/r))^2)*ENNReal.ofReal m)+
        w*(ENNReal.ofReal (κ*2*t)*H)+w*ENNReal.ofReal (κ*2*t*(2*b^2*(Tθ+120*κ*t*m)))):=by ring
    _≤Q*(ENNReal.ofReal Δ₀*(ENNReal.ofReal d*G)+ENNReal.ofReal ((D*L)^2*Δ₀*(d*m))+
        ENNReal.ofReal (2*K*Δ₀^2*σ)*H+
        (ENNReal.ofReal ((4*K*B^2*d^2/σ)*Tθ)+ENNReal.ofReal (480*K^2*B^2*Δ₀*(d*m)))):=
      mul_le_mul_right (add_le_add (add_le_add (add_le_add hG hMass) hBulk) hJump) _
    _=Q*(ENNReal.ofReal Δ₀*(ENNReal.ofReal d*G)+
        (ENNReal.ofReal ((D*L)^2*Δ₀*(d*m))+ENNReal.ofReal (480*K^2*B^2*Δ₀*(d*m)))+
        ENNReal.ofReal (2*K*Δ₀^2*σ)*H+ENNReal.ofReal ((4*K*B^2*d^2/σ)*Tθ)):=by ring
    _=_:=by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul (by positivity : 0≤(((D*L)^2+480*K^2*B^2)*Δ₀)),
        ←ENNReal.ofReal_mul (by positivity : 0≤4*K*B^2*d^2/σ)]
      congr 4
      ring

end YauGap.Rotation
