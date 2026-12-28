module

public import YauGap.Sampling.LocalGreenDerivativeAngular
public import YauGap.Sampling.LocalGreenDerivativeRemainder

/-! # True off-diagonal chord difference bounds for the spherical Green kernel -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Real
open scoped ENNReal InnerProductSpace Topology

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Rotation

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

theorem localGreen_sin_near_lower {x y : F} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hr : 0<dist x y) (hr1 : dist x y≤1) :
    dist x y/2≤Real.sin (localGreenAngle x y) := by
  rw [localGreen_sin_chord hx hy (hr1.trans_lt (by norm_num)),div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by norm_num; exact (localGreenGamma_near hr hr1).1) hr.le

theorem localGreen_sin_near_upper {x y : F} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hr : 0<dist x y) (hr1 : dist x y≤1) :
    Real.sin (localGreenAngle x y)≤dist x y := by
  rw [localGreen_sin_chord hx hy (hr1.trans_lt (by norm_num))]
  exact mul_le_of_le_one_right hr.le (localGreenGamma_near hr hr1).2.1

/-- Scalar potential difference on comparable near chord radii. -/
theorem localGreen_value_difference (n : ℕ)
    (b : OrthonormalBasis (Fin (n+2)) ℝ F)
    {x z y : F} (hx : ‖x‖=1) (hz : ‖z‖=1) (hy : ‖y‖=1)
    (hr : 0<dist x y) (hr1 : dist x y≤1) (hs1 : dist z y≤1)
    (hd : dist x z≤dist x y/2) :
    |sphericalGlobalGreenRadial F n (localGreenAngle x y)-
      sphericalGlobalGreenRadial F n (localGreenAngle z y)|≤
      ((π/2)*(4:ℝ)^n/sphericalRadialAreaRatio F n)*dist x z/(dist x y)^n := by
  let r:=dist x y
  let d:=dist x z
  let ω:=sphericalRadialAreaRatio F n
  let a:=localGreenAngle x y
  let c:=localGreenAngle z y
  have hω : 0<ω:=sphericalRadialAreaRatio_pos n
  have hs2 : r/2≤dist z y:=by linarith [dist_triangle x z y]
  have hs : 0<dist z y:=(half_pos hr).trans_le hs2
  have ha:=localGreen_angle_mem hx hy hr (hr1.trans_lt (by norm_num))
  have hc:=localGreen_angle_mem hz hy hs (hs1.trans_lt (by norm_num))
  have hdiff : |a-c|≤π/2*d:=localGreenAngle_difference hx hz hy
  have hSa : r/4≤Real.sin a:=(show r/4≤r/2 by linarith).trans (localGreen_sin_near_lower hx hy hr hr1)
  have hSc : r/4≤Real.sin c:=(show r/4≤dist z y/2 by linarith [hs2]).trans (localGreen_sin_near_lower hz hy hs hs1)
  have hScale (v : ℝ) (hv : r/4≤Real.sin v) :
      (π/2*d)/(ω*(Real.sin v)^n)≤((π/2)*4^n/ω)*d/r^n := by
    have hDen : 0<ω*(r/4)^n := mul_pos hω (pow_pos (by positivity : 0<r/4) _)
    calc
      _ ≤ (π/2*d)/(ω*(r/4)^n) := div_le_div_of_nonneg_left (mul_nonneg Real.pi_div_two_pos.le (dist_nonneg (x:=x) (y:=z)))
        hDen (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv _) hω.le)
      _ = _ := by rw [div_pow]; field_simp [hω.ne',hr.ne'] <;> ring
  change |sphericalGlobalGreenRadial F n a-sphericalGlobalGreenRadial F n c|≤_
  rcases le_or_gt a c with hac|hac
  · have h:=localGreen_radial_difference n b ⟨y,mem_sphere_zero_iff_norm.mpr hy⟩
      ha.1 (localGreen_angle_le_halfPi hz hy hs1) hac
    have hD : 0<ω*Real.sin a^n:=mul_pos hω (pow_pos (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2) _)
    refine h.trans ((div_le_div_of_nonneg_right ?_ hD.le).trans (hScale a hSa))
    rwa [abs_of_nonpos (sub_nonpos.mpr hac),neg_sub] at hdiff
  · rw [abs_sub_comm]
    have h:=localGreen_radial_difference n b ⟨y,mem_sphere_zero_iff_norm.mpr hy⟩
      hc.1 (localGreen_angle_le_halfPi hx hy hr1) hac.le
    have hD : 0<ω*Real.sin c^n:=mul_pos hω (pow_pos (Real.sin_pos_of_pos_of_lt_pi hc.1 hc.2) _)
    refine h.trans ((div_le_div_of_nonneg_right ?_ hD.le).trans (hScale c hSc))
    rwa [abs_of_nonneg (sub_nonneg.mpr hac.le)] at hdiff

/-- Sine-power denominator difference with scale explicit. -/
theorem localGreen_invPow_difference {k : ℕ} (hk : 1≤k)
    {r u v : ℝ} (hr : 0<r) (hu : r/4≤u) (hv : r/4≤v)
    (hu2 : u≤2*r) (hv2 : v≤2*r) :
    |(u^k)⁻¹-(v^k)⁻¹|≤
      ((k:ℝ)*2^(k-1)*4^(2*k))*|u-v|/r^(k+1) := by
  have hlo : 0<r/4 := by positivity
  have hu0 := hlo.trans_le hu
  have hv0 := hlo.trans_le hv
  have huP := pow_pos hu0 k
  have hvP := pow_pos hv0 k
  have hN : |v^k-u^k|≤|u-v| *(k:ℝ)*(2*r)^(k-1) := by
    have h:=abs_pow_sub_pow_le (a:=v) (b:=u) (n:=k)
    rw [abs_sub_comm v u,abs_of_pos hu0,abs_of_pos hv0] at h
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (le_trans hv0.le (le_max_left _ _)) (max_le hv2 hu2) _)
      (mul_nonneg (abs_nonneg _) (by positivity))
  have hDen : (r/4)^(2*k)≤u^k*v^k := by
    rw [show 2*k=k*2 by omega,pow_mul,pow_two]
    exact mul_le_mul (pow_le_pow_left₀ hlo.le hu k) (pow_le_pow_left₀ hlo.le hv k)
      (by positivity) (pow_nonneg hu0.le _)
  have hEq : (u^k)⁻¹-(v^k)⁻¹=(v^k-u^k)/(u^k*v^k) := by
    field_simp [huP.ne',hvP.ne']
  rw [hEq,abs_div,abs_of_pos (mul_pos huP hvP)]
  calc
    _≤(|u-v| *(k:ℝ)*(2*r)^(k-1))/(u^k*v^k) :=
      div_le_div_of_nonneg_right hN (mul_pos huP hvP).le
    _≤(|u-v| *(k:ℝ)*(2*r)^(k-1))/(r/4)^(2*k) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hlo _) hDen
    _=_ := by
      rw [mul_pow,div_pow,show 2*k=(k-1)+(k+1) by omega,pow_add]
      field_simp [hr.ne',(pow_pos hr (k-1)).ne',(pow_pos hr (k+1)).ne'] <;> ring

/-- Tangent-projected source difference is Lipschitz in the two unit
target points, with the genuine ambient inner product. -/
theorem localGreen_tangent_difference {x z y : F} (hx : ‖x‖=1) (hz : ‖z‖=1)
    (hy : ‖y‖=1) :
    ‖(y-⟪y,x⟫_ℝ • x)-(y-⟪y,z⟫_ℝ • z)‖≤2*dist x z := by
  rw [show (y-⟪y,x⟫_ℝ • x)-(y-⟪y,z⟫_ℝ • z)=
    ⟪y,z⟫_ℝ • (z-x)+(⟪y,z⟫_ℝ-⟪y,x⟫_ℝ) • x by module]
  have hZ : |⟪y,z⟫_ℝ|≤1:=by simpa [hy,hz] using abs_real_inner_le_norm y z
  have hDiff : |⟪y,z⟫_ℝ-⟪y,x⟫_ℝ|≤dist x z := by
    rw [←inner_sub_right,dist_comm x z,dist_eq_norm]
    simpa [hy] using abs_real_inner_le_norm y (z-x)
  calc
    _≤‖⟪y,z⟫_ℝ • (z-x)‖+‖(⟪y,z⟫_ℝ-⟪y,x⟫_ℝ) • x‖:=norm_add_le _ _
    _≤1*dist x z+dist x z*1:=by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hx,norm_sub_rev,←dist_eq_norm]
      exact add_le_add (mul_le_mul_of_nonneg_right hZ dist_nonneg) (mul_le_mul_of_nonneg_right hDiff zero_le_one)
    _=_:=by ring

/-- Size of the projected source vector in terms of its chord. -/
theorem localGreen_tangent_size {x y : F} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hr1 : dist x y≤1) :
    ‖y-⟪y,x⟫_ℝ • x‖≤2*dist x y := by
  rw [localGreen_inner_chord hx hy,
    show y-(1-dist x y^2/2) • x = (y-x)+(dist x y^2/2) • x by module]
  calc
    _≤‖y-x‖+‖(dist x y^2/2) • x‖:=norm_add_le _ _
    _=dist x y+dist x y^2/2:=by
      rw [norm_sub_rev,←dist_eq_norm,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (by positivity),hx,mul_one]
    _≤_:=by nlinarith [mul_nonneg (dist_nonneg (x:=x) (y:=y)) (sub_nonneg.mpr hr1)]

/-- Uniform first derivative difference on comparable near chords:
the actual sphere derivative varies at the next inverse order. -/
theorem localGreenGradient_difference (n : ℕ)
    (b : OrthonormalBasis (Fin (n+2)) ℝ F)
    {x z y : F} (hx : ‖x‖=1) (hz : ‖z‖=1) (hy : ‖y‖=1)
    (hr : 0<dist x y) (hr1 : dist x y≤1) (hs1 : dist z y≤1)
    (hd : dist x z≤dist x y/2) :
    let ω:=sphericalRadialAreaRatio F n
    let k:=n+1
    let C:=((π/2)*4^k+(π/2)*(k:ℝ)*2^(k-1)*4^(2*k)/ω)*4+
      2*4^k/ω
    ‖localGreenGradient n x y-localGreenGradient n z y‖≤C*dist x z/(dist x y)^(n+1) := by
  let r:=dist x y
  let d:=dist x z
  let s:=dist z y
  let ω:=sphericalRadialAreaRatio F n
  let k:=n+1
  let a:=localGreenAngle x y
  let c:=localGreenAngle z y
  let u:=Real.sin a
  let v:=Real.sin c
  let Tx:=localGreenTail F n a
  let Tz:=localGreenTail F n c
  let Lx:=Tx/(ω*u^k)
  let Lz:=Tz/(ω*v^k)
  let Qx:=y-⟪y,x⟫_ℝ • x
  let Qz:=y-⟪y,z⟫_ℝ • z
  have hω : 0<ω:=sphericalRadialAreaRatio_pos n
  have hs₂ : r/2≤s:=by linarith [dist_triangle x z y]
  have hs : 0<s:=(half_pos hr).trans_le hs₂
  have hsU : s≤2*r:=by linarith [dist_triangle z x y,dist_comm z x]
  have ha:=localGreen_angle_mem hx hy hr (hr1.trans_lt (by norm_num))
  have hc:=localGreen_angle_mem hz hy hs (hs1.trans_lt (by norm_num))
  have hU : r/4≤u:=(show r/4≤r/2 by linarith).trans (localGreen_sin_near_lower hx hy hr hr1)
  have hV : r/4≤v:=(show r/4≤s/2 by linarith [hs₂]).trans (localGreen_sin_near_lower hz hy hs hs1)
  have hU2 : u≤2*r:=(localGreen_sin_near_upper hx hy hr hr1).trans (by linarith)
  have hV2 : v≤2*r:=(localGreen_sin_near_upper hz hy hs hs1).trans hsU
  have hu : 0<u:=(by positivity : 0<r/4).trans_le hU
  have hv : 0<v:=(by positivity : 0<r/4).trans_le hV
  have hTx:=localGreenTail_bounds n b ⟨y,mem_sphere_zero_iff_norm.mpr hy⟩ ha
  have hTz:=localGreenTail_bounds n b ⟨y,mem_sphere_zero_iff_norm.mpr hy⟩ hc
  have hTd : |Tx-Tz|≤ω*(π/2*d) :=
    (localGreenTail_difference n a c).trans (mul_le_mul_of_nonneg_left (localGreenAngle_difference hx hz hy) hω.le)
  have huv : |u-v|≤π/2*d:=(Real.abs_sin_sub_sin_le a c).trans (localGreenAngle_difference hx hz hy)
  let I:= (k:ℝ)*2^(k-1)*4^(2*k)
  let H:= (π/2)*4^k+(π/2)*I/ω
  have hH : 0≤H:=by dsimp [H,I];positivity
  have hPow := localGreen_invPow_difference (k:=k) (by dsimp [k];omega) hr hU hV hU2 hV2
  have hUinv : (u^k)⁻¹≤4^k/r^k := by
    have hh := inv_anti₀ (pow_pos (by positivity : 0<r/4) k)
      (pow_le_pow_left₀ (by positivity : 0≤r/4) hU k)
    rw [div_pow,inv_div] at hh
    exact hh
  have hLx : 0≤Lx:=div_nonneg hTx.1 (mul_pos hω (pow_pos hu _)).le
  have hLxB : Lx≤4^k/ω/r^k := by
    dsimp [Lx]
    rw [div_mul_eq_div_div]
    have h := mul_le_mul_of_nonneg_right hUinv (inv_nonneg.mpr hω.le)
    have ht : Tx/ω≤1/ω := div_le_div_of_nonneg_right hTx.2.1 hω.le
    rw [div_eq_mul_inv _ (u^k)]
    calc
      _≤(1/ω)*(u^k)⁻¹:=mul_le_mul_of_nonneg_right ht (inv_nonneg.mpr (pow_nonneg hu.le _))
      _≤_:=by convert h using 1 <;> ring
  have hLd : |Lx-Lz|≤H*d/r^(k+1) := by
    have hEq : Lx-Lz=ω⁻¹*((Tx-Tz)*(u^k)⁻¹+Tz*((u^k)⁻¹-(v^k)⁻¹)) := by
      dsimp [Lx,Lz]; ring
    rw [hEq,abs_mul,abs_of_nonneg (inv_nonneg.mpr hω.le)]
    have hTerm1 : |(Tx-Tz)*(u^k)⁻¹|≤ω*(π/2*d)*(4^k/r^k) := by
      rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hu.le _))]
      exact mul_le_mul hTd hUinv (inv_nonneg.mpr (pow_nonneg hu.le _)) (by positivity)
    have hTerm2 : |Tz*((u^k)⁻¹-(v^k)⁻¹)|≤I*(π/2*d)/r^(k+1) := by
      rw [abs_mul,abs_of_nonneg hTz.1]
      have hP : |(u^k)⁻¹-(v^k)⁻¹|≤I*(π/2*d)/r^(k+1) :=
        hPow.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huv (by positivity)) (by positivity))
      exact (mul_le_mul hTz.2.1 hP (abs_nonneg _) zero_le_one).trans_eq (by ring)
    have hTerm1' : ω*(π/2*d)*(4^k/r^k)≤ω*(π/2*d)*4^k/r^(k+1) := by
      have hRpow : r^(k+1)≤r^k := by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr.le _) hr1
      have hR0 : 0<r^(k+1) := pow_pos hr _
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity : 0≤(4:ℝ)^k) hR0 hRpow)
        (by positivity) |>.trans_eq (by ring)
    calc
      _≤ω⁻¹*(|(Tx-Tz)*(u^k)⁻¹|+|Tz*((u^k)⁻¹-(v^k)⁻¹)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (inv_nonneg.mpr hω.le)
      _≤ω⁻¹*(ω*(π/2*d)*4^k/r^(k+1)+I*(π/2*d)/r^(k+1)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hTerm1.trans hTerm1') hTerm2) (inv_nonneg.mpr hω.le)
      _=_:=by dsimp [H]; field_simp [hω.ne'] <;> ring
  have hQ := localGreen_tangent_difference hx hz hy
  have hQz : ‖Qz‖≤4*r:=(localGreen_tangent_size hz hy hs1).trans (by linarith [hsU])
  rw [localGreenGradient_exact n hx hy hr (hr1.trans_lt (by norm_num)),localGreenGradient_exact n hz hy hs (hs1.trans_lt (by norm_num))]
  dsimp only
  change ‖Lx • Qx-Lz • Qz‖≤_
  rw [show Lx • Qx-Lz • Qz = Lx • (Qx-Qz)+(Lx-Lz) • Qz by module]
  calc
    _≤‖Lx • (Qx-Qz)‖+‖(Lx-Lz) • Qz‖:=norm_add_le _ _
    _≤(4^k/ω/r^k)*(2*d)+(H*d/r^(k+1))*(4*r) := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hLx]
      exact add_le_add (mul_le_mul hLxB hQ (norm_nonneg _) (by positivity))
        (mul_le_mul hLd hQz (norm_nonneg _) (by positivity))
    _=(H*4+2*4^k/ω)*d/r^k := by
      have hr0 : r≠0:=hr.ne'
      have he : (H*d/r^(k+1))*(4*r)=H*4*d/r^k := by
        rw [pow_succ]
        rw [div_mul_eq_div_div]
        field_simp [hr0]
      rw [he]
      ring
    _=_:=by dsimp [H,I,k,d,r,ω];ring

end YauGap.Sampling
