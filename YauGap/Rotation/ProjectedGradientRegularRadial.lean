module
public import YauGap.Sampling.LocalSphereCompactTest
public import YauGap.Sampling.LocalSphereAnnulusScale
public import YauGap.Sampling.LocalRieszPower
public import YauGap.Hodge.WeakHessianJump

@[expose] public section
namespace YauGap.Rotation
open Geometry Hodge Sampling Harmonic Separation Metric Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology ENNReal

variable {n : ℕ}

theorem projectedRegular_chord_norm_bound (p y : E (n+2)) (hy : ‖y‖=1) :
    ‖roundProjection y p‖≤2*dist y p := by
  have he : roundProjection y p=(p-y)-⟪p-y,y⟫_ℝ • y := by
    unfold roundProjection
    rw [inner_sub_left,real_inner_self_eq_norm_sq,hy,one_pow,sub_smul,one_smul]
    module
  rw [he,dist_comm y p,dist_eq_norm]
  calc
    _≤‖p-y‖+‖⟪p-y,y⟫_ℝ • y‖:=norm_sub_le _ _
    _≤‖p-y‖+‖p-y‖ := by
      rw [norm_smul,Real.norm_eq_abs,hy,mul_one]
      have h:=abs_real_inner_le_norm (p-y) y
      rw [hy,mul_one] at h
      exact add_le_add le_rfl h
    _=_:=by ring

theorem projectedRegular_green_gradient_formula (p y : E (n+2)) {a b c d : ℝ}
    (ha : 0<a) (hab : a<b) (hbc : b≤c) (hcd : c<d) (hd : d<4) :
    roundGradient (localSphereGreenTest n p a b c d) y=
      (2*localCompactRadialFlux n a b c d (localChordCoordinate p y)) • roundProjection y p := by
  let f:=localCompactRadialProfile n a b c d
  let g:=fun u:ℝ=>f (2-2*u)
  have hf:=contDiff_localCompactRadialProfile n ha hab hbc hcd hd
  have hg : Differentiable ℝ g:=(hf.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).differentiable (by simp)
  change roundGradient (fun y=>g ⟪p,y⟫_ℝ) y=_
  rw [roundGradient_zonal hg p]
  have hD (z:ℝ) : HasDerivAt (fun u:ℝ=>2-2*u) (-2) z:=by simpa using ((hasDerivAt_id z).const_mul 2).const_sub 2
  have h:=((localCompactRadialProfile_hasDerivAt n ha hab hbc hcd hd (2-2*⟪p,y⟫_ℝ)).comp ⟪p,y⟫_ℝ (hD ⟪p,y⟫_ℝ)).deriv
  change deriv g ⟪p,y⟫_ℝ = -localCompactRadialFlux n a b c d (localChordCoordinate p y)*(-2) at h
  change deriv g ⟪p,y⟫_ℝ • roundProjection y p=_ 
  rw [h,show -localCompactRadialFlux n a b c d (localChordCoordinate p y)*(-2)=
    2*localCompactRadialFlux n a b c d (localChordCoordinate p y) by ring]

/-- Actual bound for the differentiated compact radial test, with the
jump-kernel order exactly n in chord distance and literal support;
independent of the inner regularization. -/
theorem projectedRegular_green_gradient_bound (p y : E (n+2)) (hp : ‖p‖=1) (hy : ‖y‖=1)
    {a b c d : ℝ} (ha : 0<a) (hab : a<b) (hbc : b≤c) (hcd : c<d) (hd : d≤1) :
    ENNReal.ofReal ‖roundGradient (localSphereGreenTest n p a b c d) y‖≤
      4*localInversePower (n:ℝ) (Real.sqrt d/2) p y := by
  have hd4 : d<4:=by linarith
  have hdp : 0<d:=ha.trans (hab.trans (hbc.trans_lt hcd))
  have hFormula:=projectedRegular_green_gradient_formula p y ha hab hbc hcd hd4
  have hq : localChordCoordinate p y=(dist y p)^2 := by
    rw [localChordCoordinate_eq p y hp hy,volumeSquaredChord,←dist_eq_norm]
  by_cases hy0:y=p
  · subst y
    rw [hFormula,hq,dist_self,zero_pow (by norm_num : (2:ℕ)≠0),
      localCompactRadialFlux_zero_low n hab hbc hcd ha.le,mul_zero,zero_smul,norm_zero,ENNReal.ofReal_zero]
    exact bot_le
  · have hl : 0<dist y p:=dist_pos.mpr hy0
    by_cases hNear:dist y p<Real.sqrt d
    · have hq₁ : 0<(dist y p)^2:=sq_pos_of_pos hl
      have hq₂ : (dist y p)^2≤d:=by nlinarith [Real.sq_sqrt hdp.le,Real.sqrt_nonneg d]
      let a₀:=((n:ℝ)+1)/2
      have ha₀ : 0≤a₀:=by dsimp [a₀];positivity
      have hFlux : localCompactRadialFlux n a b c d ((dist y p)^2)≤((dist y p)^2)^(-a₀) := by
        have hQ: (dist y p)^2∈Ioo (0:ℝ) 4:=⟨hq₁,hq₂.trans_lt hd4⟩
        have hDen : ((dist y p)^2)^a₀≤localChordFluxWeight n ((dist y p)^2) := by
          unfold localChordFluxWeight
          exact Real.rpow_le_rpow hq₁.le
            (by nlinarith [mul_nonneg hq₁.le (show 0≤3-(dist y p)^2 by linarith)]) ha₀
        unfold localCompactRadialFlux
        rw [ite_eq_left hQ,Real.rpow_neg hq₁.le,←one_div]
        exact (div_le_div_of_nonneg_right
          (by linarith [localSmoothRamp_le_one a b ((dist y p)^2),localSmoothRamp_nonneg c d ((dist y p)^2)])
          (localChordFluxWeight_pos n hQ).le).trans
          (div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hq₁ _) hDen)
      have hNon:=localCompactRadialFlux_nonneg n hab hbc hcd ((dist y p)^2)
      rw [hFormula,hq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
        localInversePower,indicator_of_mem (show (p,y)∈{q:E (n+2)×E (n+2)|0<dist q.2 q.1∧dist q.2 q.1<2*(Real.sqrt d/2)}
          from ⟨hl,by linarith⟩),←ENNReal.ofReal_ofNat 4,←ENNReal.ofReal_mul (by norm_num : 0≤(4:ℝ))]
      apply ENNReal.ofReal_le_ofReal
      calc
        _≤(2*((dist y p)^2)^(-a₀))*(2*dist y p) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hFlux (by norm_num)) (projectedRegular_chord_norm_bound p y hy)
            (norm_nonneg _) (by positivity)
        _=4*dist y p^(-(n:ℝ)) := by
          rw [←Real.rpow_natCast,←Real.rpow_mul hl.le]
          have he:(↑(2:ℕ):ℝ)*(-a₀)=-(n:ℝ)-1:=by dsimp [a₀];push_cast;ring
          rw [he,show -(n:ℝ)-1=-(n:ℝ)+(-1) by ring,Real.rpow_add hl,Real.rpow_neg_one]
          field_simp [hl.ne'] <;> ring
    · have hFar : d≤(dist y p)^2:=by nlinarith [Real.sq_sqrt hdp.le,Real.sqrt_nonneg d,le_of_not_gt hNear]
      rw [hFormula,hq,localCompactRadialFlux_zero_high n hab hbc hcd hFar,mul_zero,zero_smul,norm_zero,ENNReal.ofReal_zero]
      exact bot_le

end YauGap.Rotation
