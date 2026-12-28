module

public import YauGap.Sampling.LocalSphereCapGreen
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry Set Filter MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ}

noncomputable def localSphereCapDistance (p : E (n+2)) (R : ℝ) (y : E (n+2)) : ℝ :=
  ⟪p,y⟫_ℝ-localSphereCapLevel R

noncomputable def localSphereCapPoleFactor (p x : E (n+2)) (R : ℝ) : ℝ :=
  4*(⟪p,x⟫_ℝ-localSphereCapLevel R)/(1-(localSphereCapLevel R)^2)

noncomputable def localSphereCapBoundaryWeight (n : ℕ) (R : ℝ) (p x y : E (n+2)) : ℝ :=
  localConformalExponent n*localSphereCapPoleFactor p x R*
    (localChordCoordinate x y)^(-localConformalExponent n-1)

/-- A positive regularized divided-difference integral. On the collar
it will agree exactly with G/s. Away from the collar the clamp only
provides a continuous ambient extension for the true boundary law. -/
noncomputable def localSphereCapCollarFactor (n : ℕ) (R e : ℝ)
    (p x y : E (n+2)) : ℝ :=
  localConformalExponent n*localSphereCapPoleFactor p x R*
    ∫ v in Icc (0:ℝ) 1,
      (max e (localChordCoordinate x y+v*localSphereCapPoleFactor p x R*localSphereCapDistance p R y))^
        (-localConformalExponent n-1)

theorem localSphereCapPoleFactor_pos (p x : E (n+2)) (hp : ‖p‖=1) (hx : ‖x‖=1)
    {R : ℝ} (hR : 0<R) (hR1 : R≤1) (hxB : x∈ball p R) :
    0<localSphereCapPoleFactor p x R := by
  have ⟨hτ,hτ1⟩ := localSphereCapLevel_range hR hR1
  have ht := (localSphereCapLevel_mem p x hp hx hR).mp hxB
  unfold localSphereCapPoleFactor
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr ht))
    (by nlinarith [mul_pos (sub_pos.mpr hτ1) (show 0<1+localSphereCapLevel R by positivity)])

theorem localSphereCapCollarFactor_continuous (n : ℕ) (R : ℝ) {e : ℝ} (he : 0<e)
    (p x : E (n+2)) : Continuous (localSphereCapCollarFactor n R e p x) := by
  let f : E (n+2)→ℝ→ℝ := fun y v=>
      (max e (localChordCoordinate x y+v*localSphereCapPoleFactor p x R*localSphereCapDistance p R y))^
        (-localConformalExponent n-1)
  have hF : Continuous f.uncurry := by
    have hArg : Continuous (fun z:E (n+2)×ℝ =>
      max e (localChordCoordinate x z.1+z.2*localSphereCapPoleFactor p x R*localSphereCapDistance p R z.1)) :=
      continuous_const.sup (((contDiff_localChordCoordinate x).continuous.comp continuous_fst).add
        ((continuous_snd.mul continuous_const).mul
          (((innerSL ℝ p).continuous.comp continuous_fst).sub continuous_const)))
    apply continuous_iff_continuousAt.mpr
    intro z
    have hR : ContinuousAt (fun t:ℝ=>t^(-localConformalExponent n-1))
      (max e (localChordCoordinate x z.1+z.2*localSphereCapPoleFactor p x R*localSphereCapDistance p R z.1)) :=
      Real.continuousAt_rpow_const _ _ (Or.inl (he.trans_le (le_max_left _ _)).ne')
    exact hR.comp (f:=fun z:E (n+2)×ℝ =>
      max e (localChordCoordinate x z.1+z.2*localSphereCapPoleFactor p x R*localSphereCapDistance p R z.1))
      (x:=z) hArg.continuousAt
  have hI : ContDiff ℝ 0 (fun y=>∫ v in Icc (0:ℝ) 1,f y v) :=
    (contDiff_zero.mpr hF).parametric_integral isCompact_Icc Subset.rfl (isCompact_Icc.measure_lt_top.ne)
  exact continuous_const.mul hI.continuous

theorem localSphereCapCollarFactor_on_boundary (n : ℕ) (R : ℝ) {e : ℝ} (he : 0<e)
    (p x y : E (n+2)) (hs : localSphereCapDistance p R y=0)
    (hq : e≤localChordCoordinate x y) :
    localSphereCapCollarFactor n R e p x y=localSphereCapBoundaryWeight n R p x y := by
  unfold localSphereCapCollarFactor localSphereCapBoundaryWeight
  simp only [hs,mul_zero,add_zero,max_eq_right hq,integral_const,Measure.real,
    Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,ENNReal.toReal_one,one_smul]

/-- Exact one-variable FTC divided difference, valid also at s=0
with the continuous collar factor from the same formula. -/
theorem localSphereCap_divided_difference {a q β s e : ℝ} (hq : 0<q)
    (hβ : 0≤β) (hs : 0≤s) (heq : e≤q) :
    q^(-a)-(q+β*s)^(-a)=
      s*(a*β*(∫ v in Icc (0:ℝ) 1,(max e (q+v*β*s))^(-a-1))) := by
  let F:=fun v:ℝ=>(q+v*β*s)^(-a)
  let D:=fun v:ℝ=>(-a)*(q+v*β*s)^(-a-1)*(β*s)
  have hPos (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : 0<q+v*β*s := add_pos_of_pos_of_nonneg hq (mul_nonneg (mul_nonneg hv.1 hβ) hs)
  have hd (v : ℝ) (hv:v∈Icc (0:ℝ) 1) : HasDerivAt F (D v) v := by
    have hD : HasDerivAt (fun u:ℝ=>q+u*β*s) (β*s) v := by
      have h := (((hasDerivAt_id v).mul_const β).mul_const s).const_add q
      simpa only [id,one_mul] using h
    have h := (Real.hasDerivAt_rpow_const (x:=q+v*β*s) (p:=-a) (Or.inl (hPos v hv).ne')).comp v hD
    exact h
  have hCont : ContinuousOn D (Icc (0:ℝ) 1) := by
    intro v hv
    have h : ContinuousAt (fun t:ℝ=>(q+t*β*s)^(-a-1)) v :=
      (Real.continuousAt_rpow_const _ _ (Or.inl (hPos v hv).ne')).comp
        (f:=fun t:ℝ=>q+t*β*s)
        (continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const)).continuousAt
    exact (continuousAt_const.mul h |>.mul continuousAt_const).continuousWithinAt
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=F) (f':=D) (a:=0) (b:=1)
    (by intro v hv;rw [uIcc_of_le zero_le_one] at hv;exact hd v hv)
    (by apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le zero_le_one];exact hCont)
  rw [intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc,
    show D=(fun v=>(-a*β*s)*(q+v*β*s)^(-a-1)) by funext v;dsimp [D];ring,integral_const_mul] at hInt
  have hEq : (∫ v in Icc (0:ℝ) 1,(max e (q+v*β*s))^(-a-1))=
      ∫ v in Icc (0:ℝ) 1,(q+v*β*s)^(-a-1) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    change (max e (q+v*β*s))^(-a-1)=(q+v*β*s)^(-a-1)
    rw [max_eq_right (heq.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hv.1 hβ) hs)))]
  rw [hEq]
  dsimp [F] at hInt
  simp only [zero_mul,mul_zero,add_zero,one_mul] at hInt
  linarith [show (-a*β*s)*(∫ v in Icc (0:ℝ) 1,(q+v*β*s)^(-a-1)) =
    -(s*(a*β*(∫ v in Icc (0:ℝ) 1,(q+v*β*s)^(-a-1)))) by ring]

end YauGap.Sampling
