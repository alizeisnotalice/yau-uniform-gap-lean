module

public import YauGap.Sampling.ActualSpatialCutoffKernelL1

/-! The exact differentiated spherical radial kernel, not a Euclidean
substitute, and its physical volume row bound. -/

@[expose] public noncomputable section
open Filter Function MeasureTheory Metric Set Real
open scoped ENNReal InnerProductSpace Topology
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Rotation
variable {n:ℕ}

def actualSpatialAngle (y x:E (n+2)) : ℝ:=Real.arccos ⟪y,x⟫_ℝ

def actualSpatialGradientKernel (K:ℝ→ℝ) (t:ℝ) (y x:E (n+2)) : E (n+2) :=
  let l:=actualSpatialAngle y x
  if 0<l∧l<t then (-(deriv K l/Real.sin l)) • roundProjection x y else 0

theorem actualSpatialAngle_measurable :
    Measurable (fun p:E (n+2)×E (n+2)=>actualSpatialAngle p.1 p.2) :=
  Real.continuous_arccos.measurable.comp ((continuous_fst.inner continuous_snd).measurable)

theorem actualSpatialGradientKernel_measurable (K:ℝ→ℝ) (t:ℝ) :
    Measurable (fun p:E (n+2)×E (n+2)=>actualSpatialGradientKernel K t p.1 p.2) := by
  let l:=fun p:E (n+2)×E (n+2)=>actualSpatialAngle p.1 p.2
  have hl:Measurable l:=actualSpatialAngle_measurable
  let G:=fun p:E (n+2)×E (n+2)=>(-(deriv K (l p)/Real.sin (l p))) • roundProjection p.2 p.1
  have hP:Continuous (fun p:E (n+2)×E (n+2)=>roundProjection p.2 p.1):=by unfold roundProjection;fun_prop
  have hG:Measurable G:=(((measurable_deriv K).comp hl).div (Real.continuous_sin.measurable.comp hl)).neg.smul hP.measurable
  let S:={p:E (n+2)×E (n+2)|0<l p∧l p<t}
  have hS:MeasurableSet S:=(measurableSet_lt measurable_const hl).inter (measurableSet_lt hl measurable_const)
  have he : (fun p:E (n+2)×E (n+2)=>actualSpatialGradientKernel K t p.1 p.2)=S.indicator G:=by
    funext p
    by_cases hp:p∈S
    · rw [indicator_of_mem hp]
      have h' : 0<l p∧l p<t:=hp
      change (if 0<actualSpatialAngle p.1 p.2 ∧ actualSpatialAngle p.1 p.2<t then G p else 0)=G p
      rw [if_pos h']
    · rw [indicator_of_notMem hp]
      have h' : ¬(0<l p∧l p<t):=hp
      change (if 0<actualSpatialAngle p.1 p.2 ∧ actualSpatialAngle p.1 p.2<t then G p else 0)=0
      rw [if_neg h']
  rw [he]
  exact hG.indicator hS

theorem actualSpatialAngle_cos {x y:E (n+2)} (hx:‖x‖=1) (hy:‖y‖=1) :
    Real.cos (actualSpatialAngle y x)=⟪y,x⟫_ℝ := by
  have h:=abs_real_inner_le_norm y x
  rw [hx,hy,one_mul,abs_le] at h
  exact Real.cos_arccos h.1 h.2

theorem actualSpatialProjection_norm {x y:E (n+2)} (hx:‖x‖=1) (hy:‖y‖=1) :
    ‖roundProjection x y‖=Real.sin (actualSpatialAngle y x) := by
  have hcos:=actualSpatialAngle_cos hx hy
  have hs:0≤Real.sin (actualSpatialAngle y x):=Real.sin_nonneg_of_nonneg_of_le_pi
    (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hSq:‖roundProjection x y‖^2=1-⟪y,x⟫_ℝ^2:=by
    rw [roundProjection,norm_sub_sq_real,hy,norm_smul,Real.norm_eq_abs,hx,mul_one,sq_abs,
      real_inner_smul_right]
    ring
  have htrig:=Real.sin_sq_add_cos_sq (actualSpatialAngle y x)
  rw [hcos] at htrig
  nlinarith [norm_nonneg (roundProjection x y),sq_nonneg (‖roundProjection x y‖-Real.sin (actualSpatialAngle y x))]

theorem actualSpatialGradientKernel_norm (K:ℝ→ℝ) {t:ℝ} (htπ:t≤Real.pi/2)
    {x y:E (n+2)} (hx:‖x‖=1) (hy:‖y‖=1) :
    ENNReal.ofReal ‖actualSpatialGradientKernel K t y x‖=
      actualSpatialRadialDerivative K t (actualSpatialAngle y x) := by
  let l:=actualSpatialAngle y x
  by_cases h:l∈Ioo 0 t
  · have hs:0<Real.sin l:=Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2,Real.pi_pos])
    change ENNReal.ofReal ‖(if l∈Ioo 0 t then (-(deriv K l/Real.sin l))•roundProjection x y else 0)‖=(Ioo 0 t).indicator (fun l=>ENNReal.ofReal |deriv K l|) l
    rw [if_pos h,indicator_of_mem h,norm_smul,Real.norm_eq_abs,abs_neg,abs_div,abs_of_pos hs,
      actualSpatialProjection_norm hx hy]
    change ENNReal.ofReal (|deriv K l|/Real.sin l*Real.sin l)=_
    rw [div_mul_cancel₀ _ hs.ne']
  · change ENNReal.ofReal ‖(if l∈Ioo 0 t then (-(deriv K l/Real.sin l))•roundProjection x y else 0)‖=(Ioo 0 t).indicator (fun l=>ENNReal.ofReal |deriv K l|) l
    rw [if_neg h,indicator_of_notMem h,norm_zero,ENNReal.ofReal_zero]

theorem actualSpatialGradientKernel_physical_row (n:ℕ) (y:RoundSphere n) (K:ℝ→ℝ)
    {t C:ℝ} (ht:0<t) (htπ:t≤Real.pi/2) (hC:0≤C)
    (hK:∀ l∈Ioo 0 t,|deriv K l|≤C*edgeWeight n (l/t)/l^n) :
    (∫⁻ x,ENNReal.ofReal ‖actualSpatialGradientKernel K t y.val x‖ ∂sphereVolume n)≤
      ENNReal.ofReal (((roundVolume n).real univ*sphericalRadialAreaRatio (E (n+2)) n)*C*t) := by
  have h:=actualSpatialRadialDerivative_volume_row n y K ht htπ hC hK
  have hOn:∀ᵐ x∂sphereVolume n,x∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have he:(fun x=>ENNReal.ofReal ‖actualSpatialGradientKernel K t y.val x‖)=ᵐ[sphereVolume n]
      fun x=>actualSpatialRadialDerivative K t (actualSpatialAngle y.val x):=by
    filter_upwards [hOn] with x hx
    exact actualSpatialGradientKernel_norm K htπ hx (mem_sphere_zero_iff_norm.mp y.property)
  rw [lintegral_congr_ae he]
  exact h

/-- At every nonpolar interior angle the displayed kernel is exactly
the projected derivative of the scalar radial Green kernel. -/
theorem actualSpatialGradientKernel_exact_inner (K:ℝ→ℝ) (t:ℝ)
    {x y:E (n+2)} (hx:‖x‖=1) (hy:‖y‖=1) (ht:t≤Real.pi/2)
    (h:actualSpatialAngle y x∈Ioo 0 t) (hK:DifferentiableAt ℝ K (actualSpatialAngle y x)) :
    sphereProjectedGradient (fun z=>K (actualSpatialAngle y z)) x=
      actualSpatialGradientKernel K t y x := by
  let l:=actualSpatialAngle y x
  have hcos:=actualSpatialAngle_cos hx hy
  have hs:0<Real.sin l:=Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2,Real.pi_pos])
  have htrig:=Real.sin_sq_add_cos_sq l
  change Real.cos l=⟪y,x⟫_ℝ at hcos
  rw [hcos] at htrig
  have hneg:⟪y,x⟫_ℝ≠-1:=by intro he;rw [he] at htrig;nlinarith [sq_pos_of_pos hs]
  have hpos:⟪y,x⟫_ℝ≠1:=by intro he;rw [he] at htrig;nlinarith [sq_pos_of_pos hs]
  have hsqrt : √(1-⟪y,x⟫_ℝ^2)=Real.sin l:=by
    rw [show 1-⟪y,x⟫_ℝ^2=Real.sin l^2 by linarith,Real.sqrt_sq hs.le]
  have hAngle:HasFDerivAt (actualSpatialAngle y) ((-(1/Real.sin l))•innerSL ℝ y) x:=by
    have hh :=
      (Real.hasDerivAt_arccos hneg hpos).comp_hasFDerivAt x ((innerSL ℝ y).hasFDerivAt (x:=x))
    change HasFDerivAt (fun z:E (n+2)=>Real.arccos ⟪y,z⟫_ℝ) _ x
    simpa only [hsqrt,Function.comp_def,innerSL_apply_apply] using hh
  have hh:=hK.hasDerivAt.comp_hasFDerivAt x hAngle
  have hDer := hh.fderiv
  unfold sphereProjectedGradient gradient
  change _=(if actualSpatialAngle y x∈Ioo 0 t then (-(deriv K l/Real.sin l))•roundProjection x y else 0)
  rw [if_pos h]
  change roundProjection x ((InnerProductSpace.toDual ℝ (E (n+2))).symm
    (fderiv ℝ (K ∘ actualSpatialAngle y) x))=_
  rw [hDer,map_smul,map_smul]
  have hDual : (InnerProductSpace.toDual ℝ (E (n+2))).symm (innerSL ℝ y)=y:=by
    exact (InnerProductSpace.toDual ℝ (E (n+2))).symm_apply_apply y
  rw [hDual,smul_smul]
  rw [show deriv K (actualSpatialAngle y x)=deriv K l from rfl]
  have he : deriv K l * (-(1/Real.sin l))=-(deriv K l/Real.sin l):=by ring
  rw [he]
  unfold roundProjection
  simp only [real_inner_smul_left,smul_sub,smul_smul]

end YauGap.Sampling
