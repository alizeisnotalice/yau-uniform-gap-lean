module
public import YauGap.Rotation.ExponentialGreenRadialSource
public import YauGap.Rotation.ExponentialGreenRadialDifference

@[expose] public noncomputable section
open Set Filter Metric Real MeasureTheory MeasureTheory.Measure
open YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

theorem radialSourcePotential_eq_global :
    radialSourcePotential n (fun _=>1)=sphericalGlobalGreenRadial V n:=by
  funext l
  by_cases hl:l∈Ioo 0 π
  · simp only [radialSourcePotential,sphericalGlobalGreenRadial,greenFluxPrimitive,if_pos hl]
    apply intervalIntegral.integral_congr
    intro a ha
    have ha':a∈Icc 0 π:=uIcc_subset_Icc ⟨pi_div_two_pos.le,by linarith [pi_pos]⟩ ⟨hl.1.le,hl.2.le⟩ ha
    change radialSourceFlux n (fun _=>1) a / (sphericalRadialAreaRatio V n*Real.sin a^n) = _
    rw [radialSourceFlux_eq _ _ ha']
    simp
  · simp [radialSourcePotential,sphericalGlobalGreenRadial,greenFluxPrimitive,hl]

/-- The actual compact Green is exactly the normalized radial source primitive,
not an independent function satisfying only an asserted PDE. -/
theorem radialSourcePotential_eq_compact {k:ℝ→ℝ} {t:ℝ} (ht:0<t) (htπ:t≤π/2)
    (hk:IntegrableOn (fun a=>k a*(sphericalRadialAreaRatio V n*Real.sin a^n)) (Icc 0 π))
    (hSupp:∀ a∈Icc t π,k a=0) :
    radialSourcePotential n k=radialCompactGreen n (sphericalRadialAreaRatio V n) t k:=by
  let weight:=sphericalRadialAreaRatio V n
  let d (a:ℝ):ℝ:=weight*Real.sin a^n
  let F (l:ℝ):ℝ:=∫ a in π..l,d a
  let Q (l:ℝ):ℝ:=∫ a in π..l,(1-k a)*d a
  have hd:Continuous d:=continuous_const.mul (Real.continuous_sin.pow _)
  have hF:ContinuousOn F (Ioo 0 π):=
    ((hd.intervalIntegrable (μ:=volume) 0 π).absolutelyContinuousOnInterval_intervalIntegral
      (c:=π) right_mem_uIcc).continuousOn.mono (by rw [uIcc_of_le pi_pos.le]; exact Ioo_subset_Icc_self)
  have hInt:IntervalIntegrable (fun a=>(1-k a)*d a) volume 0 π:=by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le pi_pos.le]
    simp only [sub_mul,one_mul]
    exact hd.integrableOn_Icc.sub hk
  have hQ:ContinuousOn Q (Ioo 0 π):=(hInt.absolutelyContinuousOnInterval_intervalIntegral
    (c:=π) right_mem_uIcc).continuousOn.mono (by rw [uIcc_of_le pi_pos.le];exact Ioo_subset_Icc_self)
  have hω:0<weight:=sphericalRadialAreaRatio_pos n
  have hE (l:ℝ) (hl:l∈Ioo 0 π): F l-Q l=radialSourceFlux n k l := by
    have hInt':IntervalIntegrable (fun a=>k a*d a) volume π l:=
      (hk.mono_set (uIcc_subset_Icc ⟨pi_pos.le,le_rfl⟩ ⟨hl.1.le,hl.2.le⟩)).intervalIntegrable
    rw [radialSourceFlux_eq n k ⟨hl.1.le,hl.2.le⟩]
    simp only [F,Q,sub_mul,one_mul]
    rw [intervalIntegral.integral_sub (hd.intervalIntegrable _ _) hInt',sub_sub_cancel]
  have hDeriv (l:ℝ) (hl:l∈Ioo 0 π):
      HasDerivAt (fun a=>greenFluxPrimitive n weight F a-greenDensityPotential n weight k a)
        (radialSourceFlux n k l/d l) l:=by
    have H:HasDerivAt (fun a=>greenFluxPrimitive n weight F a-greenDensityPotential n weight k a)
        (F l/d l-Q l/d l) l:=
      (greenFluxPrimitive_hasDerivAt n hω hF hl).sub (greenFluxPrimitive_hasDerivAt n hω hQ hl)
    rwa [←sub_div,hE l hl] at H
  have hRad (l:ℝ) (hl:l∈Ioo 0 π):HasDerivAt (radialSourcePotential n k)
    (radialSourceFlux n k l/d l) l:=
    greenFluxPrimitive_hasDerivAt n hω (radialSourceFlux_continuous hk).continuousOn hl
  have hEq:EqOn (radialSourcePotential n k)
      (fun a=>greenFluxPrimitive n weight F a-greenDensityPotential n weight k a) (Ioo 0 π):=by
    apply isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo (0:ℝ) π).isPreconnected
      (fun l hl=>(hRad l hl).differentiableAt.differentiableWithinAt)
      (fun l hl=>(hDeriv l hl).differentiableAt.differentiableWithinAt)
      (fun l hl=>(hRad l hl).deriv.trans (hDeriv l hl).deriv.symm)
      (show π/2∈Ioo 0 π from ⟨pi_div_two_pos,by linarith [pi_pos]⟩)
    simp [radialSourcePotential,greenFluxPrimitive,greenDensityPotential]
  have H:=greenFluxPrimitive_sub_density_eq_compact n hω ht htπ hk hSupp
  funext l
  by_cases hl:l∈Ioo 0 π
  · exact (hEq hl).trans (H hl)
  · rw [radialSourcePotential,greenFluxPrimitive,if_neg hl]
    by_cases h0:0<l
    · have hπ:π≤l:=le_of_not_gt (fun h=>hl ⟨h0,h⟩)
      exact (radialCompactGreen_outer n weight t k (htπ.trans ((by linarith [pi_pos]:π/2≤π).trans hπ))).symm
    · simp [radialCompactGreen,h0]

end YauGap.Rotation
