module
public import YauGap.Hodge.ActualProductTestWedgeChargeRaw
public import YauGap.Hodge.ActualProductTestWedgeAlphaBudget

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal Classical
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Actual ambient and radial gradient equality for the compact
potential on the true off-wall volume points. -/
theorem actualProduct_potential_gradient_radial_eq {M:Set V}(hM:Hypersurface M)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ}(hG:Continuous G):
    ∀ᵐ x∂sphereVolume n,gradient (radialExtension (wedgeActualPotential M weight t k G)) x=
      roundGradient (wedgeActualPotential M weight t k G) x:=by
  have hS:∀ᵐ x∂sphereVolume n,x∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hOff:∀ᵐ x∂sphereVolume n,x∉M:=ae_iff.2 (by simpa only[not_not,ofPred_mem_eq] using sphereVolume_interface_null hM)
  filter_upwards[hS,hOff] with x hx hxM
  obtain ⟨j,hj⟩:=(actualProduct_regularized_eventuallyEq hM (weight:=weight) (t:=t) (k:=k) G hx hxM).exists
  have hF:ContDiff ℝ 1 (surfaceRegularizedPotential M weight t k G j):=(actualProduct_regularized_continuous_charge hM hw ht htπ hI hG j).1
  have hDiff:DifferentiableAt ℝ (wedgeActualPotential M weight t k G) x:=
    (hF.differentiable_one x).congr_of_eventuallyEq hj.symm
  rw[gradient_radialExtension_eq_sphereProjectedGradient hx hDiff]
  rfl

/-- Integrate the exact actual alpha pointwise inequalities at the
literal physical scale. This uses only the unscaled potential and
exterior kernel energies; the σ and κ cancellation is exact. -/
theorem actualProduct_alpha_integrated {I:Type*}[Fintype I]
    (a b U:I→V→ℝ)(u:I→V→V)(v:I→Fin 5→V→V)(χ:I→V→ℝ)(N:ℕ)(r:I→ℝ)(hr:∀i,0<r i)
    {σ κ W A D Bv Be:ℝ}(hσ:0<σ)(hκ:0<κ)(hW:0<W)(hA:0≤A)(hD:0≤D)(hBv:0≤Bv)(hBe:0≤Be)
    (hU:∀i,AEMeasurable (U i) (sphereVolume n))(hu:∀i,AEMeasurable (u i) (sphereVolume n))
    (hv:∀i l,Measurable (v i l))
    (hPt:∀ᵐ x∂sphereVolume n,
      ((univ:Finset I).filter (fun i=>χ i x≠0)).card≤N∧
      (∀i,χ i x=0→gradient (radialExtension (b i)) x=0)∧
      (∀i,a i x=-(κ/(σ*W))*U i x)∧
      (∀i,gradient (radialExtension (a i)) x=(-(κ/(σ*W)))•u i x)∧
      (∀i l,‖v i l x‖≤A/r i)∧
      (∀i,∃c:Fin 5→ℝ,(∀l,|c l|≤D)∧gradient (radialExtension (b i)) x=∑l,c l•v i l x))
    (hValue:∑i,ENNReal.ofReal (1/(r i)^2)*(∫⁻x,ENNReal.ofReal (|U i x|^2)∂sphereVolume n)
      ≤ENNReal.ofReal (Bv*σ/κ^2))
    (hExterior:∑i,∑l,∫⁻x,ENNReal.ofReal (rootWedgeSquared (u i x) (v i l x))∂sphereVolume n
      ≤ENNReal.ofReal (Be*σ/κ^2)):
    σ*(∫x,‖actualProductForm a b x‖^2∂sphereVolume n)≤(N:ℝ)*(5*D*A)^2*Bv/W^2∧
    σ*(∫x,actualProductExteriorEnergy a b x∂sphereVolume n)≤(N:ℝ)*5*D^2*Be/W^2:=by
  let s:=-(κ/(σ*W))
  let μ:=sphereVolume n
  let g(i:I)(x:V):ℝ:=(U i x)^2/(r i)^2
  let e(p:I×Fin 5)(x:V):ℝ:=rootWedgeSquared (u p.1 x) (v p.1 p.2 x)
  have he0(p:I×Fin 5)(x:V):0≤e p x:=by
    unfold e rootWedgeSquared
    have h:=pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (u p.1 x) (v p.1 p.2 x)) 2
    rw[sq_abs,mul_pow] at h
    linarith
  have hPT:∀ᵐ x∂μ,
      ‖actualProductForm a b x‖^2≤(N:ℝ)*s^2*(5*D*A)^2*(∑i,g i x)∧
      actualProductExteriorEnergy a b x≤(N:ℝ)*s^2*5*D^2*(∑p:I×Fin 5,e p x):=by
    filter_upwards[hPt] with x hx
    obtain ⟨hN,hZero,hVal,hGrad,hV,hB⟩:=hx
    obtain ⟨h1,h2⟩:=actualProduct_alpha_scaled_point a b U (fun i=>u i x) (fun i l=>v i l x) (fun i=>χ i x) x N r hr
      (s:=s) hD hA hN hZero hVal hGrad hV hB
    exact ⟨h1,by rw[Fintype.sum_prod_type];exact h2⟩
  have hgM(i:I):AEMeasurable (ENNReal.ofReal∘g i) μ:=by
    have hh:AEMeasurable (g i) μ:=(hU i).pow_const 2 |>.div_const _
    exact hh.ennreal_ofReal
  have heM(p:I×Fin 5):AEMeasurable (ENNReal.ofReal∘e p) μ:=by
    have hV: AEMeasurable (v p.1 p.2) μ:=(hv p.1 p.2).aemeasurable
    have hh:AEMeasurable (e p) μ:=((hu p.1).norm.pow_const 2 |>.mul (hV.norm.pow_const 2)).sub
      (((hu p.1).inner hV).pow_const 2)
    exact hh.ennreal_ofReal
  have hG:∑i,∫⁻x,ENNReal.ofReal (g i x)∂μ≤ENNReal.ofReal (Bv*σ/κ^2):=by
    refine le_trans ?_ hValue
    apply sum_le_sum
    intro i _
    have hEq(x:V):g i x=(1/(r i)^2)*(|U i x|^2):=by dsimp[g];rw[sq_abs];ring
    simp_rw[hEq,ENNReal.ofReal_mul (by positivity : 0≤1/(r i)^2)]
    rw[lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hE:∑p:I×Fin 5,∫⁻x,ENNReal.ofReal (e p x)∂μ≤ENNReal.ofReal (Be*σ/κ^2):=by
    rw[Fintype.sum_prod_type]
    exact hExterior
  have hI1:=actualProduct_scaled_sum_integral μ g hgM (fun i=>ae_of_all _ fun x=>div_nonneg (sq_nonneg _) (sq_nonneg _))
    (C:=(N:ℝ)*s^2*(5*D*A)^2) (W:=Bv*σ/κ^2) (by positivity) (by positivity)
    (ae_of_all _ fun _=>sq_nonneg _) (hPT.mono fun x hx=>hx.1) hG
  have hI2:=actualProduct_scaled_sum_integral μ e heM (fun p=>ae_of_all _ (he0 p))
    (C:=(N:ℝ)*s^2*5*D^2) (W:=Be*σ/κ^2) (by positivity) (by positivity)
    (ae_of_all _ fun x=>by unfold actualProductExteriorEnergy;positivity) (hPT.mono fun x hx=>hx.2) hE
  exact ⟨(mul_le_mul_of_nonneg_left hI1 hσ.le).trans_eq (by dsimp[s];field_simp <;> ring),
    (mul_le_mul_of_nonneg_left hI2 hσ.le).trans_eq (by dsimp[s];field_simp <;> ring)⟩

end YauGap.Hodge
