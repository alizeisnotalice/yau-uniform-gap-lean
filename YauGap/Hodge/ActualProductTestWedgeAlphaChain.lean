module
public import YauGap.Hodge.ActualProductTestWedgeAlphaPoint
public import YauGap.Sampling.ActualSpatialCutoffGrowth
public import YauGap.Sampling.ActualSpatialCutoffScalarLip
public import YauGap.Limit.ActualSamplingProfileDerivatives

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset ContinuousLinearMap
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The actual outer scalar on the five original coordinates
(V,H,Z,log D,w), including the factor 1/log 2 for the dyadic gate. -/
def actualProductAlphaOuter (K δ:ℝ)(j:ℤ)(φ:ℝ→ℝ)(z:Fin 5→ℝ):ℝ:=
  actualSpatialChi K δ (z 0) (z 1) (z 2) (z 3/Real.log 2) j * deriv φ (z 4)

theorem actualProduct_alpha_outer_smooth (K δ:ℝ)(j:ℤ){φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ):
    ContDiff ℝ ∞ (actualProductAlphaOuter K δ j φ):=by
  have hder:ContDiff ℝ ∞ (deriv φ):=(contDiff_infty_iff_deriv.mp hφ).2
  unfold actualProductAlphaOuter actualSpatialChi
  apply ContDiff.mul
  · apply ContDiff.mul
    · unfold actualSpatialValueGate
      apply contDiff_prod
      intro l _
      apply (actualSpatialGate_smooth _ _).comp
      fin_cases l
      · change ContDiff ℝ ∞ (fun z:Fin 5→ℝ=>2*(3/4-z 0));fun_prop
      · change ContDiff ℝ ∞ (fun z:Fin 5→ℝ=>(4/7)*(z 0-9/4));fun_prop
      · change ContDiff ℝ ∞ (fun z:Fin 5→ℝ=>(z 1/K-1)/3);fun_prop
      · change ContDiff ℝ ∞ (fun z:Fin 5→ℝ=>2*(z 2-(1-δ))/δ);fun_prop
    · exact (actualDyadicRho_smooth j).comp (by fun_prop)
  · exact hder.comp (by fun_prop)

/-- Uniform global first derivative bound of the exact five-input
outer product, independent of the integer dyadic scale. -/
theorem actualProduct_alpha_outer_bound {K δ L:ℝ}(hK:0<K)(hδ:0<δ)(hL:0≤L):
    ∃A:ℝ,0≤A∧∀j:ℤ,∀φ:ℝ→ℝ,
      (∀u,|deriv φ u|≤L)→(∀v u,|deriv φ v-deriv φ u|≤L*min 1 |v-u|)→
      ∀z:Fin 5→ℝ,‖fderiv ℝ (actualProductAlphaOuter K δ j φ) z‖≤A:=by
  obtain ⟨T,S,hT,hS,hScalar⟩:=actualSpatial_scalar_lip
  let C:=32*T*actualSpatialScoreLip K δ+S/(Real.log 2)
  have hScore:0≤actualSpatialScoreLip K δ:=by unfold actualSpatialScoreLip;positivity
  have hC:0≤C:=by dsimp[C];positivity
  refine ⟨L*(C+1),by positivity,?_⟩
  intro j φ hp hP z
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards with y
  let D:=‖y-z‖
  have hD:0≤D:=norm_nonneg _
  have hcoord(i:Fin 5):|y i-z i|≤D:=by
    rw[←Real.norm_eq_abs]
    exact norm_le_pi_norm (y-z) i
  have hlog:|y 3/Real.log 2-z 3/Real.log 2|≤D/Real.log 2:=by
    rw[←sub_div,abs_div,abs_of_pos (Real.log_pos (by norm_num : (1:ℝ)<2))]
    exact div_le_div_of_nonneg_right (hcoord 3) (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have hh:=hScalar K δ (1/8) (1/4) (z 0) (z 1) (z 2) (y 0) (y 1) (y 2)
    (z 3/Real.log 2) (y 3/Real.log 2) j (by norm_num)
    (actualSpatialScoreLip K δ*D) (mul_nonneg hScore hD)
    (actualSpatialScore_change hK hδ hD (hcoord 0) (hcoord 1) (hcoord 2))
  let χ(z:Fin 5→ℝ):ℝ:=actualSpatialChi K δ (z 0) (z 1) (z 2) (z 3/Real.log 2) j
  have hχ:|χ y-χ z|≤C*D:=by
    unfold χ actualSpatialChi
    refine (actualSpatial_product_diff (actualDyadicRho_range _ _) (actualSpatialValueGate_range _ _ _ _ _ _ _)).trans ?_
    refine (add_le_add hh.1 (hh.2.1.trans (mul_le_mul_of_nonneg_left hlog hS.le))).trans_eq ?_
    dsimp[C];norm_num;ring
  have hχ0:|χ z|≤1:=by rw[abs_of_nonneg (actualSpatialChi_range _ _ _ _ _ _ _).1];exact (actualSpatialChi_range _ _ _ _ _ _ _).2
  have hPh:|deriv φ (y 4)-deriv φ (z 4)|≤L*D:=
    (hP (y 4) (z 4)).trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (hcoord 4)) hL)
  rw[Real.norm_eq_abs]
  change |χ y*deriv φ (y 4)-χ z*deriv φ (z 4)|≤_
  rw[show χ y*deriv φ (y 4)-χ z*deriv φ (z 4)=(χ y-χ z)*deriv φ (y 4)+χ z*(deriv φ (y 4)-deriv φ (z 4)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw[abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hχ (hp (y 4)) (abs_nonneg _) (mul_nonneg hC hD))
    (mul_le_mul hχ0 hPh (abs_nonneg _) zero_le_one)).trans_eq (by dsimp[D];ring)

/-- Chain-rule decomposition of a scalar on five actual radial
functions, using a genuine derivative in the finite product space.
The five coefficients are uniformly bounded by the actual operator
norm of the scalar derivative. -/
theorem actualProduct_alpha_chain {F:(Fin 5→ℝ)→ℝ}(hF:ContDiff ℝ ∞ F)
    (ψ:Fin 5→V→ℝ){x:V}(hx:‖x‖=1)
    (hψ:∀j,DifferentiableAt ℝ (radialExtension (ψ j)) x)
    {A:ℝ}(hA:0≤A)(hOp:‖fderiv ℝ F (fun j=>ψ j x)‖≤A):
    ∃c:Fin 5→ℝ,(∀j,|c j|≤A)∧
      gradient (radialExtension (fun y=>F (fun j=>ψ j y))) x=
        ∑j,c j•gradient (radialExtension (ψ j)) x:=by
  let Y(y:V)(j:Fin 5):ℝ:=radialExtension (ψ j) y
  let L:=fderiv ℝ F (Y x)
  let D:=ContinuousLinearMap.pi (fun j=>fderiv ℝ (radialExtension (ψ j)) x)
  let c(j:Fin 5):ℝ:=L (Pi.single j 1)
  have hY:HasFDerivAt Y D x:=hasFDerivAt_pi.mpr fun j=>(hψ j).hasFDerivAt
  have he:Y x=(fun j=>ψ j x):=funext fun j=>radialExtension_eq_on_unit _ hx
  have hD:HasFDerivAt (radialExtension (fun y=>F (fun j=>ψ j y))) (L.comp D) x:=
    ((hF.differentiable (by simp) (Y x)).hasFDerivAt.comp x hY)
  refine ⟨c,?_,?_⟩
  · intro j
    have hb:‖Pi.single (M:=fun _:Fin 5=>ℝ) j 1‖≤1:=(pi_norm_le_iff_of_nonneg (by norm_num:0≤(1:ℝ))).2
      (fun k=>by by_cases h:j=k <;> simp[Pi.single_apply,h])
    rw[←Real.norm_eq_abs]
    exact ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))).trans
      (by rw[mul_one];simpa[L,he] using hOp)
  · have hL:L.comp D=∑j,c j•fderiv ℝ (radialExtension (ψ j)) x:=by
      ext z
      change L (D z)=(∑j,c j•fderiv ℝ (radialExtension (ψ j)) x) z
      calc
        _=L (∑j,(D z j)•Pi.single (M:=fun _:Fin 5=>ℝ) j 1):=congrArg L (pi_eq_sum_univ' (D z))
        _=_:=by
          rw[_root_.map_sum]
          simp only[map_smul,sum_apply,smul_apply,D,ContinuousLinearMap.pi_apply,c,smul_eq_mul]
          apply sum_congr rfl;intro j _;ring
    unfold gradient
    rw[hD.fderiv,hL,_root_.map_sum]
    simp_rw[map_smul]

end YauGap.Hodge
