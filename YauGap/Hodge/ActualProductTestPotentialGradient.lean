module

public import YauGap.Rotation.SurfaceDivergenceContinuity
public import YauGap.Rotation.RootWedgeTangentialPhysical

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap Real
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem actualProduct_regularized_roundGradient {M:Set V}(hM:Hypersurface M)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ}(hG:ContDiff ℝ 1 G)(j:ℕ)(x:V):
    Integrable (fun y=>(G y*deriv (surfaceRegularizedAngle n weight t k j) ⟪x,y⟫_ℝ) •
      sphereTangentProjection x y) (surfaceMeasure M) ∧
    roundGradient (surfaceRegularizedPotential M weight t k G j) x=
      ∫ y,(G y*deriv (surfaceRegularizedAngle n weight t k j) ⟪x,y⟫_ℝ) • sphereTangentProjection x y
        ∂surfaceMeasure M:=by
  let F (z y:V):ℝ:=G y*surfaceRegularizedAngle n weight t k j ⟪z,y⟫_ℝ
  let μ:=surfaceMeasure M
  letI:IsFiniteMeasure μ:=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hφ:=surfaceRegularizedAngle_C1 (n:=n) hw ht htπ hI j
  have hF:ContDiff ℝ 1 F.uncurry:=
    (hG.comp contDiff_snd).mul (hφ.comp (contDiff_fst.inner ℝ contDiff_snd))
  have hFin:(μHE[n]:Measure V) M≠⊤:=by
    simpa [μ,surfaceMeasure] using measure_ne_top μ univ
  have hD:=hasFDerivAt_integral_of_contDiffOn (μ:=(μHE[n]:Measure V)) (f:=F) (x₀:=x)
    (ball_mem_nhds x zero_lt_one) hM.1 hFin (Subset.rfl : M⊆M)
    (hF.contDiffOn : ContDiffOn ℝ 1 F.uncurry (ball x 1 ×ˢ M))
  have hD':HasFDerivAt (surfaceRegularizedPotential M weight t k G j)
      (∫ y,fderiv ℝ (fun z=>F z y) x∂μ) x:=hD
  have hC0:=(hF.contDiffOn : ContDiffOn ℝ 1 F.uncurry (ball x 1 ×ˢ M)).fderiv_left (n:=0) isOpen_ball
  have hC:ContinuousOn (fun y=>fderiv ℝ (fun z=>F z y) x) M:=
    hC0.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy=>⟨mem_ball_self zero_lt_one,hy⟩)
  have hDI:Integrable (fun y=>fderiv ℝ (fun z=>F z y) x) μ:=by
    have hh:=hC.integrableOn_compact (μ:=μ) hM.1
    simpa only [μ,IntegrableOn,surfaceMeasure,Measure.restrict_restrict hM.1.measurableSet,inter_self] using hh
  let L:=(sphereTangentProjection x).comp
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL (g:V→ℝ):roundGradient g x=L (fderiv ℝ g x):=by
    change roundProjection x (gradient g x)=sphereTangentProjection x (gradient g x)
    rw[sphereTangentProjection_apply,roundProjection,real_inner_comm x _]
  have hpoint(y:V):L (fderiv ℝ (fun z=>F z y) x)=
      (G y*deriv (surfaceRegularizedAngle n weight t k j) ⟪x,y⟫_ℝ) • sphereTangentProjection x y:=by
    have he:=((hφ.differentiable_one _).hasDerivAt.comp_hasFDerivAt x (innerSL ℝ y).hasFDerivAt).const_mul (G y)
    have hEq:(fun z=>F z y)=fun z=>G y*(surfaceRegularizedAngle n weight t k j ∘ (innerSL ℝ y)) z:=by
      funext z
      change G y*surfaceRegularizedAngle n weight t k j ⟪z,y⟫_ℝ=G y*surfaceRegularizedAngle n weight t k j ⟪y,z⟫_ℝ
      rw [real_inner_comm y z]
    rw [hEq,he.fderiv]
    have hR:∀ a:ℝ,L (a • innerSL ℝ y)=a • sphereTangentProjection x y:=by
      intro a
      rw [map_smul]
      congr 1
      change sphereTangentProjection x ((InnerProductSpace.toDual ℝ V).symm (innerSL ℝ y))=sphereTangentProjection x y
      congr 1
      apply ext_inner_right ℝ
      intro w
      rw [InnerProductSpace.toDual_symm_apply,innerSL_apply_apply]
    change L ((G y) • ((deriv (surfaceRegularizedAngle n weight t k j) ⟪y,x⟫_ℝ) • innerSL ℝ y))=_
    rw [smul_smul,hR,real_inner_comm y x]
  refine ⟨(L.integrable_comp hDI).congr (ae_of_all _ hpoint),?_⟩
  rw [hL,hD'.fderiv,←L.integral_comp_comm hDI]
  exact integral_congr_ae (ae_of_all _ hpoint)

theorem actualProduct_projection_chord {x y:V} (hx:‖x‖=1) (hy:‖y‖=1):
    ‖sphereTangentProjection x y‖≤dist x y:=by
  rw[sphereTangentProjection_apply]
  have hs:‖y-⟪x,y⟫_ℝ•x‖^2=1-⟪x,y⟫_ℝ^2:=by
    rw[norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hy,hx,mul_one,sq_abs,
      real_inner_smul_right,real_inner_comm y x]
    ring
  have hd:dist x y^2=2*(1-⟪x,y⟫_ℝ):=by rw[dist_eq_norm,norm_sub_sq_real,hx,hy];ring
  apply (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp
  rw[hs,hd]
  nlinarith only[sq_nonneg (1-⟪x,y⟫_ℝ)]

theorem actualProduct_regularized_kernel_bound (hn:2≤n)
    {weight t D E₀ B:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hE:0≤E₀)(hB:0≤B)(hDer:∀s,|deriv Real.smoothTransition s|≤B)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E₀/l^n)
    {x y:V}(hx:‖x‖=1)(hy:‖y‖=1)(hne:x≠y)(j:ℕ):
    ‖deriv (surfaceRegularizedAngle n weight t k j) ⟪x,y⟫_ℝ • sphereTangentProjection x y‖≤
      (4*B*D+E₀)*(rootWedgeMetricTruncated n t x y).toReal:=by
  let s:=⟪x,y⟫_ℝ
  let l:=Real.arccos s
  let J:=surfaceKernelCutoff j
  let K:=wedgeAngleScalar n weight t k
  have hs:s<1:=wedge_inner_lt_one_of_off hx hy hne
  have hl:0<l:=Real.arccos_pos.mpr hs
  have hd:0<dist x y:=dist_pos.mpr hne
  have hDerK:=((wedgeAngleScalar_C1 (n:=n) hw ht htπ hI).contDiffAt (Iio_mem_nhds hs)).differentiableAt_one
  have hDerJ:DifferentiableAt ℝ J s:=(surfaceKernelCutoff_smooth j).differentiable (by simp) s
  have he:deriv (surfaceRegularizedAngle n weight t k j) s=deriv J s*K s+J s*deriv K s:=by
    unfold surfaceRegularizedAngle
    rw[deriv_fun_mul hDerJ hDerK]
  have hJabs:|J s|≤1:=by rw[abs_of_nonneg (surfaceKernelCutoff_bounds _ _).1];exact (surfaceKernelCutoff_bounds _ _).2
  have hA:|deriv J s| *dist x y^2≤4*B:=surfaceKernelCutoff_chord_bound hx hy B hB hDer j
  have hP:‖sphereTangentProjection x y‖≤dist x y:=actualProduct_projection_chord hx hy
  by_cases hlt:l<t
  · have hpos:0<s:=by
      have hh:l<π/2:=hlt.trans_le htπ
      by_contra! h
      have hk:π/2≤l:=by rw[←arccos_zero];exact arccos_le_arccos h
      linarith
    have hlo:-1<s:=by linarith
    have hdist:dist x y≤l:=by
      let X:sphere (0:V) 1:=⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
      let Y:sphere (0:V) 1:=⟨y,mem_sphere_zero_iff_norm.mpr hy⟩
      have h:=root_wedge_chord_le_angle Y X
      change dist y x≤l at h
      rwa[dist_comm] at h
    have hKle:|K s|≤D/(dist x y)^(n-1):=by
      refine (hK l ⟨hl,hlt⟩).trans ?_
      rw[root_wedge_value_rpow_to_nat (n:=n) (by omega) hl,←mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_left hD (pow_pos hd _) (pow_le_pow_left₀ hd.le hdist _)
    have hKdle:|deriv (radialCompactGreen n weight t k) l|≤E₀/(dist x y)^n:=
      (hKd l ⟨hl,hlt⟩).trans (div_le_div_of_nonneg_left hE (pow_pos hd _) (pow_le_pow_left₀ hd.le hdist _))
    have hCoe:|deriv K s| *‖sphereTangentProjection x y‖=|deriv (radialCompactGreen n weight t k) l|:=by
      have h:=wedge_angular_gradient_formula (x:=y) (y:=x) (K:=radialCompactGreen n weight t k)
        (by rw[real_inner_comm x y];exact hlo) (by rw[real_inner_comm x y];exact hs)
        (by rw[real_inner_comm x y];exact wedge_radialDerivative_positive hw ht htπ hI hl)
      have hh:roundGradient (fun z:V=>radialCompactGreen n weight t k (Real.arccos ⟪y,z⟫_ℝ)) x=
        deriv K s • sphereTangentProjection x y:=by
        have hdK0:HasDerivAt K (deriv K s) ((innerSL ℝ y) x):=by
          rw[innerSL_apply_apply,real_inner_comm x y]
          exact hDerK.hasDerivAt
        have hdK:=hdK0.comp_hasFDerivAt x (innerSL ℝ y).hasFDerivAt
        have hD':HasFDerivAt (fun z:V=>radialCompactGreen n weight t k (Real.arccos ⟪y,z⟫_ℝ))
            (deriv K s • innerSL ℝ y) x:=by
          change HasFDerivAt (K ∘ innerSL ℝ y) _ x
          simpa only[innerSL_apply_apply,real_inner_comm y x] using hdK
        unfold roundGradient gradient
        rw[hD'.fderiv,map_smul,show (InnerProductSpace.toDual ℝ V).symm (innerSL ℝ y)=y by
          apply ext_inner_right ℝ
          intro w
          rw[InnerProductSpace.toDual_symm_apply,innerSL_apply_apply]]
        rw[roundProjection,real_inner_smul_left,sphereTangentProjection_apply,smul_sub,smul_smul,real_inner_comm y x]
      rw[hh,real_inner_comm x y] at h
      have hnrm:=congrArg norm h
      rw[norm_smul,norm_smul,wedge_direction_norm hx hy hlo hs,mul_one,Real.norm_eq_abs,Real.norm_eq_abs] at hnrm
      exact hnrm
    change ‖deriv (surfaceRegularizedAngle n weight t k j) s • sphereTangentProjection x y‖≤_
    rw[he,add_smul,rootWedgeMetricTruncated,if_pos ⟨hd,hdist.trans_lt hlt⟩,ENNReal.toReal_ofReal (by positivity)]
    refine (norm_add_le _ _).trans ?_
    rw[norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,show |J s| * |deriv K s| * ‖sphereTangentProjection x y‖=|J s| *(|deriv K s| *‖sphereTangentProjection x y‖) by ring,hCoe]
    have hFirst:|deriv J s| *|K s| *‖sphereTangentProjection x y‖≤4*B*D/(dist x y)^n:=by
      calc
        _≤|deriv J s| *|K s| *dist x y:=mul_le_mul_of_nonneg_left hP (by positivity)
        _≤|deriv J s| *(D/(dist x y)^(n-1))*dist x y:=mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hKle (abs_nonneg _)) hd.le
        _= (|deriv J s| *dist x y^2)*D/(dist x y)^n:=by
          rw[show (dist x y)^n=(dist x y)^(n-1)*dist x y by rw[←pow_succ,Nat.sub_add_cancel (by omega:1≤n)]]
          field_simp [hd.ne'] <;> ring
        _≤_:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA hD) (by positivity)
    have hSecond:|J s| *|deriv (radialCompactGreen n weight t k) l|≤E₀/(dist x y)^n:=
      (mul_le_mul_of_nonneg_right hJabs (abs_nonneg _)).trans (by rw[one_mul];exact hKdle)
    exact (add_le_add hFirst hSecond).trans_eq (by ring)
  · have hK0:K s=0:=radialCompactGreen_outer n weight t k (le_of_not_gt hlt)
    have hD0:deriv K s=0:=by
      by_cases hpos:-1<s
      · have hdK:HasDerivAt K _ s:=(wedge_radialDerivative_positive hw ht htπ hI hl).comp s
          (Real.hasDerivAt_arccos (ne_of_gt hpos) (ne_of_lt hs))
        have h0:=wedge_radialGreen_derivative_outer n hw ht htπ hI (le_of_not_gt hlt)
        simpa[h0] using hdK.deriv
      · have he:K=ᶠ[𝓝 s] fun _=>0:=by
          filter_upwards[Iio_mem_nhds (show s<0 by linarith)] with z hz
          have hh:π/2≤Real.arccos z:=by rw[←arccos_zero];exact arccos_le_arccos hz.le
          exact radialCompactGreen_outer n weight t k (htπ.trans hh)
        rw[he.deriv_eq,deriv_const]
    change ‖deriv (surfaceRegularizedAngle n weight t k j) s • sphereTangentProjection x y‖≤_
    rw[he,hK0,hD0,mul_zero,mul_zero,add_zero,zero_smul,norm_zero]
    positivity

end YauGap.Hodge
