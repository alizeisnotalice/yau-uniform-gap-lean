module
public import YauGap.Rotation.RootWedgeScaleAssembly

@[expose] public noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace ENNReal BigOperators Topology ContDiff
open YauGap.Geometry YauGap.Harmonic YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V"=>LocalAmbient n
local notation "S"=>sphere (0:V) 1

/-- Actual grouped normal dyadic bound with one common profile list per
radius, physical area and sphere-volume measures, and local improvement δ.
The input weighted projected energy is precisely what the compensated
projected-gradient lemma controls. No global lower bound on δ is imposed. -/
theorem root_wedge_grouped_normal_budget {R J:Type*}[Fintype R][Fintype J]
    [MeasurableSpace R][MeasurableSingletonClass R][MeasurableSpace J][MeasurableSingletonClass J]
    {M:Set V}(hM:Hypersurface M){c:Round n→Bool}(hc:GlobalSides (wall M) c)
    (P:R→Set V)(hP:∀i,MeasurableSet (P i)) (G:R→J→V→ℝ)(hG:∀i j,ContDiff ℝ 1 (G i j))
    (hSupport:∀i j,∀y∈M,y∉P i→G i j y=0)(A:ℝ)(hA:0≤A)
    (hGbd:∀i,∀y∈M,∑ j,(G i j y)^2≤A^2)
    (v:R→V→V)(hv:∀i,Measurable (v i))(hvt:∀i x,‖x‖=1→⟪x,v i x⟫_ℝ=0)
    (r weight δ:R→ℝ)(hr:∀i,0<r i)(hw:∀i,0<weight i)(hδ:∀i,0≤δ i)
    (σ b D:ℝ)(hσ:0≤σ)(hb:0<b)(hD:0≤D)(htπ:∀i,b*r i≤Real.pi/2)
    (k:R→ℝ→ℝ)(hI:∀i,IntegrableOn (fun a=>k i a*(weight i*Real.sin a^n)) (Icc 0 (b*r i)))
    (hDeriv:∀i,∀l∈Ioo 0 (b*r i),|deriv (radialCompactGreen n (weight i) (b*r i) (k i)) l|≤D*edgeWeight n (l/(b*r i))/l^n)
    (hRow:∀i x h,0<h→h≤b*r i→((surfaceMeasure M).restrict (P i)) (ball x h)≤ENNReal.ofReal (δ i*(σ/r i)*h^n))
    (E₀:ℝ≥0∞)
    (hProj:∀j,∑ i,ENNReal.ofReal (δ i)*rootWedgeProjectedEnergy n (rootWedgePhysicalSource M (P i))
      (rootWedgePhysicalOutput (n:=n) univ) (rootWedgeDyadicRadius (b*r i) j)
      (fun y=>rootWedgeNormalExt M c y) (fun x=>v i x)≤E₀):
    (∑ p:R×J,∫⁻ x,ENNReal.ofReal (rootWedgeSquared
      (wedgeActualNormal M c (weight p.1) (b*r p.1) (k p.1) (G p.1 p.2) x) (v p.1 x))∂sphereVolume n)
      ≤12*(ENNReal.ofReal ((D*2^n)^2*A^2*σ*b)*E₀):=by
  classical
  let ν:=rootWedgePhysicalOutput (n:=n) univ
  let μ i:=rootWedgePhysicalSource M (P i)
  let K i:=radialCompactGreen n (weight i) (b*r i) (k i)
  let α (x y:S):=rootWedgePhysicalAngle M c x y
  let N (y:S):=rootWedgeNormalExt M c y
  let Vg i (x:S):=v i x
  let Gs i j (y:S):=G i j y
  let B:=ENNReal.ofReal ((D*2^n)^2*A^2*σ*b)*E₀
  letI:∀i,IsFiniteMeasure (μ i):=fun i=>root_wedge_source_finite hM (hP i)
  letI:IsFiniteMeasure ν:=root_wedge_output_finite _ MeasurableSet.univ
  have hα:Measurable (Function.uncurry α):=by
    unfold α Function.uncurry rootWedgePhysicalAngle wedgeNormalAngle wedgeAngularDirection roundProjection
    have hN:=root_wedge_normalExt_measurable hM hc
    fun_prop
  have hNm:Measurable N:=(root_wedge_normalExt_measurable hM hc).comp measurable_subtypeVal
  have hGsingle(i:R)(j:J)(y:V)(hy:y∈M):|G i j y|≤A:=by
    have h:(G i j y)^2≤∑ m,(G i m y)^2:=Finset.single_le_sum (fun m _=>sq_nonneg (G i m y)) (Finset.mem_univ j)
    exact le_of_pow_le_pow_left₀ two_ne_zero hA (by rw [sq_abs];exact h.trans (hGbd i y hy))
  have hEach (l:ℕ)(i:R):
      (∑ j:J,∫⁻ x:S,ENNReal.ofReal (rootWedgeSquared
        (∫ y:S,(rootWedgeRadialFactor (K i) (b*r i) (rootWedgeDyadicRadius (b*r i) l) α x y*Gs i j y) •
          directSphereTransport (y:V) (x:V) (N y)∂μ i) (Vg i x))∂ν)≤
      ENNReal.ofReal ((D*2^n)^2*A^2*δ i*(σ/r i)*rootWedgeDyadicRadius (b*r i) l)*
        rootWedgeProjectedEnergy n (μ i) ν (rootWedgeDyadicRadius (b*r i) l) N (Vg i):=by
    have hh:0<rootWedgeDyadicRadius (b*r i) l:=by unfold rootWedgeDyadicRadius;positivity [hr i]
    have hle:=root_wedge_dyadicRadius_le (mul_nonneg hb.le (hr i).le) l
    refine root_wedge_normal_factor_profile_scale Finset.univ (μ i) ν (K i) n (mul_pos hb (hr i)) hh hD hA (hδ i)
      (div_nonneg hσ (hr i).le) (hDeriv i) α hα (fun x y=>root_wedge_angle_bound M c x y) (Gs i) ?_ ?_ N (Vg i) hNm
      ((hv i).comp measurable_subtypeVal) (root_wedge_normalExt_ae hM (hP i) hc)
      (fun x=>hvt i x (mem_sphere_zero_iff_norm.mp x.property)) ?_
    · intro j hj; exact (hG i j).continuous.measurable.comp measurable_subtypeVal
    · filter_upwards[root_wedge_source_ae hM (hP i)] with y hy
      exact hGbd i y hy
    · intro x
      rw [root_wedge_source_ball hM (hP i)]
      exact hRow i x _ hh hle
  have hBudget (l:ℕ): (∑ p:R×J,∫⁻ x:S,ENNReal.ofReal (rootWedgeSquared
        (∫ y:S,(rootWedgeRadialFactor (K p.1) (b*r p.1) (rootWedgeDyadicRadius (b*r p.1) l) α x y*Gs p.1 p.2 y) •
          directSphereTransport (y:V) (x:V) (N y)∂μ p.1) (Vg p.1 x))∂ν)≤ENNReal.ofReal ((1/2:ℝ)^l)*B:=by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun i _=>hEach l i).trans ?_
    let C₁:=ENNReal.ofReal ((D*2^n)^2*A^2*σ*b)
    have he (i:R):ENNReal.ofReal ((D*2^n)^2*A^2*δ i*(σ/r i)*rootWedgeDyadicRadius (b*r i) l)=
        ENNReal.ofReal ((1/2:ℝ)^l)*C₁*ENNReal.ofReal (δ i):=by
      rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold rootWedgeDyadicRadius
      field_simp [ne_of_gt (hr i)]
    simp_rw[he,mul_assoc]
    rw [←Finset.mul_sum,←Finset.mul_sum]
    exact mul_le_mul_right (mul_le_mul_right (hProj l) C₁) _
  exact root_wedge_actual_physical_normal_family hM hc (fun p:R×J=>P p.1) (fun p=>hP p.1)
    (fun p=>G p.1 p.2) (fun p=>hG p.1 p.2) (fun p=>hSupport p.1 p.2) A hA (fun p=>hGsingle p.1 p.2)
    (fun p=>v p.1) (fun p=>hv p.1) (fun p=>hvt p.1) (fun p=>weight p.1) (fun p=>b*r p.1)
    (fun p=>hw p.1) (fun p=>mul_pos hb (hr p.1)) (fun p=>htπ p.1) (fun p=>k p.1) (fun p=>hI p.1) D hD
    (fun p=>hDeriv p.1) B hBudget

end YauGap.Rotation
