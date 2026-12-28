module
public import YauGap.Rotation.ProjectedGradientRegularSelectedPatchOverlap
public import YauGap.Rotation.ProjectedGradientRegularCompensatedAlgebra

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric Finset
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization YauGap.Sampling YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "Sph" => RoundSphere n
variable {Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs}{hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}{T:ActualSpatialContactFamily G a C Lc ε}
variable {ρ τ C₁:ℝ}
set_option maxHeartbeats 4000000

theorem projectedRegular_actual_field_patch_gradient {i:ℕ}{hi:G.N ≤ i}
    (F:ActualProductWedgePatches T i hi ρ τ C₁)(j:ℤ)(hj:j∈T.F.I i)(x:V)(hx:x∈F.centers j)
    (l:Fin 5)(hl:l≠3)(y:V)(hy:y∈closedBall x (3*ρ*T.F.r i j)∩(unitSphere n\(P.filtered hn).M i)):
    ‖gradient (radialExtension (actualRegularField G i hi l).A.value) y‖≤C₁/T.F.r i j:=by
  let Q:=P.filtered hn
  let D:=actualRegularField G i hi l
  have hReg:y∈region (Q.M i) (Q.c i) false∪region (Q.M i) (Q.c i) true:=by
    rw [region_union]
    exact ⟨mem_sphere_zero_iff_norm.mpr hy.2.1,hy.2.2⟩
  obtain ⟨s,hs⟩:∃s,y∈region (Q.M i) (Q.c i) s:=by rcases hReg with h|h;exact ⟨false,h⟩;exact ⟨true,h⟩
  have hEq:=projectedRegular_radialGradient_region (Q.hM i) (Q.hc i) D.A.smooth D.A.value
    (fun _ _=>rfl) s hs
  change gradient (radialExtension D.A.value) y=radialTangentField (gradient (D.A.chambers s)) y at hEq
  have hGrad:=F.gradient j hj x hx s y hs hy.1
  rw [hEq]
  have he:radialTangentField (gradient (D.A.chambers s)) y=roundGradient (D.A.chambers s) y:=by
    unfold radialTangentField roundGradient
    rw [radialRetraction_eq_self_of_norm_eq_one hy.2.1]
  rw [he]
  apply (le_div_iff₀ (T.F.scale i j hj).1).mpr
  rw [mul_comm]
  fin_cases l
  · exact hGrad.2.1
  · exact hGrad.2.2.1
  · exact hGrad.2.2.2
  · exact False.elim (hl rfl)
  · exact hGrad.1

/-- One actual selected patch. Multiplying by its own density factor
before summation is necessary for H. All coefficients survive the
raw angular and area normalization exactly. -/
theorem projectedRegular_selected_patch_point (hρ:0<ρ)(hC₁:0<C₁)(hLc:0<Lc){W:ℝ}(hW:0<W):
    ∃ C₀ D₀:ℝ,0<C₀∧0<D₀∧∀(i:ℕ)(hi:G.N ≤ i)(F:ActualProductWedgePatches T i hi ρ τ C₁)
      (j:ℤ)(hj:j∈T.F.I i)(x:V)(hx:x∈F.centers j)(l:Fin 5)(hl:l≠3)(A:ℝ),
      let Q:=P.filtered hn
      let D:=actualRegularField G i hi l
      let r:=T.F.r i j
      let d:=Q.κ i
      let σ:=Q.σ i
      let Δ:=F.density j x
      let K₀:ℝ:=2^n*C₁
      let B₀:=C₁*W
      let Src:=actualProductWedgePatchSource T ρ i j x
      let U:=closedBall x (3*ρ*r)
      (∀y∈U∩Q.M i,Δ*|D.rawCharge.value y|≤C₁*W*(d/σ))→
      ∀ {t J:ℝ},0<t→12*t≤1→t≤r→12*t≤ρ*r→0≤J→
      (projectedRegular_weightedPair ((surfaceMeasure (Q.M i)).restrict U)
        ((surfaceMeasure (Q.M i)).restrict Src) n (projectedRegularBorelAngle (Q.M i) (Q.c i)) (10*t)≤ENNReal.ofReal J)→
      (projectedRegular_normalPair ((surfaceMeasure (Q.M i)).restrict U)
        ((surfaceMeasure (Q.M i)).restrict Src) n (projectedRegularBorelAngle (Q.M i) (Q.c i)) (12*t)≤ENNReal.ofReal J)→
      ENNReal.ofReal d*ENNReal.ofReal Δ*rootWedgeProjectedEnergy n
        (rootWedgePhysicalSource (Q.M i) Src) (rootWedgePhysicalOutput (n:=n) univ) t
        (fun y:Sph=>rootWedgeNormalExt (Q.M i) (Q.c i) y) (fun y:Sph=>actualProductWedgePatchVector T ρ A i hi j x l y)≤
        ENNReal.ofReal C₀*(ENNReal.ofReal C₁*(∫⁻y in Src,ENNReal.ofReal (‖surfaceGradient (Q.M i) D.a.value y‖^2)∂Q.area i)+
          ENNReal.ofReal (((D₀*C₁)^2+480*K₀^2*B₀^2)*C₁)*((Q.area i).restrict Src) univ+
          ENNReal.ofReal (2*K₀*C₁^2*σ)*(∫⁻y in U,ENNReal.ofReal (D.A.hessianEnergyDensity y)∂sphereVolume n)+
          ENNReal.ofReal (4*K₀*B₀^2*d^2/σ)*ENNReal.ofReal J) :=by
  obtain ⟨C₀,D₀,hC₀,hD₀,hLocal⟩:=projectedRegular_actual_chamber_patch n (by omega)
  refine ⟨C₀,D₀,hC₀,hD₀,?_⟩
  intro i hi F j hj x hx l hl A
  dsimp only
  intro hCharge t J ht ht1 htr htρ hJ hJ₁ hJ₂
  let Q:=P.filtered hn
  let D:=actualRegularField G i hi l
  let r:=T.F.r i j
  let d:=Q.κ i
  let σ:=Q.σ i
  let Δ:=F.density j x
  let K₀:ℝ:=2^n*C₁
  let B₀:=C₁*W
  let Src:=actualProductWedgePatchSource T ρ i j x
  let U:=closedBall x (3*ρ*r)
  let μ:=surfaceMeasure (Q.M i)
  let G₀:=∫⁻y in Src,ENNReal.ofReal (‖surfaceGradient (Q.M i) D.a.value y‖^2)∂μ
  let H₀:=∫⁻y in U,ENNReal.ofReal (D.A.hessianEnergyDensity y)∂sphereVolume n
  let m:ℝ:=(μ.restrict Src).real univ
  let E:=rootWedgeProjectedEnergy n (rootWedgePhysicalSource (Q.M i) Src) (rootWedgePhysicalOutput (n:=n) univ) t
    (fun y:Sph=>rootWedgeNormalExt (Q.M i) (Q.c i) y) (fun y:Sph=>actualProductWedgePatchVector T ρ A i hi j x l y)
  have hd:0<d:=P.hκ i
  have hσ:0<σ:=P.hσ i
  have hr:0<r:=(T.F.scale i j hj).1
  have hΔ:=F.density_range j hj x hx
  change 0≤Δ∧Δ≤C₁ at hΔ
  have hK₀:0≤K₀:=by dsimp[K₀];positivity
  have hB₀:0≤B₀:=by dsimp[B₀];positivity
  by_cases hΔ0:Δ=0
  · change ENNReal.ofReal d*ENNReal.ofReal Δ*E≤_
    rw [hΔ0,ENNReal.ofReal_zero,mul_zero,zero_mul]
    exact zero_le
  have hΔp:0<Δ:=lt_of_le_of_ne hΔ.1 (Ne.symm hΔ0)
  let κ:=Δ*(K₀*σ/d/r)
  let b:=B₀*d/(σ*Δ)
  have hκ:0≤κ:=by dsimp[κ];positivity
  have hb:0≤b:=by dsimp[b];positivity
  have hS:MeasurableSet Src:=((measurableSet_eq_fun (T.F.chi_measurable i j hLc) measurable_const).compl).inter measurableSet_closedBall
  have hU:MeasurableSet U:=measurableSet_closedBall
  have hV:∀y:V,‖y‖=1→actualProductWedgePatchVector T ρ A i hi j x l y=gradient (radialExtension D.A.value) y∨
      actualProductWedgePatchVector T ρ A i hi j x l y=0:=by
    intro y hy
    unfold actualProductWedgePatchVector
    by_cases h:y∈ball x (ρ*r)
    · rw [indicator_of_mem h]
      rw [actualRegularField_value_eq T i hi j l hl]
      exact (actualProduct_alpha_vector_properties T A i hi j l).2.2.2 y hy
    · right;exact indicator_of_notMem h _
  have hContain:∀y∈Src,ball y (12*t)⊆U:=by
    intro y hy z hz
    have hY:dist y x≤2*ρ*r:=hy.2
    have hZ:dist z y<12*t:=mem_ball.mp hz
    exact mem_closedBall.mpr ((dist_triangle z y x).trans (by linarith))
  have hGrad:∀y∈U∩(unitSphere n\Q.M i),‖gradient (radialExtension D.A.value) y‖≤C₁/r:=
    fun y hy=>projectedRegular_actual_field_patch_gradient F j hj x hx l hl y hy
  have hB:∀y∈U∩Q.M i,|D.rawCharge.value y|≤b:=by
    intro y hy
    apply (le_div_iff₀ (mul_pos hσ hΔp)).mpr
    have h:=hCharge y hy
    change Δ*|D.rawCharge.value y|≤B₀*(d/σ) at h
    have hh:=mul_le_mul_of_nonneg_left h hσ.le
    rwa [show σ*(B₀*(d/σ))=B₀*d by field_simp [hσ.ne'] <;> ring,
      show σ*(Δ*|D.rawCharge.value y|)=|D.rawCharge.value y| * (σ*Δ) by ring] at hh
  have hGrow(y:V)(s:ℝ)(hs:0<s)(hsT:s≤12*t): (μ.restrict U) (ball y s)≤ENNReal.ofReal (κ*s^n)∧
      (μ.restrict Src) (ball y s)≤ENNReal.ofReal (κ*s^n):=
    projectedRegular_selected_patch_rows F hρ hC₁.le hLc j hj x hx y s hs (hsT.trans htρ)
  haveI:IsFiniteMeasure μ:=surfaceMeasure_finite (Q.hM i).1 (Q.hM i).2.2.2.1
  haveI:IsFiniteMeasure (μ.restrict Src):=inferInstance
  have hE:=hLocal (Q.hM i) (Q.hc i) D.a.smooth D.rawCharge.smooth D.A D.rawPair Src U hS hU
    (actualProductWedgePatchVector T ρ A i hi j x l) hV ht ht1 (div_nonneg hC₁.le hr.le) hκ hκ hb hJ
    hContain hGrad hB (fun y s hs hst=>(hGrow y s hs hst).1) (fun y s hs hst=>(hGrow y s hs hst).2) hJ₁ hJ₂
  have hm:0≤m:=measureReal_nonneg
  have hmEq:ENNReal.ofReal m=(μ.restrict Src) univ:=ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hE':E≤ENNReal.ofReal C₀*(G₀+ENNReal.ofReal ((D₀*t*(C₁/r))^2)*ENNReal.ofReal m+
      ENNReal.ofReal (κ*2*t)*H₀+ENNReal.ofReal (κ*2*t*(2*b^2*(J+120*κ*t*m)))):=by
    rw [hmEq]
    exact hE
  have h:=projectedRegular_compensated_algebra E G₀ H₀ hd hσ hr ht htr hΔp hΔ.2 hK₀ hB₀ hC₁.le hC₀.le hD₀.le hm hJ hE'
  have hG:ENNReal.ofReal d*G₀=(∫⁻y in Src,ENNReal.ofReal (‖surfaceGradient (Q.M i) D.a.value y‖^2)∂Q.area i):=by
    change ENNReal.ofReal d*G₀=∫⁻y,ENNReal.ofReal (‖surfaceGradient (Q.M i) D.a.value y‖^2)∂(ENNReal.ofReal d•μ).restrict Src
    rw [Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul]
  have hMass:ENNReal.ofReal (d*m)=((Q.area i).restrict Src) univ:=by
    change ENNReal.ofReal (d*m)=((ENNReal.ofReal d•μ).restrict Src) univ
    rw [ENNReal.ofReal_mul hd.le,hmEq,Measure.restrict_smul,Measure.smul_apply,smul_eq_mul]
  rw [hG,hMass] at h
  exact h

end YauGap.Rotation
