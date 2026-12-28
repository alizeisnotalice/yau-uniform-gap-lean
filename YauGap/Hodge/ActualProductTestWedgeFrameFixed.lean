module
public import YauGap.Hodge.ActualProductTestWedgeGlobalNormal
public import YauGap.Limit.ActualSamplingFrameBasic

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit YauGap.Normalization
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal Classical
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
variable {Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs}{hn:2≤n}
variable (T:ActualSelectedSamplingFrame P hn)
variable {μ:Measure (orthogonalStabilizer (0:LocalAmbient n))}{a:RoundSphere n}{ν:Measure (orthogonalStabilizer (a:LocalAmbient n))}{w:LocalAmbient n}
variable (D:ActualSelectedSamplingKernelData T μ ν w)

theorem actualProduct_compact_potential_measurable {M:Set V}(hM:Hypersurface M)
    (weight t:ℝ)(k:ℝ→ℝ)(G:V→ℝ)(hG:Measurable G)
    (hK:Measurable (radialCompactGreen n weight t k)):
    Measurable (wedgeActualPotential M weight t k G):=by
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have H:Measurable (fun p:V×V=>G p.2*wedgeActualGreen weight t k p.2 p.1):=
    (hG.comp measurable_snd).mul (hK.comp (Real.continuous_arccos.measurable.comp (measurable_snd.inner measurable_fst)))
  exact H.stronglyMeasurable.integral_prod_right'.measurable

theorem actualProduct_round_gradient_measurable (U:V→ℝ):Measurable (roundGradient U):=by
  have hG:=gradient_measurable_projDist U
  unfold roundGradient roundProjection
  fun_prop

/-- Actual alpha energy from genuine selected source cost, physical
row and normal wedge bounds at a fixed surface. All tangential and
undifferentiated volume terms and the two physical normalizations are
derived here. -/
theorem actualProduct_frame_alpha_fixed
    (b:ℝ)(hb:0<b)(hbb:b≤D.b₀)(J:Finset ℝ)(φ:ℝ→ℝ→ℝ)
    (hφ:∀m∈J,ContDiff ℝ ∞ (φ m)∧HasCompactSupport (φ m)∧∀u,0≤φ m u)
    (hSq:∀u,∑m∈J,φ m u^2≤1)
    (i:ℕ)(hi:T.G.N ≤ i)
    {A E C₂ Cvol Wg Wn:ℝ}(hA:0≤A)(hE:0≤E)(hC₂:0≤C₂)(hV:0≤Cvol)(hWg:0≤Wg)(hWn:0≤Wn)
    (hOp:∀j:ℤ,∀m∈J,∀z,‖fderiv ℝ (actualProductAlphaOuter T.K T.δ j (φ m)) z‖≤E)
    (hAct:∀j∈T.F.I i,∀ᵐ x∂sphereVolume n,T.F.chi i j x≠0→
      x∈actualProductAlphaOutput (projectorVariable_frameContact T) A i hi j)
    (hRow:∀j∈T.F.I i,∀z:V,∀h:ℝ,0<h→h≤b*T.F.r i j→
      let Q:=P.filtered (show 0<n by omega)
      ((surfaceMeasure (Q.M i)).restrict (support (T.F.chi i j))) (ball z h)
       ≤ENNReal.ofReal ((C₂*Q.σ i/Q.κ i/T.F.r i j)*h^n))
    (hCol:∀z:V,∀h:ℝ,0<h→sphereVolume n (ball z h)≤ENNReal.ofReal (Cvol*h^(n+1)))
    (hCost:
      let F:=D.family b hb hbb J φ hφ hSq
      (∀p:F.Index i,Integrable (fun y=>(|F.charge i p y|+‖intrinsicTraceGradient (F.Q.M i) (F.charge i p) y‖)^2) (F.Q.area i))∧
      (∑p:F.Index i,∫y,(|F.charge i p y|+‖intrinsicTraceGradient (F.Q.M i) (F.charge i p) y‖)^2∂F.Q.area i)≤Wg)
    (hNorm:∀l:Fin 5,
      let F:=D.family b hb hbb J φ hφ hSq
      (∑p:F.Index i,∫⁻x,ENNReal.ofReal (rootWedgeSquared
        (wedgeActualNormal (F.Q.M i) (F.Q.c i) (sphericalRadialAreaRatio V n) (b*T.F.r i p.1)
          (shortHaarKernel μ ν w (b*T.F.r i p.1)) (F.charge i p) x)
        (actualProductAlphaVector (projectorVariable_frameContact T) A i hi p.1 l x))∂sphereVolume n)
        ≤ENNReal.ofReal (Wn*F.Q.σ i/(F.Q.κ i)^2)):
    let F:=D.family b hb hbb J φ hφ hSq
    let N:ℝ:=4*(J.card:ℝ)
    let W:ℝ:=(roundVolume n).real univ
    let DN:ℝ:=12*((3*(n:ℝ)+7)*D.C)^2*((2:ℝ)^(n-1))^2
    let DV:ℝ:=12*D.C^2*((2:ℝ)^(n-1))^2
    (P.σ i*(∫x,‖actualProductForm (F.coefficient i) (F.volumeFactor i) x‖^2∂sphereVolume n)
      ≤N*(5*E*A)^2*(DV*C₂*Cvol*b^3*Wg)/W^2)∧
    (P.σ i*(∫x,actualProductExteriorEnergy (F.coefficient i) (F.volumeFactor i) x∂sphereVolume n)
      ≤N*5*E^2*(5*(2*Wn+2*A^2*DN*C₂*Cvol*b^3*Wg))/W^2):=by
  intro F N W DN DV
  let Q:=F.Q
  let X:=F.Index i
  let S₀:=projectorVariable_frameContact T
  let r(p:X):ℝ:=T.F.r i p.1
  let weight0:ℝ:=sphericalRadialAreaRatio V n
  let k(p:X):ℝ→ℝ:=shortHaarKernel μ ν w (b*r p)
  let g:=F.charge i
  let U(p:X):V→ℝ:=wedgeActualPotential (Q.M i) weight0 (b*r p) (k p) (g p)
  let u(p:X):V→V:=roundGradient (U p)
  let v(p:X)(l:Fin 5):V→V:=actualProductAlphaVector S₀ A i hi p.1 l
  let Src(p:X):Set V:=support (T.F.chi i p.1)
  let Out(p:X):Set V:=actualProductAlphaOutput S₀ A i hi p.1
  have hκ:0<Q.κ i:=P.hκ i
  have hσ:0<Q.σ i:=P.hσ i
  have hW:0<W:=roundVolume_mass_pos n
  have hweight0:0<weight0:=sphericalRadialAreaRatio_pos n
  have hDC:0≤D.C:=D.Cpos.le
  have hr(p:X):0<r p:=(T.F.scale i p.1 p.1.property).1
  have htπ(p:X):b*r p≤Real.pi/2:=(F.kernel i p.1 p.1.property).t_pi
  have hI(p:X):IntegrableOn (fun l=>k p l*(weight0*Real.sin l^n)) (Icc 0 (b*r p)):=(F.kernel i p.1 p.1.property).radial_integrable
  have hK(p:X)(l:ℝ)(hl:l∈Ioo 0 (b*r p)):|radialCompactGreen n weight0 (b*r p) (k p) l|≤D.C*l^(1-(n:ℝ)):=
    (F.kernel i p.1 p.1.property).size l hl
  choose Kg hg using fun p:X=>F.charge_lipschitz i p
  choose g' hg' he using fun p:X=>(hg p).extend_real
  have heM(p:X):EqOn (g p) (g' p) (Q.M i):=fun y hy=>he p ((Q.hM i).2.2.1 y hy)
  let Sdata(p:X):ActualProductScalarData (Q.M i) (g' p):=
    Classical.choice (actualProduct_scalar_data_sphere (Q.hM i) (Q.hc i) (g' p) (hg' p).lipschitzOnWith)
  have hSupp(p:X)(y:V)(hy:y∈Q.M i)(hnot:y∉Src p):g' p y=0∧intrinsicTraceGradient (Q.M i) (g' p) y=0:=by
    have h0:g p y=0:=by
      change T.F.chi i p.1 y*φ p.2 (Q.f i y)=0
      rw[notMem_support.mp hnot,zero_mul]
    refine ⟨(heM p hy).symm.trans h0,?_⟩
    rw[←intrinsicTraceGradient_congr_on (Q.hM i) (heM p)]
    exact actualSpatial_intrinsic_zero (Q.hM i) (fun x=>(F.charge_range i p x).1) h0
  have hEqPot(p:X):U p=wedgeActualPotential (Q.M i) weight0 (b*r p) (k p) (g' p):=
    (actualProduct_wedge_charge_eq_on (Q.hM i) (c:=Q.c i) (heM p) weight0 (b*r p) (k p)).1
  have hEqNormal(p:X):wedgeActualNormal (Q.M i) (Q.c i) weight0 (b*r p) (k p) (g p)=
      wedgeActualNormal (Q.M i) (Q.c i) weight0 (b*r p) (k p) (g' p):=
    (actualProduct_wedge_charge_eq_on (Q.hM i) (c:=Q.c i) (heM p) weight0 (b*r p) (k p)).2.1
  have hMu:∀ᵐ x∂Q.area i,x∈Q.M i:=Measure.ae_smul_measure (ae_restrict_mem (μ:=μHE[n]) (Q.hM i).1.measurableSet) _
  have hCostEq(p:X):(fun y=>(|g p y|+‖intrinsicTraceGradient (Q.M i) (g p) y‖)^2)=ᵐ[Q.area i]
      (fun y=>(|g' p y|+‖intrinsicTraceGradient (Q.M i) (g' p) y‖)^2):=by
    filter_upwards[hMu] with y hy
    rw[heM p hy,intrinsicTraceGradient_congr_on (Q.hM i) (heM p)]
  have hInt(p:X):Integrable (fun y=>(|g' p y|+‖intrinsicTraceGradient (Q.M i) (g' p) y‖)^2) (Q.area i):=
    (hCost.1 p).congr (hCostEq p)
  have hSum:∑p:X,∫y,(|g' p y|+‖intrinsicTraceGradient (Q.M i) (g' p) y‖)^2∂Q.area i≤Wg:=
    (le_of_eq (sum_congr rfl fun p _=>integral_congr_ae (hCostEq p).symm)).trans hCost.2
  obtain ⟨hRaw,hRawG⟩:=actualProduct_charge_raw_twice (Q.M i) Src g' hκ hWg hInt hSum
  have hN(l:Fin 5):∑p:X,∫⁻x,ENNReal.ofReal (rootWedgeSquared (wedgeActualNormal (Q.M i) (Q.c i) weight0 (b*r p) (k p) (g' p) x) (v p l x))∂sphereVolume n≤ENNReal.ofReal (Wn*Q.σ i/(Q.κ i)^2):=by
    simp_rw[←hEqNormal]
    exact hNorm l
  let σ':ℝ:=C₂*Q.σ i/Q.κ i
  have hσ':0≤σ':=by dsimp[σ'];positivity
  have hP(p:X):MeasurableSet (Src p):=((measurableSet_eq_fun (T.F.chi_measurable i p.1 T.Lcpos) measurable_const)).compl
  have hQ(p:X):MeasurableSet (Out p):=actualProduct_alpha_output_measurable S₀ T.Lcpos A i hi p.1
  have hFull(l:Fin 5):=(actualProduct_wedge_lip_full_family (univ:Finset X) (Q.hM i) hn (Q.hc i)
      r (fun _=>weight0) (fun p _=>hr p) (fun _ _=>hweight0) σ' b Cvol D.C A hσ' hb hV hDC hA
      (fun p _=>htπ p) k (fun p _=>hI p) (fun p _=>hK p)
      g' (fun p _=>(hg' p).continuous) (fun p _=>Sdata p) Src Out (fun p _=>hP p) (fun p _=>hQ p)
      (fun p _=>hSupp p) (fun p=>v p l)
      (fun p _=>(actualProduct_alpha_vector_properties S₀ A i hi p.1 l).1)
      (fun p _=>(actualProduct_alpha_vector_properties S₀ A i hi p.1 l).2.1)
      (fun p _ z h hh hle=>hRow p.1 p.1.property z h hh hle)
      (fun _ _ z h hh _=>hCol z h hh)
      (ENNReal.ofReal (Wn*Q.σ i/(Q.κ i)^2)) (ENNReal.ofReal (Wg/Q.κ i)) (ENNReal.ofReal (Wg/Q.κ i))
      (hN l) hRaw hRawG)
  let Bv:=DV*C₂*Cvol*b^3*Wg
  let Be:=5*(2*Wn+2*A^2*DN*C₂*Cvol*b^3*Wg)
  have hDN:0≤DN:=by dsimp[DN];positivity
  have hDV:0≤DV:=by dsimp[DV];positivity
  have hEv(l:Fin 5):∑p:X,∫⁻x,ENNReal.ofReal (rootWedgeSquared (u p x) (v p l x))∂sphereVolume n
      ≤ENNReal.ofReal ((2*Wn+2*A^2*DN*C₂*Cvol*b^3*Wg)*Q.σ i/(Q.κ i)^2):=by
    have h:=(hFull l).1
    have hS:0≤Wn*Q.σ i/(Q.κ i)^2:=by positivity
    simp_rw[←hEqPot] at h
    refine h.trans_eq ?_
    rw[←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp[σ',DN]
    ring
  have hValue:∑p:X,ENNReal.ofReal (1/(r p)^2)*(∫⁻x,ENNReal.ofReal (|U p x|^2)∂sphereVolume n)≤ENNReal.ofReal (Bv*Q.σ i/(Q.κ i)^2):=by
    have h:=(hFull (0:Fin 5)).2
    simp_rw[←hEqPot] at h
    refine h.trans_eq ?_
    rw[←ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp[σ',Bv,DV]
    ring
  have hExterior:∑p:X,∑l,∫⁻x,ENNReal.ofReal (rootWedgeSquared (u p x) (v p l x))∂sphereVolume n≤ENNReal.ofReal (Be*Q.σ i/(Q.κ i)^2):=by
    rw[Finset.sum_comm]
    refine (sum_le_sum (fun l _=>hEv l)).trans_eq ?_
    rw[sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    dsimp[Be]
    ring
  have hUM(p:X):AEMeasurable (U p) (sphereVolume n):=(actualProduct_compact_potential_measurable (Q.hM i) weight0 (b*r p) (k p) (g p)
    (F.charge_measurable i p) (F.kernel i p.1 p.1.property).kernel_measurable).aemeasurable
  have huM(p:X):AEMeasurable (u p) (sphereVolume n):=(actualProduct_round_gradient_measurable (U p)).aemeasurable
  have hvM(p:X)(l:Fin 5):Measurable (v p l):=actualProduct_alpha_vector_measurable S₀ T.Lcpos A i hi p.1 l
  have hDiff:∀ᵐ x∂sphereVolume n,∀p:X,DifferentiableAt ℝ (radialExtension (U p)) x:=ae_all_iff.2 fun p=>by
    rw[hEqPot]
    exact actualProduct_potential_radial_diff (Q.hM i) hweight0 (mul_pos hb (hr p)) (htπ p) (hI p) (hg' p).continuous
  have hGradient:∀ᵐ x∂sphereVolume n,∀p:X,gradient (radialExtension (U p)) x=u p x:=ae_all_iff.2 fun p=>by
    unfold u
    rw[hEqPot]
    exact actualProduct_potential_gradient_radial_eq (Q.hM i) hweight0 (mul_pos hb (hr p)) (htπ p) (hI p) (hg' p).continuous
  have hChain:∀ᵐ x∂sphereVolume n,∀p:X,
      (T.F.chi i p.1 x=0→gradient (radialExtension (F.volumeFactor i p)) x=0)∧
        ∃c:Fin 5→ℝ,(∀l,|c l|≤E)∧gradient (radialExtension (F.volumeFactor i p)) x=∑l,c l•v p l x:=ae_all_iff.2 fun p=>
    actualProduct_alpha_physical_chain S₀ T.a_pos T.Kpos T.δpos T.cap_pos T.Lcpos T.εpos A i hi p.1 p.1.property
      (F.hχ i p.1 p.1.property) (F.φ_smooth _ p.2.property) hE (hOp p.1 p.2 p.2.property) (hAct p.1 p.1.property)
  have hPt:∀ᵐ x∂sphereVolume n,
      ((univ:Finset X).filter (fun p=>T.F.chi i p.1 x≠0)).card≤4*J.card∧
      (∀p,T.F.chi i p.1 x=0→gradient (radialExtension (F.volumeFactor i p)) x=0)∧
      (∀p,F.coefficient i p x=-(Q.κ i/(Q.σ i*W))*U p x)∧
      (∀p,gradient (radialExtension (F.coefficient i p)) x=(-(Q.κ i/(Q.σ i*W)))•u p x)∧
      (∀p l,‖v p l x‖≤A/r p)∧
      (∀p,∃c:Fin 5→ℝ,(∀l,|c l|≤E)∧gradient (radialExtension (F.volumeFactor i p)) x=∑l,c l•v p l x):=by
    filter_upwards[hDiff,hGradient,hChain] with x hxD hxG hxC
    refine ⟨?_,fun p=>(hxC p).1,fun _=>rfl,?_,?_,fun p=>(hxC p).2⟩
    · exact F.card_overlap i x (T.F.actualSpatial_family_overlap i x).2
    · intro p
      change gradient (radialExtension (fun y=>-(Q.κ i/(Q.σ i*W))*U p y)) x=_
      have he:=actualProduct_gradient_affine (U p) (-(Q.κ i/(Q.σ i*W))) 0 (hxD p)
      simpa only[add_zero,hxG p] using he
    · intro p l
      by_cases h:x∈Out p
      · exact (actualProduct_alpha_vector_properties S₀ A i hi p.1 l).1 x h
      · change ‖actualProductAlphaVector S₀ A i hi p.1 l x‖≤A/r p
        rw[(actualProduct_alpha_vector_properties S₀ A i hi p.1 l).2.1 x h,norm_zero]
        exact div_nonneg hA (hr p).le
  have hBv:0≤Bv:=by dsimp[Bv];positivity
  have hBe:0≤Be:=by dsimp[Be];positivity
  have hEnd:=actualProduct_alpha_integrated (F.coefficient i) (F.volumeFactor i) U u v (fun p=>T.F.chi i p.1)
    (4*J.card) r hr hσ hκ hW hA hE hBv hBe hUM huM hvM hPt hValue hExterior
  have hσEq:Q.σ i=P.σ i:=rfl
  rw[hσEq] at hEnd
  simpa only[N,Nat.cast_mul,Nat.cast_ofNat,Bv,Be] using hEnd

end YauGap.Hodge
