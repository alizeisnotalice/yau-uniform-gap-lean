module
public import YauGap.Rotation.ProjectedGradientRegularSelectedPatchAggregate

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric Finset
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization YauGap.Sampling YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "Sph" => RoundSphere n
local notation "GR" => orthogonalStabilizer (0:V)
variable {Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs}{hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}(T:ActualSpatialContactFamily G a C Lc ε)
set_option maxHeartbeats 6000000

/-- Uniform, literal case(a) projected-gradient bound for the four
actual fields and every dyadic subradius, with the genuine density of
each local patch. The fixed physical sharp-angular budget is supplied
by the already independently proved Proposition 5.3 first line. -/
theorem projectedRegular_selected_final (hn2:2≤n)(ha:0<a)(hC:0<C)(hK:0<K)(hδ:0<δ)(hcap:0<cap)(hε:0<ε)
    (hB:0≤B)(hLc:0<Lc)
    (a₀:Sph)(w:V)(hw:‖w‖=1)(haw:⟪a₀.val,w⟫_ℝ=0)
    (μ:Measure GR)[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    (ν:Measure (orthogonalStabilizer (a₀:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {bSharp DSharp:ℝ}(hbSharp:0<bSharp)(hDSharp:0≤DSharp)(BS:ℕ→ℤ→ℝ)
    (hSharp:∀ᶠ i in atTop,
      let Q:=P.filtered hn
      (∀j∈T.F.I i,0≤BS i j∧∀s,0<s→s≤bSharp*T.F.r i j→(ENNReal.ofReal (Q.κ i)*roundVolume n univ)^2*
        ENNReal.ofReal (angularScaleSharpIntegral μ ν w s (sphericalSurfaceMeasure (Q.M i))
          (fun x:Sph=>T.F.A i j x.val) (physicalSurfaceNormal (Q.M i) (Q.c i)))≤ENNReal.ofReal (BS i j))∧
      ∑j∈T.F.I i,BS i j≤DSharp*Q.σ i):
    ∀ {ρ τ C₁:ℝ}(hρ:0<ρ)(hτ:0<τ)(hC₁:0<C₁)
      (FP:∀i (hi:G.N ≤ i),ActualProductWedgePatches T i hi ρ τ C₁)(A:ℝ)(hA:0≤A),
    ∃bReg Wreg:ℝ,0<bReg∧0<Wreg∧∀ᶠ i in atTop,∀(hi:G.N ≤ i),∀b∈Ioo (0:ℝ) bReg,∀l:Fin 5,l≠3→∀k:ℕ,
      let Q:=P.filtered hn
      (∑j∈T.F.I i,∑x∈(FP i hi).centers j,ENNReal.ofReal ((FP i hi).density j x)*rootWedgeProjectedEnergy n
        (rootWedgePhysicalSource (Q.M i) (actualProductWedgePatchSource T ρ i j x))
        (rootWedgePhysicalOutput (n:=n) univ) (rootWedgeDyadicRadius (b*T.F.r i j) k)
        (fun y:Sph=>rootWedgeNormalExt (Q.M i) (Q.c i) y)
        (fun y:Sph=>actualProductWedgePatchVector T ρ A i hi j x l y))≤ENNReal.ofReal (Wreg/Q.κ i):=by
  intro ρ τ C₁ hρ hτ hC₁ FP A hA
  obtain ⟨W,hW,hCosts,hCharge⟩:=actualRegularField_package T ha hC hK hδ hcap hε hB
  obtain ⟨Mass,hMass,hArea⟩:=T.F.actualSpatial_family_Aroot_support_mass hK hδ hB hLc
  obtain ⟨C₀,D₀,hC₀,hD₀,hPt⟩:=projectedRegular_selected_patch_point (T:=T) (τ:=τ) hρ hC₁ hLc hW
  obtain ⟨b₀,CA,hb₀,hCA,hAng⟩:=projectedRegular_selected_patch_angle (T:=T) (τ:=τ) (C₁:=C₁)
    a₀ w hw haw μ ν hn2 hρ hLc
  let bReg:=min (bSharp/48) (min b₀ (min (ρ/12) (1/12)))
  have hbReg:0<bReg:=lt_min (by positivity) (lt_min hb₀ (lt_min (by positivity) (by norm_num)))
  let N:ℝ:=4*21^(n+2)
  let K₀:ℝ:=2^n*C₁
  let B₀:=C₁*W
  let Dm:=((D₀*C₁)^2+480*K₀^2*B₀^2)*C₁
  let Dh:=2*K₀*C₁^2
  let Dj:=4*K₀*B₀^2
  let Wreg:=1+C₀*(C₁*N*W+Dm*N*Mass+Dh*N*W+Dj*CA*DSharp)
  have hN:0≤N:=by dsimp[N];positivity
  have hDm:0≤Dm:=by dsimp[Dm,K₀,B₀];positivity
  have hDh:0≤Dh:=by dsimp[Dh,K₀];positivity
  have hDj:0≤Dj:=by dsimp[Dj,K₀,B₀];positivity
  have hWreg:0<Wreg:=by dsimp[Wreg];positivity
  refine ⟨bReg,Wreg,hbReg,hWreg,?_⟩
  filter_upwards [hSharp,hArea] with i hSh hAr
  intro hi b hb l hl k
  dsimp only
  let Q:=P.filtered hn
  let D:=actualRegularField G i hi l
  let F:=FP i hi
  let d:=Q.κ i
  let σ:=Q.σ i
  let I:=T.F.I i
  let r(j:ℤ):ℝ:=T.F.r i j
  let t(j:ℤ):ℝ:=rootWedgeDyadicRadius (b*r j) k
  let Src(j:ℤ)(x:V):Set V:=actualProductWedgePatchSource T ρ i j x
  let U(j:ℤ)(x:V):Set V:=closedBall x (3*ρ*r j)
  let E(j:ℤ)(x:V):ℝ≥0∞:=ENNReal.ofReal (F.density j x)*rootWedgeProjectedEnergy n
    (rootWedgePhysicalSource (Q.M i) (Src j x)) (rootWedgePhysicalOutput (n:=n) univ) (t j)
    (fun y:Sph=>rootWedgeNormalExt (Q.M i) (Q.c i) y) (fun y:Sph=>actualProductWedgePatchVector T ρ A i hi j x l y)
  let G₀(j:ℤ)(x:V):ℝ≥0∞:=∫⁻y in Src j x,ENNReal.ofReal (‖surfaceGradient (Q.M i) D.a.value y‖^2)∂Q.area i
  let M₀(j:ℤ)(x:V):ℝ≥0∞:=((Q.area i).restrict (Src j x)) univ
  let H₀(j:ℤ)(x:V):ℝ≥0∞:=∫⁻y in U j x,ENNReal.ofReal (D.A.hessianEnergyDensity y)∂sphereVolume n
  have hd:0<d:=P.hκ i
  have hσ:0<σ:=P.hσ i
  have hr(j:ℤ)(hj:j∈I):0<r j:=(T.F.scale i j hj).1
  have hr1(j:ℤ)(hj:j∈I):r j≤1:=(T.F.scale i j hj).2
  have ht(j:ℤ)(hj:j∈I):0<t j:=by
    have hR:=hr j hj
    have hbPos:=hb.1
    dsimp[t,rootWedgeDyadicRadius];positivity
  have htB(j:ℤ)(hj:j∈I):t j≤b*r j:=root_wedge_dyadicRadius_le (mul_nonneg hb.1.le (hr j hj).le) k
  have hbS:b≤bSharp/48:=hb.2.le.trans (min_le_left _ _)
  have hbA:b≤b₀:=hb.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbρ:b≤ρ/12:=hb.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hb1:b≤1/12:=hb.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have htA(j:ℤ)(hj:j∈I):t j≤b₀*r j:=(htB j hj).trans (mul_le_mul_of_nonneg_right hbA (hr j hj).le)
  have htS(j:ℤ)(hj:j∈I):48*t j≤bSharp*r j:=by
    have hh:=mul_le_mul_of_nonneg_right hbS (hr j hj).le
    nlinarith only [htB j hj,hh]
  have htρ(j:ℤ)(hj:j∈I):12*t j≤ρ*r j:=by
    have hh:=mul_le_mul_of_nonneg_right hbρ (hr j hj).le
    nlinarith only [htB j hj,hh]
  have ht1(j:ℤ)(hj:j∈I):12*t j≤1:=by
    have hh: b*r j≤b:=mul_le_of_le_one_right hb.1.le (hr1 j hj)
    nlinarith only [htB j hj,hh,hb1]
  have htr(j:ℤ)(hj:j∈I):t j≤r j:=(htB j hj).trans (mul_le_of_le_one_left (hr j hj).le (hb1.trans (by norm_num)))
  classical
  let alloc (j:↥I):= hAng i hi F j.val j.property (ht j.val j.property) (htA j.val j.property) (htS j.val j.property)
    (hSh.1 j.val j.property).1 ((hSh.1 j.val j.property).2)
  choose J hJ hJsum using alloc
  let J₀(j:ℤ)(x:V):ℝ:=if hj:j∈I then J ⟨j,hj⟩ x else 0
  have hJ₀(j:ℤ)(hj:j∈I)(x:V)(hx:x∈F.centers j):0≤J₀ j x∧
      projectedRegular_weightedPair ((surfaceMeasure (Q.M i)).restrict (U j x)) ((surfaceMeasure (Q.M i)).restrict (Src j x)) n
        (projectedRegularBorelAngle (Q.M i) (Q.c i)) (10*t j)≤ENNReal.ofReal (J₀ j x)∧
      projectedRegular_normalPair ((surfaceMeasure (Q.M i)).restrict (U j x)) ((surfaceMeasure (Q.M i)).restrict (Src j x)) n
        (projectedRegularBorelAngle (Q.M i) (Q.c i)) (12*t j)≤ENNReal.ofReal (J₀ j x):=by
    dsimp [J₀]
    rw [dite_eq_left hj]
    exact hJ ⟨j,hj⟩ x hx
  have hJs(j:ℤ)(hj:j∈I):∑x∈F.centers j,J₀ j x≤CA*BS i j/d^2:=by
    simp only [J₀,dite_eq_left hj]
    exact hJsum ⟨j,hj⟩
  have hJsR:(∑j∈I,∑x∈F.centers j,J₀ j x)≤CA*DSharp*σ/d^2:=by
    calc
      _≤∑j∈I,CA*BS i j/d^2:=Finset.sum_le_sum hJs
      _=CA*(∑j∈I,BS i j)/d^2:=by rw [Finset.mul_sum,Finset.sum_div]
      _≤CA*(DSharp*σ)/d^2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSh.2 hCA.le) (sq_nonneg _)
      _=CA*DSharp*σ/d^2:=by ring
  have hJsE:(∑j∈I,∑x∈F.centers j,ENNReal.ofReal (J₀ j x))≤ENNReal.ofReal (CA*DSharp*σ/d^2):=by
    have he:(∑j∈I,∑x∈F.centers j,ENNReal.ofReal (J₀ j x))=
        ENNReal.ofReal (∑j∈I,∑x∈F.centers j,J₀ j x):=by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j hj=>Finset.sum_nonneg fun x hx=>(hJ₀ j hj x hx).1)]
      exact Finset.sum_congr rfl (fun j hj=>(ENNReal.ofReal_sum_of_nonneg (fun x hx=>(hJ₀ j hj x hx).1)).symm)
    rw [he]
    exact ENNReal.ofReal_le_ofReal hJsR
  obtain ⟨hGS,hMS,hHS⟩:=projectedRegular_patch_actual_energy_sums F hρ hLc l hW.le hMass.le
    (hCosts i hi l).2 (hCosts i hi l).1 hAr
  have hPt'(j:ℤ)(hj:j∈I)(x:V)(hx:x∈F.centers j):ENNReal.ofReal d*E j x≤ENNReal.ofReal C₀*(
      ENNReal.ofReal C₁*G₀ j x+ENNReal.ofReal Dm*M₀ j x+
      ENNReal.ofReal (Dh*σ)*H₀ j x+ENNReal.ofReal (Dj*d^2/σ)*ENNReal.ofReal (J₀ j x)):=by
    have h:=hPt i hi F j hj x hx l hl A (fun y hy=>hCharge i hi F j hj x hx y hy l)
      (ht j hj) (ht1 j hj) (htr j hj) (htρ j hj) (hJ₀ j hj x hx).1 (hJ₀ j hj x hx).2.1 (hJ₀ j hj x hx).2.2
    simpa only [E,G₀,M₀,H₀,Dm,Dh,Dj,d,σ,K₀,B₀,Q,D,Src,U,r,mul_assoc] using h
  have hS:=Finset.sum_le_sum (fun j hj=>Finset.sum_le_sum (fun x hx=>hPt' j hj x hx))
  have hSumEq:(∑j∈I,∑x∈F.centers j,ENNReal.ofReal d*E j x)=ENNReal.ofReal d*(∑j∈I,∑x∈F.centers j,E j x):=by
    simp_rw [Finset.mul_sum]
  have hRhsEq:(∑j∈I,∑x∈F.centers j,ENNReal.ofReal C₀*(
      ENNReal.ofReal C₁*G₀ j x+ENNReal.ofReal Dm*M₀ j x+
      ENNReal.ofReal (Dh*σ)*H₀ j x+ENNReal.ofReal (Dj*d^2/σ)*ENNReal.ofReal (J₀ j x)))=
      ENNReal.ofReal C₀*(ENNReal.ofReal C₁*(∑j∈I,∑x∈F.centers j,G₀ j x)+
        ENNReal.ofReal Dm*(∑j∈I,∑x∈F.centers j,M₀ j x)+
        ENNReal.ofReal (Dh*σ)*(∑j∈I,∑x∈F.centers j,H₀ j x)+
        ENNReal.ofReal (Dj*d^2/σ)*(∑j∈I,∑x∈F.centers j,ENNReal.ofReal (J₀ j x))):=by
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [hSumEq,hRhsEq] at hS
  have hGS':(∑j∈I,∑x∈F.centers j,G₀ j x)≤ENNReal.ofReal (N*W):=hGS
  have hMS':(∑j∈I,∑x∈F.centers j,M₀ j x)≤ENNReal.ofReal (N*Mass):=hMS
  have hHS':(∑j∈I,∑x∈F.centers j,H₀ j x)≤ENNReal.ofReal (N*(W/σ)):=hHS
  have hAll:ENNReal.ofReal d*(∑j∈I,∑x∈F.centers j,E j x)≤ENNReal.ofReal Wreg:=by
    refine hS.trans ((mul_le_mul_right (add_le_add (add_le_add (add_le_add
      (mul_le_mul_right hGS' _) (mul_le_mul_right hMS' _)) (mul_le_mul_right hHS' _)) (mul_le_mul_right hJsE _)) _).trans ?_)
    rw [←ENNReal.ofReal_mul hC₁.le,←ENNReal.ofReal_mul hDm,←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity),
      ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity),
      ←ENNReal.ofReal_mul hC₀.le]
    apply ENNReal.ofReal_le_ofReal
    have hEq:Dh*σ*(N*(W/σ))=Dh*N*W:=by field_simp [hσ.ne'] <;> ring
    have hEq':Dj*d^2/σ*(CA*DSharp*σ/d^2)=Dj*CA*DSharp:=by field_simp [hd.ne',hσ.ne'] <;> ring
    rw [hEq,hEq']
    dsimp [Wreg]
    linarith only
  change (∑j∈I,∑x∈F.centers j,E j x)≤ENNReal.ofReal (Wreg/d)
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top).mp
  refine hAll.trans_eq ?_
  rw [←ENNReal.ofReal_mul hd.le]
  congr 1
  field_simp [hd.ne']

end YauGap.Rotation
