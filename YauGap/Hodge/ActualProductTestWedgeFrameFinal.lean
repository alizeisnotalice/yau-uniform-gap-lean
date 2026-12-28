module
public import YauGap.Hodge.ActualProductTestWedgeFrameNormal
public import YauGap.Limit.ActualSamplingFrameComposition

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

-- Concrete, independent case-(a) projected derivative receiver. The
-- weights and the same actual patch and dyadic radii are visible here.
def ActualProductSelectedRegularProjection : Prop :=
  ∀ {ρ τ C₁:ℝ}(hρ:0<ρ)(hτ:0<τ)(hC₁:0<C₁)
    (FP:∀i (hi:T.G.N ≤ i),ActualProductWedgePatches (projectorVariable_frameContact T) i hi ρ τ C₁)
    (A:ℝ)(hA:0≤A),
    ∃bReg Wreg:ℝ,0<bReg∧0<Wreg∧∀ᶠ i in atTop,∀(hi:T.G.N ≤ i),∀b∈Ioo (0:ℝ) bReg,∀l:Fin 5,l≠3→∀d:ℕ,
      let Q:=P.filtered (show 0<n by omega)
      (∑j∈T.F.I i,∑x∈(FP i hi).centers j,ENNReal.ofReal ((FP i hi).density j x)*rootWedgeProjectedEnergy n
        (rootWedgePhysicalSource (Q.M i) (actualProductWedgePatchSource (projectorVariable_frameContact T) ρ i j x))
        (rootWedgePhysicalOutput (n:=n) univ) (rootWedgeDyadicRadius (b*T.F.r i j) d)
        (fun y:S=>rootWedgeNormalExt (Q.M i) (Q.c i) y)
        (fun y:S=>actualProductWedgePatchVector (projectorVariable_frameContact T) ρ A i hi j x l y))≤ENNReal.ofReal (Wreg/Q.κ i)

/-- All remaining literal alpha estimates: only the separate case-(a)
projected-gradient theorem enters. The case-(b) log-distance estimate,
actual local compensation, both global Schur budgets and the exact
finite-list Hodge alpha normalization are already derived. -/
theorem actualProduct_frame_alpha_of_regular [IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    (hReg:ActualProductSelectedRegularProjection T):ActualSamplingFrameAlpha D:=by
  let T':=projectorVariable_frameContact T
  have hc1:T.cap≤1:=T.cap_small.trans (by norm_num)
  have hΛ:0≤T.Λ:=by linarith [T.Λone]
  obtain ⟨A,hA,hActive⟩:=actualProduct_alpha_active_gradient_bound T' hn T.a_pos T.Cpos T.Kpos T.δpos T.cap_pos hc1 T.Lcpos T.εpos
  obtain ⟨ρ,τ,C₁,hρ,hτ,hC₁,hPatch⟩:=actualProduct_wedge_patches_exists T' hn T.a_pos T.Cpos T.Kpos T.δpos T.cap_pos hc1 T.Lcpos T.εpos
  let FP(i:ℕ)(hi:T.G.N ≤ i):ActualProductWedgePatches T' i hi ρ τ C₁:=Classical.choice (hPatch i hi)
  obtain ⟨br,Wr,hbr,hWr,hRegular⟩:=hReg hρ hτ hC₁ FP A hA.le
  obtain ⟨bd,Wd,hbd,hWd,hDistance⟩:=actualProduct_distance_wedge_projected T' hn T.a_pos T.Cpos T.Kpos T.δpos T.cap_pos hc1 T.Lcpos T.εpos hΛ T.Bnonneg A (μ:=μ)
  obtain ⟨bs,C₂,hbs,hC₂,hRow⟩:=actualProduct_wedge_selected_row T' hn T.a_pos T.Cpos T.Kpos T.δpos T.cap_pos hc1 T.Lcpos T.εpos
  obtain ⟨Cvol,hCvol,hCol⟩:=actualProduct_global_volume_growth n
  let bP:=min D.b₀ (min ρ (min bs (min (br/2) (bd/2))))
  have hbP:0<bP:=lt_min D.bpos (lt_min hρ (lt_min hbs (lt_min (half_pos hbr) (half_pos hbd))))
  refine ⟨bP,hbP,min_le_left _ _,?_⟩
  intro b hb hbb hbP' J φ hφ hSq F
  have hbρ:b≤ρ:=hbP'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbbS:b≤bs:=hbP'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbbR:b<br:=hbP'.trans_lt (((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).trans_lt (half_lt_self hbr))
  have hbbD:b<bd:=hbP'.trans_lt (((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).trans_lt (half_lt_self hbd))
  let ψ:↥J→ℝ→ℝ:=fun m=>φ m
  have hψ:∀m,ContDiff ℝ ∞ (ψ m):=fun m=>(hφ m m.property).1
  have hψS:∀m,HasCompactSupport (ψ m):=fun m=>(hφ m m.property).2.1
  have hψSq:∀s,∑m:↥J,(ψ m s)^2≤1:=by
    intro s
    rw[Finset.sum_coe_sort J (fun m:ℝ=>φ m s^2)]
    exact hSq s
  obtain ⟨L,hL,hDer,hDer2,hLip,hLip2⟩:=actualProduct_fixed_profile_constants ψ hψ hψS
  obtain ⟨E,hE,hOp⟩:=actualProduct_alpha_outer_bound T.Kpos T.δpos hL
  obtain ⟨Wg,hWg,hSource⟩:=actualProduct_selected_charge_energy T' hn T.a_pos T.Cpos T.Kpos T.δpos T.cap_pos hc1
    T.Lcpos T.εpos hΛ T.Bnonneg ψ hψ hψSq hL hDer
  let Wn:=12*(D.C*2^n)^2*b*(2^n*C₁*Wr+C₂*Wd)
  let DN:=12*((3*(n:ℝ)+7)*D.C)^2*((2:ℝ)^(n-1))^2
  let DV:=12*D.C^2*((2:ℝ)^(n-1))^2
  let W:ℝ:=(roundVolume n).real univ
  let N:ℝ:=4*(J.card:ℝ)
  have hDC:0≤D.C:=D.Cpos.le
  have hWn:0≤Wn:=by dsimp[Wn];positivity
  let B:=N*(5*E*A)^2*(DV*C₂*Cvol*b^3*Wg)/W^2+N*5*E^2*(5*(2*Wn+2*A^2*DN*C₂*Cvol*b^3*Wg))/W^2
  have hB:0≤B:=by dsimp[B,N,DN,DV];positivity
  have hFinal:∀ᶠ i in atTop,
      P.σ i*(∫x,‖actualProductForm (F.coefficient i) (F.volumeFactor i) x‖^2∂sphereVolume n)≤B∧
      P.σ i*(∫x,actualProductExteriorEnergy (F.coefficient i) (F.volumeFactor i) x∂sphereVolume n)≤B:=by
    filter_upwards[hRegular,hDistance,hSource,eventually_ge_atTop T.G.N] with i hRegi hDisti hCosti hi
    let Q:=F.Q
    have hrRow(j:ℤ)(hj:j∈T.F.I i)(z:V)(h:ℝ)(hh:0<h)(hle:h≤b*T.F.r i j):=
      hRow i hi j hj z h hh (hle.trans (mul_le_mul_of_nonneg_right hbbS (T.F.scale i j hj).1.le))
    have hNorm:=actualProduct_frame_normal_fixed T D b hb hbb J φ hφ hSq i hi (FP i hi) hρ hC₁.le hbρ A C₂ Wr Wd
      hC₂.le hWr.le hWd.le hrRow (hRegi hi b ⟨hb,hbbR⟩) (hDisti hi b ⟨hb,hbbD⟩)
    have hInt(p:F.Index i):Integrable (fun y=>(|F.charge i p y|+‖intrinsicTraceGradient (Q.M i) (F.charge i p) y‖)^2) (Q.area i):=
      hCosti.1 p.1 p.1.property p.2
    let g(j:ℤ)(m:↥J)(y:V):ℝ:=T.F.chi i j y*φ m (Q.f i y)
    let cost(j:ℤ)(m:↥J):ℝ:=∫x,(|g j m x|+‖intrinsicTraceGradient (Q.M i) (g j m) x‖)^2∂Q.area i
    have hS:(∑p:F.Index i,∫y,(|F.charge i p y|+‖intrinsicTraceGradient (Q.M i) (F.charge i p) y‖)^2∂Q.area i)≤Wg:=by
      change (∑p:↥(T.F.I i)×↥J,cost p.1.val p.2)≤Wg
      rw[Fintype.sum_prod_type,Finset.sum_coe_sort (T.F.I i) (fun j:ℤ=>∑m:↥J,cost j m)]
      exact hCosti.2
    have h:=actualProduct_frame_alpha_fixed T D b hb hbb J φ hφ hSq i hi hA.le hE hC₂.le hCvol hWg.le hWn
      (fun j m hm z=>hOp j (φ m) (hDer ⟨m,hm⟩) (hLip ⟨m,hm⟩) z)
      (hActive i hi) hrRow hCol ⟨hInt,hS⟩ hNorm
    refine ⟨h.1.trans ?_,h.2.trans ?_⟩
    · change N*(5*E*A)^2*(DV*C₂*Cvol*b^3*Wg)/W^2≤B
      exact le_add_of_nonneg_right (by positivity)
    · change N*5*E^2*(5*(2*Wn+2*A^2*DN*C₂*Cvol*b^3*Wg))/W^2≤B
      exact le_add_of_nonneg_left (by positivity)
  exact ⟨B,hB,hFinal.mono fun _ h=>h.1,hFinal.mono fun _ h=>h.2⟩

end YauGap.Hodge
