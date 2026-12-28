module
public import YauGap.Rotation.IncrementSelectedGraphInput
public import YauGap.Rotation.IncrementAngularProfileMultiplier
public import YauGap.Rotation.IncrementAngularGeometry
public import YauGap.Rotation.IncrementAngularAMultiplier
public import YauGap.Rotation.IncrementAngularCutoffEnergy
public import YauGap.Rotation.IncrementSelectedNormalized
public import YauGap.Rotation.IncrementSelectedMultiplierLip
public import YauGap.Hodge.ActualProductTestProfileLip
public import YauGap.Limit.ActualPoissonLipTraceBridge
public import YauGap.Normalization.MaskEnergy

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling YauGap.Normalization YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
namespace YauGap.Rotation
variable {n:ℕ}{Ms:ℕ→Set (E (n+2))}{hMs:∀i,Hypersurface (Ms i)} {P:SelectedPhysicalData Ms hMs}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
set_option maxHeartbeats 1800000

def angularIncrementGValue (T:ActualSelectedSamplingFrame P hn)(i:ℕ)(j:ℤ)(Φ:ℝ→ℝ)(q:V):ℝ:=
  ((P.filtered (show 0<n by omega)).κ i)*(T.F.A i j q*Φ ((P.filtered (show 0<n by omega)).f i q))

def angularIncrementProfileProduct (T:ActualSelectedSamplingFrame P hn)(i:ℕ)(j:ℤ)(Φ:ℝ→ℝ)(q:V):ℝ:=
  angularIncrementActualProfileMultiplier T.F i j Φ q*incrementSelectedFValue P hn i q

def angularIncrementWall (T:ActualSelectedSamplingFrame P hn)(d:ℝ)(i:ℕ)(j:ℤ):Set V:=
  angularActualSupport T i j

/-- The exact graph source for a selected profile, with the scaled
unweighted charge κ_i f_i and the *same* physical cutoff. -/
structure AngularIncrementGraph (T:ActualSelectedSamplingFrame P hn)(i:ℕ)(j:ℤ)(Φ:ℝ→ℝ) where
  Kf:ℝ≥0
  Kξ:ℝ≥0
  Kg:ℝ≥0
  Kχ:ℝ≥0
  Kh:ℝ≥0
  Ktarget:ℝ≥0
  fLip:LipschitzOnWith Kf (incrementSelectedFValue P hn i) (unitSphere n)
  ξLip:LipschitzOnWith Kξ (angularIncrementActualProfileMultiplier T.F i j Φ) (unitSphere n)
  gLip:LipschitzOnWith Kg (angularIncrementProfileProduct T i j Φ) (unitSphere n)
  χLip:LipschitzOnWith Kχ (T.F.A i j) (unitSphere n)
  hLip:LipschitzOnWith Kh (fun q:V=>((P.filtered (show 0<n by omega)).κ i)*Φ ((P.filtered (show 0<n by omega)).f i q)) (unitSphere n)
  targetLip:LipschitzOnWith Ktarget (angularIncrementGValue T i j Φ) (unitSphere n)
  equal_trace:EqOn (angularIncrementProfileProduct T i j Φ) (angularIncrementGValue T i j Φ)
    ((P.filtered (show 0<n by omega)).M i)

theorem exists_angularIncrementGraph (T:ActualSelectedSamplingFrame P hn)
    {i:ℕ}{j:ℤ}(hj:j∈T.F.I i)
    (Φ:ℝ→ℝ)(hΦ:ContDiff ℝ ∞ Φ){L:ℝ≥0}(hL:LipschitzWith L Φ)
    (hBound:∀x,|Φ x|≤1):Nonempty (AngularIncrementGraph T i j Φ):=by
  let Q:=P.filtered (show 0<n by omega)
  let Tc:=projectorVariable_frameContact T
  have hi:T.G.N ≤ i:=by by_contra h;simp [ActualSpatialCutoffFamily.I,h] at hj
  have hFs:ContDiff ℝ ∞ (incrementSelectedFValue P hn i):=(incrementSelectedScaledCharge P (show 0<n by omega) i).hb
  obtain ⟨Kf,hf⟩:=actualProduct_smooth_sphere_lip (hFs.of_le (by simp))
  obtain ⟨hB,hQuot⟩:=increment_profile_quotient_lip Φ hL hBound
  obtain ⟨C,hC,hξ⟩:=angularA_spatial_multiplier_lip T (fun t=>Φ t/max (1/4:ℝ) t) (by norm_num) hB hQuot
  have hξLip:LipschitzOnWith ((C/T.F.r i j).toNNReal) (angularIncrementActualProfileMultiplier T.F i j Φ) (unitSphere n):=by
    have he:(angularIncrementActualProfileMultiplier T.F i j Φ)=
        (fun q:V=>T.F.A i j q*(Φ ((Q.B i).value q)/max (1/4:ℝ) ((Q.B i).value q))) :=by
      funext q;unfold angularIncrementActualProfileMultiplier;ring
    rw [he]
    exact (hξ i j hj).1
  obtain ⟨Kg,hg⟩:=actualProduct_mul_sphere_lip hξLip hf
  obtain ⟨A,hA,hχ⟩:=angularA_spatial_multiplier_lip T (fun _:ℝ=>(1:ℝ)) (B:=1) (by norm_num)
    (fun _=>by norm_num) (show LipschitzWith 0 (fun _:ℝ=>(1:ℝ)) from LipschitzWith.const _)
  have hχLip:LipschitzOnWith ((A/T.F.r i j).toNNReal) (T.F.A i j) (unitSphere n):=by
    simpa only [mul_one] using (hχ i j hj).1
  have hhSmooth:ContDiff ℝ ∞ (fun q:V=>Q.κ i*Φ (Q.f i q)):=contDiff_const.mul (hΦ.comp (Q.hf i))
  obtain ⟨Kh,hh⟩:=actualProduct_smooth_sphere_lip (hhSmooth.of_le (by simp))
  obtain ⟨Kt,hT⟩:=actualProduct_mul_sphere_lip hχLip hh
  have htarget:LipschitzOnWith Kt (angularIncrementGValue T i j Φ) (unitSphere n):=by
    have h:(fun q:V=>T.F.A i j q*(Q.κ i*Φ (Q.f i q)))=angularIncrementGValue T i j Φ:=by
      funext q;unfold angularIncrementGValue;ring
    rwa [h] at hT
  refine ⟨⟨Kf,_,Kg,_,Kh,Kt,hf,hξLip,hg,hχLip,hh,htarget,?_⟩⟩
  intro q hq
  rw [angularIncrementProfileProduct,incrementSelectedFValue,increment_selected_charge_value]
  change angularIncrementActualProfileMultiplier T.F i j Φ q*(Q.κ i*Q.f i q)=Q.κ i*(T.F.A i j q*Φ (Q.f i q))
  rw [show angularIncrementActualProfileMultiplier T.F i j Φ q*(Q.κ i*Q.f i q)=
      Q.κ i*(angularIncrementActualProfileMultiplier T.F i j Φ q*Q.f i q) by ring]
  have hh:=angularIncrement_actual_multiplier_trace Tc T.a_pos T.Cpos T.Kpos T.δpos T.cap_pos T.εpos i hi j hj Φ q hq
  change angularIncrementActualProfileMultiplier T.F i j Φ q*Q.f i q=T.F.A i j q*Φ (Q.f i q) at hh
  rw [hh]

def AngularIncrementGraph.Bf {T:ActualSelectedSamplingFrame P hn}{i:ℕ}{j:ℤ}{Φ:ℝ→ℝ}
    (A:AngularIncrementGraph T i j Φ):graphClosure ((P.filtered (show 0<n by omega)).hM i):=
  let Q:=P.filtered (show 0<n by omega)
  actualLipschitzGraph (Q.hM i) (Q.hc i) _ A.fLip

def AngularIncrementGraph.Bg {T:ActualSelectedSamplingFrame P hn}{i:ℕ}{j:ℤ}{Φ:ℝ→ℝ}
    (A:AngularIncrementGraph T i j Φ):graphClosure ((P.filtered (show 0<n by omega)).hM i):=
  let Q:=P.filtered (show 0<n by omega)
  actualLipschitzGraph (Q.hM i) (Q.hc i) _ A.gLip

theorem AngularIncrementGraph.Bf_eq {T:ActualSelectedSamplingFrame P hn}{i:ℕ}{j:ℤ}{Φ:ℝ→ℝ}
    (A:AngularIncrementGraph T i j Φ):A.Bf=incrementSelectedChargeGraph P (show 0<n by omega) i:=by
  let Q:=P.filtered (show 0<n by omega)
  exact actualLipschitzGraph_eq_smooth_on_surface (Q.hM i) (Q.hc i) A.fLip
    (incrementSelectedScaledCharge P (show 0<n by omega) i).hb (fun q _=>rfl)

theorem AngularIncrementGraph.Bg_value {T:ActualSelectedSamplingFrame P hn}{i:ℕ}{j:ℤ}{Φ:ℝ→ℝ}
    (A:AngularIncrementGraph T i j Φ):
    let Q:=P.filtered (show 0<n by omega)
    (A.Bg.val.fst:LocalAmbient n→ℝ)=ᵐ[surfaceMeasure (Q.M i)] angularIncrementGValue T i j Φ:=by
  dsimp only
  let Q:=P.filtered (show 0<n by omega)
  exact (actualLipschitzGraph_ae (Q.hM i) (Q.hc i) A.gLip).1.trans
    ((ae_restrict_mem (μ:=(μHE[n]:Measure V)) (Q.hM i).1.measurableSet).mono A.equal_trace)

theorem AngularIncrementGraph.Bg_support {T:ActualSelectedSamplingFrame P hn}{i:ℕ}{j:ℤ}{Φ:ℝ→ℝ}
    (A:AngularIncrementGraph T i j Φ){d:ℝ}(hd:0≤d):
    let Q:=P.filtered (show 0<n by omega)
    ∀ᵐ q∂surfaceMeasure (Q.M i),q∉angularIncrementWall T d i j→A.Bg.val.fst q=0:=by
  dsimp only
  let Q:=P.filtered (show 0<n by omega)
  filter_upwards [A.Bg_value,ae_restrict_mem (μ:=(μHE[n]:Measure V)) (Q.hM i).1.measurableSet] with q hq hM
  intro hOff
  have hz:T.F.A i j q=0:=by
    by_contra hnz
    apply hOff
    exact ⟨hM,fun h0=>hnz (by unfold ActualSpatialCutoffFamily.A;rw[h0];norm_num)⟩
  change A.Bg.val.fst q=0
  rw [hq,angularIncrementGValue,hz,zero_mul,mul_zero]

end YauGap.Rotation
