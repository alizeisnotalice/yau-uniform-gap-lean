module
public import YauGap.Rotation.ProfileTangentialDualSelectedTangent

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure Real Finset
open scoped ContDiff ENNReal Topology InnerProductSpace NNReal Classical
namespace YauGap.Rotation
open Geometry Hodge YauGap.Limit YauGap.Sampling YauGap.Harmonic YauGap.Normalization YauGap.Separation
set_option maxHeartbeats 2000000
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

/-- The exact selected profile conclusions in the literal signed
normalized Hodge coefficients. The physical angular input is the
true supremum from the angular proposition; area and sphere-volume
normalizers cancel in the normal estimate, before any sequence limit.
The selected tangent input is the independently proved grouped Lip
estimate. -/
theorem selected_profileLip_trace_and_value (hn:2≤n):
    ∃ δ Dnormal:ℝ,0<δ∧0<Dnormal∧∀ {M:ℕ→Set V}{hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM){ι jι:Type}
    (I:ℕ→Finset ι)(J:Finset jι)(r:ℕ→ι→ℝ)(hr:∀i j,0<r i j)(hr1:∀i j,r i j≤1)
    (a:S)(w:V),‖w‖=1→⟪(a:V),w⟫_ℝ=0→
    ∀ {μ:Measure (orthogonalStabilizer (0:V))}[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsHaarMeasure ν][IsProbabilityMeasure ν]
    {b D Cedge R A CT CA:ℝ},0<b→b<δ→0≤D→0≤Cedge→0≤R→∀(hA0:0≤A),0≤CT→0≤CA→
    ∀(weight:ℕ→ι→ℝ)(k:ℕ→ι→ℝ→ℝ),
    (∀i j,0<weight i j)→(∀i j,b*r i j≤Real.pi/2)→
    (∀i j s,0<s→s≤b*r i j→MeasurableSet (shortRotationBall V s))→
    (∀i j,IntegrableOn (fun a=>k i j a*(weight i j*Real.sin a^n)) (Set.Icc 0 (b*r i j)))→
    (∀i j l,l∈Set.Ioo 0 (b*r i j)→|radialCompactGreen n (weight i j) (b*r i j) (k i j) l|≤D*l^(1-(n:ℝ)))→
    (∀i j l,l∈Set.Ioo 0 (b*r i j)→|deriv (radialCompactGreen n (weight i j) (b*r i j) (k i j)) l|≤Cedge*edgeWeight n (l/(b*r i j))/l^n)→
    ∀(O U:ℕ→ι→Set V),(∀i j,MeasurableSet (O i j))→(∀i j,MeasurableSet (U i j))→
    ∀(χ:ℕ→ι→V→ℝ)(Φ:jι→ℝ→ℝ),
    (∀i j,LipschitzOnWith (⟨A/r i j,div_nonneg hA0 (hr i j).le⟩:ℝ≥0) (χ i j) (unitSphere n))→
    (∀i j,Measurable (χ i j))→(∀i j q,0≤χ i j q∧χ i j q≤1)→
    (∀m,ContDiff ℝ ∞ (Φ m))→(∀s,∑m∈J,(Φ m s)^2≤1)→
    let Q:=P.filtered (by omega)
    (∀i j y,y∈Q.M i→y∉U i j→χ i j y=0)→
    (∀i j x,x∈Q.M i→x∉O i j→∀y∈Q.M i,y∈U i j→b*r i j≤dist x y)→
    (∀i j x s,0<s→s≤2*b*r i j→(Q.area i).restrict (U i j) (ball x s)≤ENNReal.ofReal (((R*P.σ i)/r i j)*s^n))→
    (∀i j x s,0<s→s≤2*b*r i j→(Q.area i).restrict (O i j) (ball x s)≤ENNReal.ofReal (((R*P.σ i)/r i j)*s^n))→
    ∀(Acut:ℕ→ι→V→ℝ),
    (∀i j,Measurable (Acut i j))→(∀i j y,0≤Acut i j y∧Acut i j y≤1)→
    (∀i j y,y∈O i j→Acut i j y=1)→
    (∀i j y,y∈Q.M i→Acut i j y≠1→χ i j y=0)→
    (∀i j x s,0<s→s≤b*r i j→(Q.area i).withDensity (fun y=>ENNReal.ofReal (Acut i j y)) (ball x s)≤
      ENNReal.ofReal (((R*P.σ i)/r i j)*s^n))→
    ∀(B:ℕ→ι→ℝ),(∀i j,0≤B i j)→
    (∀i j s,0<s→s≤b*r i j→(ENNReal.ofReal (P.κ i)*(roundVolume n univ))^2*
      ENNReal.ofReal (angularScaleSharpIntegral μ ν w s (sphericalSurfaceMeasure (Q.M i)) (fun x:S=>Acut i j x.val)
        (physicalSurfaceNormal (Q.M i) (Q.c i)))≤ENNReal.ofReal (B i j))→
    ∀(eT eA:ℕ→ℝ),(∀i,0≤eT i)→(∀i,0≤eA i)→Tendsto eT atTop (𝓝 0)→Tendsto eA atTop (𝓝 0)→
    (∀i,(∑j∈I i,B i j)≤(CA*b+eA i)*P.σ i)→
    let G i j m:=fun y=>χ i j y*Φ m (Q.f i y)
    (∀i,(∑j∈I i,∑m∈J,∫ x,‖P.κ i•actualCompactLipTangent (Q.M i) (weight i j) (b*r i j) (k i j)
      (G i j m) (intrinsicTraceGradient (Q.M i) (G i j m)) x‖^2∂(Q.area i).restrict (O i j))≤
        (CT*b^2+eT i)*(P.σ i)^2)→
    let W:ℝ:=(roundVolume n).real univ
    let aCoeff i j m x:=(-P.κ i/(P.σ i*W))*wedgeActualPotential (Q.M i) (weight i j) (b*r i j) (k i j) (G i j m) x
    let dCoeff i j m x:=(-P.κ i/(P.σ i*W))•actualCompactLipTrace (Q.M i) (Q.c i) (weight i j) (b*r i j) (k i j)
      (G i j m) (intrinsicTraceGradient (Q.M i) (G i j m)) x
    ∃ e:ℕ→ℝ,(∀i,0≤e i)∧Tendsto e atTop (𝓝 0)∧
      (∀i,Real.sqrt (∑j∈I i,∑m∈J,∫ x,‖dCoeff i j m x‖^2∂Q.area i)≤
        (Real.sqrt (2*(CT+Dnormal*Cedge^2*R*CA))/W)*b+e i)∧
      (∀i j x,‖x‖=1→Real.sqrt (∑m∈J,(aCoeff i j m x)^2)≤(D*2*(2:ℝ)^(n-1)*R/W)*b):=by
  obtain ⟨δ,Dnormal,hδ,hDnormal,hNormal⟩:=profileNormalList_physical_bound (n:=n) hn
  refine ⟨δ,Dnormal,hδ,hDnormal,?_⟩
  intro M hM P ι jι I J r hr hr1 a w hw haw μ _ _ ν _ _ b D Cedge R A CT CA hb hbδ hD hCedge hR hA hCT hCA
    weight k hwgt htπ hBall hInt hK hKd O U hO hU χ Φ hχ hχm hχpos hΦ hList Q hUχ hSep hRow hCol Acut hAm hAb hAO hAG hGrowth
    B hB hSharp eT eA heT0 heA0 heT heA hBsum G hTsum W aCoeff dCoeff
  let Cn:=Dnormal*Cedge^2*R
  have hCn:0≤Cn:=by dsimp[Cn];positivity
  let BN i j:=Cn*b*P.σ i*B i j
  have hBN0 i j:0≤BN i j:=by dsimp[BN];have :=P.hσ i;have :=hB i j;positivity
  have hNorm(i:ℕ)(j:ι)(hj:j∈I i):
      (∫⁻ y,ENNReal.ofReal (∑m∈J,‖P.κ i•profileNormalPhysical (Q.M i) (Q.c i) (weight i j) (b*r i j) (k i j) (G i j m) y‖^2)
        ∂(Q.area i).restrict (O i j))≤ENNReal.ofReal (BN i j):=by
    have htδ:b*r i j<δ:=((mul_le_of_le_one_right hb.le (hr1 i j))).trans_lt hbδ
    have hκ₀:0≤R*P.σ i/r i j:=div_nonneg (mul_nonneg hR (P.hσ i).le) (hr i j).le
    have hGrowth':=profileWeighted_ball_physical (Q.hM i) (Acut i j) (hAm i j) (P.hκ i) hκ₀ (hGrowth i j)
    have hListG(x:V)(hx:x∈Q.M i):(∑m∈J,(G i j m x)^2)≤(1:ℝ)^2:=by
      dsimp[G]
      simp_rw [mul_pow,←Finset.mul_sum]
      exact (mul_le_of_le_one_right (sq_nonneg _) (hList (Q.f i x))).trans
        (pow_le_pow_left₀ (hχpos i j x).1 (hχpos i j x).2 2)
    have hh:=hNormal (Q.hM i) (Q.hc i) a w hw haw (μ:=μ) (ν:=ν) (Acut i j) (hAm i j) (hAb i j) (hO i j) (hAO i j)
      (mul_pos hb (hr i j)) htδ (htπ i j) hκ₀ (hwgt i j) hCedge (by norm_num : 0≤(1:ℝ)) (P.hκ i)
      (hBall i j) (k i j) (hInt i j) (hKd i j) hGrowth' (ENNReal.ofReal (B i j)) (hSharp i j)
      J (G i j) (fun m x hx hA=>by dsimp[G];rw [hAG i j x hx hA,zero_mul]) hListG
    refine hh.trans_eq ?_
    rw [←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hDnormal.le (sq_nonneg (1:ℝ))) (sq_nonneg Cedge)) hκ₀) (mul_nonneg hb.le (hr i j).le))]
    congr 1
    dsimp[BN,Cn]
    field_simp [(hr i j).ne'] <;> ring
  let eN i:=Cn*b*eA i
  have heN0 i:0≤eN i:=by dsimp[eN];have :=heA0 i;positivity
  have heN:Tendsto eN atTop (𝓝 0):=by simpa only [eN,mul_zero] using heA.const_mul (Cn*b)
  have hNsum i:(∑j∈I i,BN i j)≤(Cn*CA*b^2+eN i)*(P.σ i)^2:=by
    dsimp[BN]
    rw [←Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hBsum i) (by have :=P.hσ i;positivity : 0≤Cn*b*P.σ i)).trans_eq ?_
    dsimp[eN]
    ring
  have hh:=profileLipTraceGradient_sequence_bound hn Q.M Q.hM Q.c Q.hc P.κ P.σ P.hκ P.hσ I J U O hU hO
    (fun i j=>b*r i j) weight (fun i j=>mul_pos hb (hr i j)) htπ hwgt
    (fun i j=>R*P.σ i/r i j) (fun i j=>R*P.σ i/r i j) (fun _ _=>D)
    (fun i j=>div_nonneg (mul_nonneg hR (P.hσ i).le) (hr i j).le)
    (fun i j=>div_nonneg (mul_nonneg hR (P.hσ i).le) (hr i j).le) (fun _ _=>hD)
    k hInt hK χ Q.f (fun i j=>⟨A/r i j,div_nonneg hA (hr i j).le⟩) hχ hχm (fun i j y=>(hχpos i j y).1) Q.hf
    (fun _ _=>Φ) (fun _ _=>hΦ) hUχ hSep (fun i j x s hs ht=>hRow i j x s hs (by linarith))
    (fun i j x s hs ht=>hCol i j x s hs (by linarith)) BN hBN0 hNorm
    hb.le hCT (mul_nonneg hCn hCA) eT eN heT0 heN0 heT heN hTsum hNsum
  obtain ⟨e₀,he₀0,he₀,hTrace⟩:=hh
  have hW:0<W:=roundVolume_mass_pos n
  let e i:=e₀ i/W
  refine ⟨e,fun i=>div_nonneg (he₀0 i) hW.le,?_,?_,?_⟩
  · simpa only [e,zero_div] using he₀.div_const W
  · intro i
    have he:=profileTraceGradient_literal_scale (n:=n) (Q.area i) (P.κ i) (P.σ i) (P.hκ i) (P.hσ i) (I i) J
      (fun j m x=>actualCompactLipTrace (Q.M i) (Q.c i) (weight i j) (b*r i j) (k i j)
        (G i j m) (intrinsicTraceGradient (Q.M i) (G i j m)) x)
    change Real.sqrt (∑j∈I i,∑m∈J,∫x,‖dCoeff i j m x‖^2∂Q.area i)=_ at he
    rw [he]
    refine (mul_le_mul_of_nonneg_left (hTrace i) (inv_nonneg.mpr (mul_nonneg (P.hσ i).le hW.le))).trans_eq ?_
    dsimp[e,Cn]
    change (P.σ i*W)⁻¹*((Real.sqrt (2*(CT+Dnormal*Cedge^2*R*CA))*b+e₀ i)*P.σ i)=_
    field_simp [(P.hσ i).ne',hW.ne'] <;> ring
  · intro i j x hx
    simpa only [one_mul] using profilePotentialList_literal_bound (Q.hM i) hn (P.hκ i) (hwgt i j) (hr i j) hb (htπ i j)
      hD hR (P.hσ i) (by norm_num : 0≤(1:ℝ)) (hInt i j) (hK i j) (χ i j) (Q.f i) (hχ i j)
      (Q.hf i).continuous J Φ (fun m=>(hΦ m).continuous) hList
      (fun y hy=>by rw [abs_of_nonneg (hχpos i j y).1];exact (hχpos i j y).2) (hUχ i j)
      (fun x s hs ht=>hRow i j x s hs (ht.trans (by nlinarith [mul_pos hb (hr i j)]))) x hx
end YauGap.Rotation
