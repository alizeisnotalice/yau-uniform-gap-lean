module
public import YauGap.Rotation.ProfileTangentialDualFrameTangent
public import YauGap.Rotation.IncrementAngularCutoffGrowth
public import YauGap.Rotation.AngularGlobalNormalization

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric Finset MeasureTheory.Measure
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation YauGap.Spectral
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
variable {M:ℕ→Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:2≤n}
set_option maxHeartbeats 3000000

/-- Fully selected second and third profile bounds for the original
signed normalized compact Green potential. All growth, support,
overlap, derivative, and true tangent estimates are unconditional on
the same actual frame. The separately derived angular supremum is
the only quantitative input. -/
theorem profileFrame_trace_and_value (T:ActualSelectedSamplingFrame P hn)
    (a:S)(w:V)(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (μ:Measure (orthogonalStabilizer (0:V)))[IsHaarMeasure μ][IsProbabilityMeasure μ]
    (ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν]
    {CA:ℝ}(hCA:0≤CA):
    ∃ δ C:ℝ,0<δ∧0<C∧∀{b:ℝ},0<b→b<δ→
      ∀(B:ℕ→ℤ→ℝ)(eA:ℕ→ℝ),(∀i,0≤eA i)→Tendsto eA atTop (𝓝 0)→
      (∀ᶠ i in atTop,
        let Q:=P.filtered (show 0<n by omega)
        (∀j∈T.F.I i,0≤B i j∧∀t,0<t→t≤b*T.F.r i j→
          (ENNReal.ofReal (P.κ i)*roundVolume n univ)^2*ENNReal.ofReal
          (angularScaleSharpIntegral μ ν w t (sphericalSurfaceMeasure (Q.M i))
            (fun x:S=>T.F.A i j x.val) (physicalSurfaceNormal (Q.M i) (Q.c i)))≤ENNReal.ofReal (B i j))∧
        (∑j∈T.F.I i,B i j)≤(CA*b+eA i)*P.σ i)→
      ∀{ι:Type}[Fintype ι](Φ:ι→ℝ→ℝ),(∀m,ContDiff ℝ ∞ (Φ m))→(∀m,HasCompactSupport (Φ m))→
      (∀s,∑m:ι,(Φ m s)^2≤1)→
      let Q:=P.filtered (show 0<n by omega)
      let weight:=sphericalRadialAreaRatio V n
      let W:ℝ:=(roundVolume n).real univ
      let G i j m:=fun y=>T.F.chi i j y*Φ m (Q.f i y)
      let aCoeff i j m x:=(-P.κ i/(P.σ i*W))*wedgeActualPotential (Q.M i) weight (b*T.F.r i j)
        (shortHaarKernel μ ν w (b*T.F.r i j)) (G i j m) x
      let dCoeff i j m x:=(-P.κ i/(P.σ i*W))•actualCompactLipTrace (Q.M i) (Q.c i) weight (b*T.F.r i j)
        (shortHaarKernel μ ν w (b*T.F.r i j)) (G i j m) (intrinsicTraceGradient (Q.M i) (G i j m)) x
      ∃e:ℕ→ℝ,(∀i,0≤e i)∧Tendsto e atTop (𝓝 0)∧∀ᶠ i in atTop,
        Real.sqrt (∑j∈T.F.I i,∑m:ι,∫x,‖dCoeff i j m x‖^2∂Q.area i)≤C*b+e i ∧
        ∀j∈T.F.I i,∀x:V,‖x‖=1→Real.sqrt (∑m:ι,(aCoeff i j m x)^2)≤C*b:=by
  obtain ⟨d,δT,CT,R₀,A,hd,hδT,hCT,hR₀,hA,hδd,hLip,hOne,hGOne,hSep,hGrow,hT⟩:=profileFrame_tangent T a w hw haw μ ν
  obtain ⟨bW,RW,hbW,hRW,hGW⟩:=angularActual_growth T
  obtain ⟨δK,D,hδK,hD,hKernel⟩:=exists_actualCompactAngularKernel hn μ hw haw ν
  obtain ⟨δN,DN,hδN,hDN,hFinal⟩:=selected_profileLip_trace_and_value (n:=n) hn
  let R:=max R₀ RW
  have hR:0<R:=hR₀.trans_le (le_max_left _ _)
  let δ:=min δT (min bW (min δK δN))
  have hδ:0<δ:=lt_min hδT (lt_min hbW (lt_min hδK hδN))
  let W:ℝ:=(roundVolume n).real univ
  have hW:0<W:=roundVolume_mass_pos n
  let C₁:=Real.sqrt (2*(CT+DN*D^2*R*CA))/W
  let C₂:=D*2*(2:ℝ)^(n-1)*R/W
  let C:=1+C₁+C₂
  have hC₁:0≤C₁:=by dsimp[C₁];positivity
  have hC₂:0≤C₂:=by dsimp[C₂];positivity
  have hC:0<C:=by dsimp[C];linarith
  refine ⟨δ,C,hδ,hC,?_⟩
  intro b hb hbδ B eA heA0 heA hBE ι inst Φ hΦ hΦC hList Q weight W' G aCoeff dCoeff
  have hbT:b<δT:=hbδ.trans_le (min_le_left _ _)
  have hbW':b<bW:=hbδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hbK:b<δK:=hbδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbN:b<δN:=hbδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨eT,heT0,heT,hTE⟩:=hT hb hbT Φ hΦ hΦC hList
  have hE:∀ᶠ i in atTop, T.G.N ≤ i ∧
      (∀j∈T.F.I i,0≤B i j∧∀t,0<t→t≤b*T.F.r i j→
        (ENNReal.ofReal (P.κ i)*roundVolume n univ)^2*ENNReal.ofReal
        (angularScaleSharpIntegral μ ν w t (sphericalSurfaceMeasure (Q.M i))
          (fun x:S=>T.F.A i j x.val) (physicalSurfaceNormal (Q.M i) (Q.c i)))≤ENNReal.ofReal (B i j))∧
      (∑j∈T.F.I i,B i j)≤(CA*b+eA i)*P.σ i ∧
      (∑j∈T.F.I i,∑m:ι,∫x,‖P.κ i•actualCompactLipTangent (Q.M i) weight (b*T.F.r i j)
        (shortHaarKernel μ ν w (b*T.F.r i j)) (G i j m) (intrinsicTraceGradient (Q.M i) (G i j m)) x‖^2
        ∂(Q.area i).restrict (profileFrameO T d i j))≤(CT*b^2+eT i)*(P.σ i)^2:=by
    filter_upwards [eventually_ge_atTop T.G.N,hBE,hTE] with i hN hB hT
    exact ⟨hN,hB.1,hB.2,hT⟩
  obtain ⟨N,hN⟩:=eventually_atTop.mp hE
  let I(i:ℕ):Finset ℤ:=if N ≤ i then T.F.I i else ∅
  let J:Finset ι:=Finset.univ
  let r i j:=if j∈I i then T.F.r i j else (1:ℝ)
  let χ i j (q:V):=if j∈I i then T.F.chi i j q else 0
  let U i j:=if j∈I i then profileFrameU T i j else ∅
  let O i j:=if j∈I i then profileFrameO T d i j else ∅
  let Acut i j(q:V):=if j∈I i then T.F.A i j q else 0
  let B' i j:=if j∈I i then B i j else 0
  have hIncl i : I i⊆T.F.I i:=by dsimp[I];split <;> simp
  have hTail i j (hj:j∈I i):N ≤ i:=by by_contra h; simp[I,h] at hj
  have hr i j:0<r i j:=by
    by_cases h:j∈I i
    · simpa[r,h] using (T.F.scale i j (hIncl i h)).1
    · simp[r,h]
  have hr1 i j:r i j≤1:=by
    by_cases h:j∈I i
    · simpa[r,h] using (T.F.scale i j (hIncl i h)).2
    · simp[r,h]
  have htδ i j:b*r i j<δK:=(mul_le_of_le_one_right hb.le (hr1 i j)).trans_lt hbK
  let K i j:=Classical.choice (hKernel (b*r i j) (mul_pos hb (hr i j)) (htδ i j))
  let k i j:=shortHaarKernel μ ν w (b*r i j)
  have hχLip i j:LipschitzOnWith (⟨A/r i j,div_nonneg (zero_le_one.trans hA) (hr i j).le⟩:ℝ≥0) (χ i j) (unitSphere n):=by
    by_cases h:j∈I i
    · have he : (⟨A/r i j,div_nonneg (zero_le_one.trans hA) (hr i j).le⟩:ℝ≥0)=(A/T.F.r i j).toNNReal:=by
        apply NNReal.eq
        rw [Real.coe_toNNReal _ (div_nonneg (zero_le_one.trans hA) (T.F.scale i j (hIncl i h)).1.le)]
        simp [r,h];rfl
      rw [he,show χ i j=T.F.chi i j by funext q;simp[χ,h]]
      exact hLip i j (hIncl i h)
    · apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simp [χ,h]
      exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
  have hχm i j:Measurable (χ i j):=by by_cases h:j∈I i <;> simp [χ,h,T.F.chi_measurable i j T.Lcpos]
  have hχpos i j q:0≤χ i j q∧χ i j q≤1:=by by_cases h:j∈I i <;> simp [χ,h,T.F.chi_range i j q]
  have hUχ i j q (hq:q∈Q.M i)(hU:q∉U i j):χ i j q=0:=by
    by_cases h:j∈I i
    · by_contra hne
      apply hU
      simp only [U,if_pos h]
      exact Or.inl ⟨(Q.hM i).2.2.1 q hq,by simpa[χ,h] using hne⟩
    · simp[χ,h]
  have hU i j:MeasurableSet (U i j):=by
    by_cases h:j∈I i
    · simp only [U,if_pos h,profileFrameU,projectorVariable_spatialActive]
      exact ((isCompact_unitSphere n).measurableSet.inter
        (measurableSet_eq_fun (T.F.chi_measurable i j T.Lcpos) measurable_const).compl).union (isCompact_unitSphere n).measurableSet.compl
    · simp[U,h]
  have hO i j:MeasurableSet (O i j):=by
    by_cases h:j∈I i
    · simp only [O,if_pos h,profileFrameO,projectorVariable_spatialS]
      exact (isCompact_unitSphere n).measurableSet.inter isClosed_cthickening.measurableSet
    · simp[O,h]
  have hSep' i j x (hx:x∈Q.M i)(hOx:x∉O i j) y (hy:y∈Q.M i)(hUy:y∈U i j):b*r i j≤dist x y:=by
    have h:j∈I i:=by by_contra h;simp[U,h] at hUy
    have hf:=hSep i j (hIncl i h) x hx (by simpa[O,h] using hOx) y hy (by simpa[U,h] using hUy)
    rw[show r i j=T.F.r i j by simp[r,h]]
    exact (mul_le_mul_of_nonneg_right (hbT.le.trans hδd) (T.F.scale i j (hIncl i h)).1.le).trans hf
  have hRow i j x s (hs:0<s)(hsmall:s≤2*b*r i j):
      (Q.area i).restrict (U i j) (ball x s)≤ENNReal.ofReal (((R*P.σ i)/r i j)*s^n)∧
      (Q.area i).restrict (O i j) (ball x s)≤ENNReal.ofReal (((R*P.σ i)/r i j)*s^n):=by
    by_cases h:j∈I i
    · have hℓ:=hGrow hb hbT i j (hIncl i h) x s hs (by simpa[r,h] using hsmall)
      have hB:ENNReal.ofReal (((R₀*P.σ i)/T.F.r i j)*s^n)≤ENNReal.ofReal (((R*P.σ i)/r i j)*s^n):=by
        apply ENNReal.ofReal_le_ofReal
        simp only [r,if_pos h]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (P.hσ i).le) (T.F.scale i j (hIncl i h)).1.le) (pow_nonneg hs.le _)
      exact ⟨(by simpa [U,h] using hℓ.1.trans hB),(by simpa[O,h] using hℓ.2.trans hB)⟩
    · simp [U,O,h]
  have hAm i j:Measurable (Acut i j):=by by_cases h:j∈I i <;> simp[Acut,h,(angularActual_measurable T i j).2.2.1]
  have hAb i j q:0≤Acut i j q∧Acut i j q≤1:=by by_cases h:j∈I i <;> simp[Acut,h,(angularActual_range T i j q).1]
  have hAO i j q (hq:q∈O i j):Acut i j q=1:=by
    have h:j∈I i:=by by_contra h;simp[O,h] at hq
    simpa[Acut,h] using hOne i j (hIncl i h) q (by simpa[O,h] using hq)
  have hAG i j q (hq:q∈Q.M i)(hA:Acut i j q≠1):χ i j q=0:=by
    by_cases h:j∈I i
    · simpa[χ,h] using hGOne i j (hIncl i h) q hq (by simpa[Acut,h] using hA)
    · simp[χ,h]
  have hWG i j x s (hs:0<s)(hst:s≤b*r i j):
      (Q.area i).withDensity (fun y=>ENNReal.ofReal (Acut i j y)) (ball x s)≤ENNReal.ofReal (((R*P.σ i)/r i j)*s^n):=by
    by_cases h:j∈I i
    · have hS:=hGW i (hN i (hTail i j h)).1 j (hIncl i h)
      have hSupp:∀ᵐ q∂surfaceMeasure (Q.M i),q∉angularActualSupport T i j→T.F.A i j q=0:=by
        filter_upwards[ae_restrict_mem (μ:=μHE[n]) (Q.hM i).1.measurableSet] with q hq hnz
        have hz:T.F.Aroot i j q=0:=by by_contra hz;exact hnz ⟨hq,hz⟩
        simp[ActualSpatialCutoffFamily.A,hz]
      have hWgt:=angularGlobal_weighted_restrict (P.hκ i) (T.F.A i j)
        (angularActual_measurable T i j).2.2.1 (fun q=>(angularActual_range T i j q).1) (angularActual_measurable T i j).1 hSupp
      have hL:=hWgt (ball x s)
      change (Q.area i).withDensity (fun y=>ENNReal.ofReal (T.F.A i j y)) (ball x s)≤(Q.area i).restrict (angularActualSupport T i j) (ball x s) at hL
      have hh:=hS.1 x s hs (by
        have hst':s≤b*T.F.r i j:=by simpa[r,h] using hst
        nlinarith [mul_le_mul_of_nonneg_right hbW'.le (T.F.scale i j (hIncl i h)).1.le])
      simp only [Acut,if_pos h]
      refine (hL.trans hh).trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [r,if_pos h]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (P.hσ i).le) (T.F.scale i j (hIncl i h)).1.le) (pow_nonneg hs.le _)
    · simp[Acut,h,withDensity_zero]
  have hB0 i j:0≤B' i j:=by
    by_cases h:j∈I i
    · simpa[B',h] using ((hN i (hTail i j h)).2.1 j (hIncl i h)).1
    · simp[B',h]
  have hSharp i j t (ht:0<t)(htb:t≤b*r i j):
      (ENNReal.ofReal (P.κ i)*roundVolume n univ)^2*ENNReal.ofReal
        (angularScaleSharpIntegral μ ν w t (sphericalSurfaceMeasure (Q.M i))
          (fun x:S=>Acut i j x.val) (physicalSurfaceNormal (Q.M i) (Q.c i)))≤ENNReal.ofReal (B' i j):=by
    by_cases h:j∈I i
    · simpa[Acut,B',h] using ((hN i (hTail i j h)).2.1 j (hIncl i h)).2 t ht (by simpa[r,h] using htb)
    · simp[Acut,B',h,angularScaleSharpIntegral,angularPairCharge]
  have hBsum i:(∑j∈I i,B' i j)≤(CA*b+eA i)*P.σ i:=by
    by_cases hi:N ≤ i
    · rw[show I i=T.F.I i by simp[I,hi]]
      have hEq:(∑j∈T.F.I i,B' i j)=∑j∈T.F.I i,B i j:=by
        apply sum_congr rfl;intro j hj
        have hj':j∈I i:=by simpa[I,hi] using hj
        simp[B',hj']
      rw[hEq];exact (hN i hi).2.2.1
    · simp[I,hi];exact mul_nonneg (add_nonneg (mul_nonneg hCA hb.le) (heA0 i)) (P.hσ i).le
  have hTsum i:(∑j∈I i,∑m∈J,∫x,‖P.κ i•actualCompactLipTangent (Q.M i) weight (b*r i j) (k i j)
      (fun y=>χ i j y*Φ m (Q.f i y)) (intrinsicTraceGradient (Q.M i) (fun y=>χ i j y*Φ m (Q.f i y))) x‖^2∂
      (Q.area i).restrict (O i j))≤(CT*b^2+eT i)*(P.σ i)^2:=by
    by_cases hi:N ≤ i
    · rw[show I i=T.F.I i by simp[I,hi]]
      have hh:=(hN i hi).2.2.2
      convert hh using 1
      apply sum_congr rfl;intro j hj
      have hj':j∈I i:=by simpa[I,hi] using hj
      simp[r,k,χ,O,G,Q,J,hj']
    · simp[I,hi];exact mul_nonneg (add_nonneg (mul_nonneg hCT.le (sq_nonneg _)) (heT0 i)) (sq_nonneg _)
  have hf:=hFinal P I J r hr hr1 a w hw haw (μ:=μ) (ν:=ν)
    hb hbN hD.le hD.le hR.le (zero_le_one.trans hA) hCT.le hCA (fun _ _=>weight) k (fun _ _=>sphericalRadialAreaRatio_pos n)
    (fun i j=>(K i j).t_pi)
    (fun i j t ht hsmall=>(Classical.choice (hKernel t ht (hsmall.trans_lt (htδ i j)))).sharp.ball_measurable)
    (fun i j=>(K i j).radial_integrable) (fun i j=>(K i j).size) (fun i j=>(K i j).deriv)
    O U hO hU χ Φ hχLip hχm hχpos hΦ hList hUχ hSep'
    (fun i j x s hs hsmall=>(hRow i j x s hs hsmall).1) (fun i j x s hs hsmall=>(hRow i j x s hs hsmall).2)
    Acut hAm hAb hAO hAG hWG B' hB0 hSharp eT eA heT0 heA0 heT heA hBsum hTsum
  obtain ⟨e,he0,he,hTrace,hValue⟩:=hf
  refine ⟨e,he0,he,?_⟩
  filter_upwards[eventually_ge_atTop N] with i hi
  constructor
  · have hh:=hTrace i
    dsimp only at hh
    rw[show I i=T.F.I i by simp[I,hi]] at hh
    have hEq:(∑j∈T.F.I i,∑m∈J,∫x,‖(-P.κ i/(P.σ i*W))•actualCompactLipTrace (Q.M i) (Q.c i)
       weight (b*r i j) (k i j) (fun y=>χ i j y*Φ m (Q.f i y))
       (intrinsicTraceGradient (Q.M i) (fun y=>χ i j y*Φ m (Q.f i y))) x‖^2∂Q.area i)=
       (∑j∈T.F.I i,∑m:ι,∫x,‖dCoeff i j m x‖^2∂Q.area i):=by
      apply sum_congr rfl;intro j hj
      have hj':j∈I i:=by simpa[I,hi] using hj
      simp[r,k,χ,dCoeff,G,J,W,W',hj']
    rw[←hEq]
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right (by change C₁≤C; dsimp[C]; linarith only [hC₂]) hb.le) le_rfl)
  · intro j hj x hx
    have hj':j∈I i:=by simpa[I,hi] using hj
    have hh:=hValue i j x hx
    dsimp only at hh
    have hEq:Real.sqrt (∑m∈J,((-P.κ i/(P.σ i*W))*wedgeActualPotential (Q.M i) weight (b*r i j) (k i j)
       (fun y=>χ i j y*Φ m (Q.f i y)) x)^2)=Real.sqrt (∑m:ι,(aCoeff i j m x)^2):=by
      simp[r,k,χ,aCoeff,G,J,W,W',hj']
    rw[←hEq]
    exact hh.trans (mul_le_mul_of_nonneg_right (by change C₂≤C; dsimp[C]; linarith only [hC₁]) hb.le)
end YauGap.Rotation
