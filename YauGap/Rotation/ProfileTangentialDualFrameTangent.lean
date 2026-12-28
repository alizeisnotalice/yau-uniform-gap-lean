module
public import YauGap.Rotation.ProfileTangentialDualFrameLeading
public import YauGap.Rotation.ExponentialCompactActualBundle
public import YauGap.Sampling.LocalRadialCancellationCutoff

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

/-- The entire tangential estimate for the actual selected spatial
frame and the actual short-Haar kernel. The leading constant precedes
the finite profile list; only the error and tail depend on that list. -/
theorem profileFrame_tangent (T:ActualSelectedSamplingFrame P hn)
    (a:S)(w:V)(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (μ:Measure (orthogonalStabilizer (0:V)))[IsHaarMeasure μ][IsProbabilityMeasure μ]
    (ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν]:
    ∃ d δ CT R A:ℝ,0<d∧0<δ∧0<CT∧0<R∧1≤A∧δ≤d∧
      (∀i j,j∈T.F.I i→LipschitzOnWith ((A/T.F.r i j).toNNReal) (T.F.chi i j) (unitSphere n))∧
      (∀i j,j∈T.F.I i→∀q∈profileFrameO T d i j,T.F.A i j q=1)∧
      (∀i j,j∈T.F.I i→∀q∈(P.filtered (show 0<n by omega)).M i,T.F.A i j q≠1→T.F.chi i j q=0)∧
      (∀i j,j∈T.F.I i→∀x∈(P.filtered (show 0<n by omega)).M i,x∉profileFrameO T d i j→
        ∀y∈(P.filtered (show 0<n by omega)).M i,y∈profileFrameU T i j→d*T.F.r i j≤dist x y)∧
      (∀{b:ℝ},0<b→b<δ→∀i j,j∈T.F.I i→∀ x s,0<s→s≤2*b*T.F.r i j→
        ((P.filtered (show 0<n by omega)).area i).restrict (profileFrameU T i j) (ball x s)≤ENNReal.ofReal (((R*P.σ i)/T.F.r i j)*s^n)∧
        ((P.filtered (show 0<n by omega)).area i).restrict (profileFrameO T d i j) (ball x s)≤ENNReal.ofReal (((R*P.σ i)/T.F.r i j)*s^n))∧
      ∀{b:ℝ},0<b→b<δ→∀ {ι:Type*}[Fintype ι]
      (Φ:ι→ℝ→ℝ),(∀m,ContDiff ℝ ∞ (Φ m))→(∀m,HasCompactSupport (Φ m))→
      (∀s,∑m:ι,(Φ m s)^2≤1)→
      let Q:=P.filtered (show 0<n by omega)
      let weight:=sphericalRadialAreaRatio V n
      let G i j m:=fun y=>T.F.chi i j y*Φ m (Q.f i y)
      ∃ e:ℕ→ℝ,(∀i,0≤e i)∧Tendsto e atTop (𝓝 0)∧∀ᶠ i in atTop,
      (∑j∈T.F.I i,∑m:ι,∫x,‖P.κ i•actualCompactLipTangent (Q.M i) weight (b*T.F.r i j)
        (shortHaarKernel μ ν w (b*T.F.r i j)) (G i j m) (intrinsicTraceGradient (Q.M i) (G i j m)) x‖^2
        ∂(Q.area i).restrict (profileFrameO T d i j))≤(CT*b^2+e i)*(P.σ i)^2:=by
  obtain ⟨d,g,R,B,F,A,hd,hdSmall,hg,hR,hB,hF,hA,hMe,hLip,hSupp,hOverlap,hZero,hSep,hGrowth,hOne,hGOne,hEnergy,hGrad⟩:=profileFrame_patch T
  obtain ⟨δK,D,hδK,hD,hKernel⟩:=exists_actualCompactAngularKernel hn μ hw haw ν
  obtain ⟨Vc,hVc,hBall⟩:=profileFrame_sphereBall_growth n
  obtain ⟨B₀,hB₀,hDer⟩:=localCancellation_transition_deriv_bound
  obtain ⟨K₀,K₁,hK₀,hK₁,hLead⟩:=profileFrame_leading_budget T
  let δ:=min δK (min (g/4) (min d (1/2)))
  have hδ:0<δ:=lt_min hδK (lt_min (by positivity) (lt_min hd (by norm_num)))
  let CT:=1+3*(((3*(n:ℝ)+3)*D)^2*(2*(2:ℝ)^(n-1))^2*R^2)*K₀+
      3*((3*D)^2*(4*(2:ℝ)^(n-1))^2*R^2)*K₁
  have hCT:0<CT:=by dsimp[CT];positivity
  refine ⟨d,δ,CT,R,A,hd,hδ,hCT,hR,hA,?_,hLip,hOne,hGOne,hSep,?_,?_⟩
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · intro b hb hbδ i j hj x s hs hsmall
    have hbg:b<g/4:=hbδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact hGrowth i j hj x s hs (by nlinarith [mul_le_mul_of_nonneg_right hbg.le (T.F.scale i j hj).1.le])
  intro b hb hbδ ι inst Φ hΦ hC hList Q weight G
  obtain ⟨L,L',C,hC0,hL,hL',hDΦ,hLBD,hΦBD⟩:=profileFrame_profileConstants Φ hΦ hC
  let J:Finset ι:=Finset.univ
  have hLeadEv:=hLead J Φ hΦ hList
  obtain ⟨N,hN⟩:=eventually_atTop.mp hLeadEv
  let I(i:ℕ):Finset ℤ:=if N ≤ i then T.F.I i else ∅
  let r i j:=if j∈I i then T.F.r i j else (1:ℝ)
  let χ i j (q:V):=if j∈I i then T.F.chi i j q else 0
  let U i j:=if j∈I i then profileFrameU T i j else ∅
  let O i j:=if j∈I i then profileFrameO T d i j else ∅
  let S₀ i j:=if j∈I i then profileFrameS T d i j else ∅
  have hIncl i : I i⊆T.F.I i:=by dsimp[I];split <;> simp
  have hr i j:0<r i j:=by
    by_cases h:j∈I i
    · simpa [r,h] using (T.F.scale i j (hIncl i h)).1
    · simp[r,h]
  have hr1 i j:r i j≤1:=by
    by_cases h:j∈I i
    · simpa [r,h] using (T.F.scale i j (hIncl i h)).2
    · simp[r,h]
  have hbg:b<g/4:=hbδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hbhalf:b<1/2:=hbδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have htδ i j:b*r i j<δK:=((mul_le_of_le_one_right hb.le (hr1 i j)).trans_lt hbδ).trans_le (min_le_left _ _)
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
  have hUχ i j q (hq:q∉U i j):χ i j q=0:=by
    by_cases h:j∈I i
    · simpa [χ,h] using hZero i j q (by simpa [U,h] using hq)
    · simp [χ,h]
  have hU i j:MeasurableSet (U i j):=by by_cases h:j∈I i <;> simp [U,h,(hMe i j).1]
  have hO i j:MeasurableSet (O i j):=by by_cases h:j∈I i <;> simp [O,h,(hMe i j).2.1]
  have hS i j:IsOpen (S₀ i j):=by by_cases h:j∈I i <;> simp [S₀,h,(hMe i j).2.2]
  have hSS i j:closure {x∈unitSphere n|χ i j x≠0}⊆S₀ i j:=by
    by_cases h:j∈I i
    · simpa [χ,S₀,h] using hSupp i j (hIncl i h)
    · simp [χ,S₀,h]
  have hOvl i q (hq:q∈unitSphere n):((I i).filter fun j=>q∈S₀ i j).card≤13:=by
    refine (Finset.card_le_card (show (I i).filter (fun j=>q∈S₀ i j)⊆
      (T.F.I i).filter (fun j=>q∈profileFrameS T d i j) from ?_)).trans (hOverlap i q)
    intro j hj
    obtain ⟨hjI,hjq⟩:=Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hIncl i hjI,by simpa [S₀,hjI] using hjq⟩
  have hGrow i j x s (hs:0<s)(hsmall:s≤2*b*r i j):
      (Q.area i).restrict (U i j) (ball x s)≤ENNReal.ofReal (((R*P.σ i)/r i j)*s^n)∧
      (Q.area i).restrict (O i j) (ball x s)≤ENNReal.ofReal (((R*P.σ i)/r i j)*s^n):=by
    by_cases h:j∈I i
    · simpa [U,O,r,h] using hGrowth i j (hIncl i h) x s hs (by
        have hs':s≤2*b*T.F.r i j:=by simpa [r,h] using hsmall
        nlinarith [mul_le_mul_of_nonneg_right hbg.le (T.F.scale i j (hIncl i h)).1.le])
    · simp [U,O,r,h]
  have hBand i j m s q (hq:q∈region (Q.M i) (Q.c i) s)(hqS:q∈S₀ i j):
      |deriv (Φ m) ((Q.B i).chambers s q)|≤C*(1+B)∧
      ‖roundGradient (deriv (Φ m)∘(Q.B i).chambers s) q‖≤C*(1+B)/r i j:=by
    have h:j∈I i:=by by_contra hh;simp[S₀,hh] at hqS
    have hG:=hGrad i j (hIncl i h) s q (by simpa[S₀,h] using hqS) hq
    have hC':C≤C*(1+B):=by nlinarith [mul_nonneg hC0.le hB.le]
    refine ⟨(hΦBD m _).trans hC',?_⟩
    rw [YauGap.Normal.roundGradient_comp ((ContDiff.deriv' (by simpa using hΦ m):ContDiff ℝ ∞ (deriv (Φ m))).differentiable (by simp))
      (((Q.B i).smooth s).differentiable (by simp)),norm_smul]
    have hD':‖deriv (deriv (Φ m)) ((Q.B i).chambers s q)‖≤C:=(hDΦ m _).trans (hLBD m)
    have hh:=mul_le_mul hD' hG.2 (norm_nonneg _) hC0.le
    change _≤C*(1+B)/r i j
    rw[show r i j=T.F.r i j by simp[r,h]]
    exact hh.trans (by apply (le_div_iff₀ (T.F.scale i j (hIncl i h)).1).mpr; field_simp [(T.F.scale i j (hIncl i h)).1.ne']; nlinarith)
  let K:=4*C^2*(J.card:ℝ)*F
  have hK:0≤K:=by dsimp[K];positivity
  have hWs i:(∑j∈I i,∑m∈J,∫y,‖(deriv (Φ m) (Q.f i y)*χ i j y)•surfaceGradient (Q.M i) (Q.f i) y‖^2∂(Q.area i).restrict (U i j))≤K:=by
    by_cases hi:N ≤ i
    · rw [show I i=T.F.I i by simp[I,hi]]
      have hh:=profileFrame_derivative_budget T d hF hEnergy J Φ hΦ hC0.le hΦBD i
      convert hh using 1
      apply sum_congr rfl;intro j hj
      have hj':j∈I i:=by simpa[I,hi] using hj
      simp [χ,U,hj',Q]
    · simp [I,hi,hK]
  have hGs i:(∑j∈I i,∑m∈J,∫y,‖χ i j y*Φ m (Q.f i y)‖^2∂(Q.area i).restrict (U i j))≤K₀:=by
    by_cases hi:N ≤ i
    · rw[show I i=T.F.I i by simp[I,hi]]
      have hh:=(hN i hi).1
      convert hh using 1
      apply sum_congr rfl;intro j hj
      have hj':j∈I i:=by simpa[I,hi] using hj
      simp [χ,U,hj',Q]
    · simp [I,hi,hK₀.le]
  have hUs i:(∑j∈I i,∑m∈J,∫y,‖Φ m (Q.f i y)•intrinsicTraceGradient (Q.M i) (χ i j) y‖^2∂(Q.area i).restrict (U i j))≤K₁:=by
    by_cases hi:N ≤ i
    · rw[show I i=T.F.I i by simp[I,hi]]
      have hh:=(hN i hi).2
      convert hh using 1
      apply sum_congr rfl;intro j hj
      have hj':j∈I i:=by simpa[I,hi] using hj
      simp [χ,U,hj',Q]
    · simp [I,hi,hK₁.le]
  have hh:=selected_profileLipTangent_grouped P hn I J r hr hr1 hb (fun i j=>(K i j).t_pi)
    hD.le hD.le hB₀.le hVc.le (zero_le_one.trans hA) (by positivity : 0≤C*(1+B)) hR hDer
    (fun _ _=>weight) k (fun _ _=>sphericalRadialAreaRatio_pos n)
    (fun i j=>(K i j).radial_integrable) (fun i j=>(K i j).size)
    (fun i j l hl=>((K i j).deriv l hl).trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hD.le (edgeWeight_le_one n (div_nonneg hl.1.le (mul_pos hb (hr i j)).le))) (pow_nonneg hl.1.le _)))
    O U S₀ hO hU hS (fun i j x=>hBall x _ (mul_pos hb (hr i j)) ((mul_le_of_le_one_right hb.le (hr1 i j)).trans hbhalf.le))
    χ hχLip hχm (fun i j q=>(hχpos i j q).1)
    (fun i j q hq=>by rw[abs_of_nonneg (hχpos i j q).1];exact (hχpos i j q).2.trans hA)
    13 hSS hOvl Φ hΦ L L' hL hL' hDΦ hBand hUχ
    (fun i j x s hs hsmall=>(hGrow i j x s hs hsmall).1)
    (fun i j x s hs hsmall=>(hGrow i j x s hs hsmall).2)
    hK hK₀.le hK₁.le hWs hGs hUs
  obtain ⟨e,he0,he,hConclusion⟩:=hh
  refine ⟨e,he0,he,?_⟩
  filter_upwards [eventually_ge_atTop N] with i hi
  have h:=hConclusion i
  dsimp only at h
  rw[show I i=T.F.I i by simp[I,hi]] at h
  have hEq:(∑j∈T.F.I i,∑m∈J,∫x,‖P.κ i•actualCompactLipTangent (Q.M i) weight (b*r i j)
    (k i j) (fun y=>χ i j y*Φ m (Q.f i y)) (intrinsicTraceGradient (Q.M i) (fun y=>χ i j y*Φ m (Q.f i y))) x‖^2
    ∂(Q.area i).restrict (O i j))=
    (∑j∈T.F.I i,∑m:ι,∫x,‖P.κ i•actualCompactLipTangent (Q.M i) weight (b*T.F.r i j)
      (shortHaarKernel μ ν w (b*T.F.r i j)) (G i j m) (intrinsicTraceGradient (Q.M i) (G i j m)) x‖^2
      ∂(Q.area i).restrict (profileFrameO T d i j)):=by
    apply sum_congr rfl;intro j hj
    have hj':j∈I i:=by simpa[I,hi] using hj
    simp[r,k,χ,O,G,J,hj']
  rw[←hEq]
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  dsimp[CT]
  nlinarith [sq_nonneg b]
end YauGap.Rotation
