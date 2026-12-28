module
public import YauGap.Rotation.IncrementAngularGroupedAlgebra
public import YauGap.Rotation.IncrementAngularCutoffGrowth

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling YauGap.Normalization YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators Classical
namespace YauGap.Rotation
variable {n:ℕ}{Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}{P:SelectedPhysicalData Ms hMs}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 3000000

/-- The actual uniform angular increment majorization on the same
selected finite spatial family. The direct signed-error budget is
linear in b, rather than requiring a premature angular projector. -/
theorem angularIncrement_actual_Inc (T:ActualSelectedSamplingFrame P hn)
    (μ:Measure G)[IsHaarMeasure μ][IsProbabilityMeasure μ]
    (hP:∃ CP:ℝ,0<CP∧∀ᶠ i in atTop,
      ∑j∈T.F.I i,(T.F.r i j*angularIncrementPScore T i j (fun _=>1))^2≤CP*P.σ i^2)
    (hQ:Tendsto (fun i=>(∑j∈T.F.I i,(angularIncrementTensorScore T i j (fun _=>1))^2)/P.σ i) atTop (𝓝 0))
    (hError:∀ C:ℝ,0<C→∃ CE bE:ℝ,0<CE∧0<bE∧∀ b,0<b→b≤bE→
      ∃ E:ℕ→ℤ→ℝ,(∀i j,0≤E i j)∧
      (∀ᶠ i in atTop,∀j∈T.F.I i,∀ (β:SmoothSphereTests n)(c:ℝ),
        IncrementComponentTest (b*T.F.r i j) C β c→∀ a z:Fin (n+2),
          incrementErrorValue (n:=n) ((P.filtered (show 0<n by omega)).M i) ((P.filtered (show 0<n by omega)).c i)
            (fun x:S=>angularIncrementSelectedErr T i j (fun _=>1) x) β a z≤E i j)∧
      (∀ᶠ i in atTop,∑j∈T.F.I i,(E i j)^2≤CE*b*P.σ i)):
    ∃ C b0:ℝ,0<C∧0<b0∧∀b,0<b→b≤b0→
      ∃ Inc:ℕ→ℤ→ℝ,∃ e:ℕ→ℝ,(∀i j,0≤Inc i j)∧(∀i,0≤e i)∧Tendsto e atTop (𝓝 0)∧
      (∀ᶠ i in atTop,∀j∈T.F.I i,∀ (L:ℝ≥0)(hA:LipschitzOnWith L (T.F.A i j) (unitSphere n)),
        ∀ (t:ℝ)[IsProbabilityMeasure (shortHaarProbability μ t)],0<t→t≤b*T.F.r i j→
        let Q:=P.filtered (show 0<n by omega)
        (Q.κ i*W)^2*incrementTensorEnergy (shortHaarProbability μ t)
          (actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega)
            (actualLipschitzGraph (Q.hM i) (Q.hc i) (T.F.A i j) hA))≤Inc i j)∧
      (∀ᶠ i in atTop,∑j∈T.F.I i,Inc i j≤(C*b+e i)*P.σ i):=by
  obtain ⟨CP,hCP,hP⟩:=hP
  obtain ⟨CG,hCG,hScores⟩:=angularActual_source_scores T
  obtain ⟨g,Mass,hg,hMass,hGrowth⟩:=angularActual_growth T
  let η:=min g (1/8)
  have hη:0<η:=lt_min hg (by norm_num)
  have hηg:6*η≤6*g:=mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have hg6:0<6*g:=by positivity
  have hη1:η≤1/8:=min_le_right _ _
  let Q:=P.filtered (show 0<n by omega)
  have hGrow:∀i j,j∈T.F.I i→∀q∈angularActualSupport T i j,
      ∀l,0<l→l≤(6*g)*T.F.r i j→Q.area i (ball q l)≤ENNReal.ofReal (Mass*(P.σ i/T.F.r i j)*l^n):=by
    intro i j hj q hq l hl hlb
    have hi:T.G.N ≤ i :=by by_contra h;simp [ActualSpatialCutoffFamily.I,h] at hj
    have h:=(hGrowth i hi j hj).2 q hq l hl hlb
    refine h.trans_eq ?_
    congr 1
    change Mass*Q.σ i/T.F.r i j*l^n=Mass*(P.σ i/T.F.r i j)*l^n
    rw[show Q.σ i=P.σ i from rfl]
    ring
  obtain ⟨Ct,K,bH,hCt,hK,hbH,hbH1,hLaw,hHaar⟩:=angularIncrement_haar_physical T μ
    (d:=1) (g:=6*g) (Mass:=Mass) (η:=η) (by norm_num) hg6 hMass hη hηg hη1 hGrow
  obtain ⟨CE,bE,hCE,hbE,hError⟩:=hError Ct hCt
  let b₀:=min bH bE
  have hb₀:0<b₀:=lt_min hbH hbE
  have hW:0<W:=roundVolume_mass_pos n
  let C:=W^2*(6*K^2*(CG+CG+CE))
  have hC:0<C:=by dsimp[C];positivity
  refine ⟨C,b₀,hC,hb₀,?_⟩
  intro b hb hbb
  have hbH':b≤bH:=hbb.trans (min_le_left _ _)
  have hb1:b≤1:=hbH'.trans hbH1
  obtain ⟨E,hE,hErr,hEbound⟩:=hError b hb (hbb.trans (min_le_right _ _))
  let Gs i j:=angularIncrementSourceScore T i j (fun _=>1)
  let Js i j:=angularIncrementLeadScore T i j (fun _=>1)
  let Ps i j:=angularIncrementPScore T i j (fun _=>1)
  let Ds i j:=angularIncrementDerivScore T i j (fun _=>1)
  let Qs i j:=angularIncrementTensorScore T i j (fun _=>1)
  let R i j:=(K*(b*Real.sqrt (P.σ i)*Gs i j+Real.sqrt (P.σ i*b)*Js i j+
      b*T.F.r i j*Ps i j+b*T.F.r i j*Ds i j+Qs i j+E i j))^2
  let Inc i j:=W^2*R i j
  have hD0:=angularIncrement_derivative_T_small T (fun _=>1)
    (show LipschitzWith 0 (fun _:ℝ=>(1:ℝ)) from LipschitzWith.const _) (fun _=>by norm_num)
  have hD:Tendsto (fun i=>(∑j∈T.F.I i,(T.F.r i j*Ds i j)^2)/P.σ i) atTop (𝓝 0):=by
    apply hD0.congr
    intro i
    dsimp only
    apply congrArg (fun z:ℝ=>z/P.σ i)
    apply Finset.sum_congr rfl
    intro j hj
    unfold Ds angularIncrementDerivScore
    rw[mul_pow,Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _),←integral_const_mul]
    congr 1
    funext q
    ring
  obtain ⟨e,he,hTe,hR⟩:=angularIncrement_grouped_algebra T.F.I P.σ P.hσ P.sigma_zero hb.le hb1 hK.le hCG.le hCG.le hCP.le hCE.le
    T.F.r Gs Js Ps Ds Qs E R (hScores.mono fun _ h=>h.1) (hScores.mono fun _ h=>h.2) hP hD hQ hEbound
    (Eventually.of_forall fun i j hj=>le_rfl)
  refine ⟨Inc,fun i=>W^2*e i,fun _ _=>by dsimp[Inc,R];positivity,fun i=>mul_nonneg (sq_nonneg W) (he i),
      by simpa using hTe.const_mul (W^2),?_,?_⟩
  · filter_upwards[hErr] with i hi
    intro j hj L hA t htLaw ht htr
    let r:=T.F.r i j
    have hr:0<r:=(T.F.scale i j hj).1
    let u:=t/r
    have hu:0<u:=div_pos ht hr
    have hub:u≤b:=(div_le_iff₀ hr).mpr htr
    have hut:u*r=t:=div_mul_cancel₀ _ hr.ne'
    have hΦ:ContDiff ℝ ∞ (fun _:ℝ=>(1:ℝ)):=contDiff_const
    let A:=Classical.choice (exists_angularIncrementGraph T hj (fun _=>1) hΦ
      (show LipschitzWith 0 (fun _:ℝ=>(1:ℝ)) from LipschitzWith.const _) (fun _=>by norm_num))
    have htLaw':IsProbabilityMeasure (shortHaarProbability μ (u*T.F.r i j)):=by
      change IsProbabilityMeasure (shortHaarProbability μ (u*r))
      rwa[hut]
    have h:=hHaar u hu (hub.trans hbH') hj _ hΦ A (E i j) (hE i j)
      (fun β c hβ a z=>hi j hj β c (increment_component_test_mono (mul_nonneg hu.le hr.le)
        (mul_le_mul_of_nonneg_right hub hr.le) hCt.le hβ) a z) htLaw'
    have hScaled:=A.tensor_A_smul hA
    dsimp only at hScaled
    have hHaarBound:=h
    dsimp only at hHaarBound
    rw[hScaled,incrementTensorEnergy_smul_actual,incrementTensorEnergy_eq_fixed] at hHaarBound
    rw[show u*T.F.r i j=t from hut] at hHaarBound
    dsimp only
    rw[incrementTensorEnergy_eq_fixed]
    have hNon:0≤K*(u*Real.sqrt (P.σ i)*Gs i j+Real.sqrt (P.σ i*u)*Js i j+
      u*r*Ps i j+u*r*Ds i j+Qs i j+E i j):=by
      have hG:0≤Gs i j:=Real.sqrt_nonneg _
      have hJ:0≤Js i j:=Real.sqrt_nonneg _
      have hP:0≤Ps i j:=Real.sqrt_nonneg _
      have hD:0≤Ds i j:=Real.sqrt_nonneg _
      have hQ:0≤Qs i j:=Real.sqrt_nonneg _
      have hE0:=hE i j
      positivity
    have hMono: (K*(u*Real.sqrt (P.σ i)*Gs i j+Real.sqrt (P.σ i*u)*Js i j+
      u*r*Ps i j+u*r*Ds i j+Qs i j+E i j))^2≤R i j:=by
      have hG:0≤Gs i j:=Real.sqrt_nonneg _
      have hJ:0≤Js i j:=Real.sqrt_nonneg _
      have hP:0≤Ps i j:=Real.sqrt_nonneg _
      have hD:0≤Ds i j:=Real.sqrt_nonneg _
      have hQ:0≤Qs i j:=Real.sqrt_nonneg _
      apply pow_le_pow_left₀ hNon _ 2
      change K*(u*Real.sqrt (P.σ i)*Gs i j+Real.sqrt (P.σ i*u)*Js i j+u*r*Ps i j+u*r*Ds i j+Qs i j+E i j) ≤ K*(b*Real.sqrt (P.σ i)*Gs i j+Real.sqrt (P.σ i*b)*Js i j+b*r*Ps i j+b*r*Ds i j+Qs i j+E i j)
      gcongr
      exact (P.hσ i).le
    have hMono' : (K*(u*Real.sqrt (P.σ i)*Gs i j+Real.sqrt (P.σ i*u)*Js i j+t*Ps i j+t*Ds i j+Qs i j+E i j))^2≤R i j:=by
      rw[←hut]
      exact hMono
    have hv:=mul_le_mul_of_nonneg_left (hHaarBound.trans hMono') (sq_nonneg W)
    simpa only [Inc,mul_pow, mul_assoc,mul_left_comm,mul_comm] using hv
  · filter_upwards[hR] with i hi
    have hσ:=P.hσ i
    have h:=mul_le_mul_of_nonneg_left ((div_le_iff₀ hσ).mp hi) (sq_nonneg W)
    change (∑j∈T.F.I i, W^2*R i j)≤(C*b+W^2*e i)*P.σ i
    rw[←Finset.mul_sum]
    exact h.trans_eq (by dsimp[C];ring)
end YauGap.Rotation
