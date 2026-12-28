module
public import YauGap.Limit.ActualSamplingFrameTraceScalar
public import YauGap.Limit.ActualSamplingFrameVolume
public import YauGap.Limit.ActualSamplingFrameMean
public import YauGap.Rotation.ProjectedGradientDistanceTransport

@[expose] public noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling YauGap.Normalization
namespace YauGap.Limit
variable {n:ℕ}{M:ℕ→Set (LocalAmbient n)}{hM:∀i,Hypersurface (M i)}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G₀" => orthogonalStabilizer (0:V)
local notation "vol" => sphereVolume n

/-- Actual angular supremum input (5.4), with the same normalization
and density cutoff. This is a separate quantitative statement of
angular normal energy, not the sampling conclusion. -/
def ActualSamplingFrameAngular
    {P:SelectedPhysicalData M hM}{hn:2≤n}(T:ActualSelectedSamplingFrame P hn)
    (μ:Measure G₀){a:S}(ν:Measure (orthogonalStabilizer (a:V)))(w:V):Prop:=
    ∃CA bA:ℝ,0≤CA∧0<bA∧∀b,0<b→b≤bA→
      ∃(B:ℕ→ℤ→ℝ)(eA:ℕ→ℝ),(∀i,0≤eA i)∧Tendsto eA atTop (𝓝 0)∧
        ∀ᶠ i in atTop,
          let Q:=P.filtered (show 0<n by omega)
          (∀j∈T.F.I i,0≤B i j∧∀t,0<t→t≤b*T.F.r i j→
            (ENNReal.ofReal (P.κ i)*roundVolume n univ)^2*ENNReal.ofReal
            (angularScaleSharpIntegral μ ν w t (sphericalSurfaceMeasure (Q.M i))
              (fun x:S=>T.F.A i j x.val) (physicalSurfaceNormal (Q.M i) (Q.c i)))≤ENNReal.ofReal (B i j))∧
          (∑j∈T.F.I i,B i j)≤(CA*b+eA i)*P.σ i

/-- Actual first-line Haar Hessian estimate for each fixed list, with
the uniform leading constant chosen before that list. -/
def ActualSamplingFrameIncrement
    {P:SelectedPhysicalData M hM}{hn:2≤n}{T:ActualSelectedSamplingFrame P hn}
    {μ:Measure G₀}[IsProbabilityMeasure μ]{a:S}{ν:Measure (orthogonalStabilizer (a:V))}{w:V}
    (D:ActualSelectedSamplingKernelData T μ ν w):Prop:=
    ∃Cinc bI:ℝ,0≤Cinc∧0<bI∧bI≤D.b₀∧
      ∀ (b:ℝ)(hb:0<b)(hbb:b≤D.b₀),b≤bI→∀
      (J:Finset ℝ)(φ:ℝ→ℝ→ℝ)
      (hφ:∀m∈J,ContDiff ℝ ∞ (φ m)∧HasCompactSupport (φ m)∧∀u,0≤φ m u)
      (hSq:∀u,∑m∈J,φ m u^2≤1),
      let F:=D.family b hb hbb J φ hφ hSq
      letI:IsProbabilityMeasure F.μ := (inferInstance : IsProbabilityMeasure μ)
      ∃e:ℕ→ℝ,Tendsto e atTop (𝓝 0)∧∀ᶠ i in atTop,
        (∑j:F.Index i,F.increment i j)≤Cinc*b+e i

/-- Actual finite-list Hodge α value and exterior energies. Only
boundedness is required, not convergence or any sampling inequality. -/
def ActualSamplingFrameAlpha
    {P:SelectedPhysicalData M hM}{hn:2≤n}{T:ActualSelectedSamplingFrame P hn}
    {μ:Measure G₀}{a:S}{ν:Measure (orthogonalStabilizer (a:V))}{w:V}
    (D:ActualSelectedSamplingKernelData T μ ν w):Prop:=
    ∃bP:ℝ,0<bP∧bP≤D.b₀∧
      ∀(b:ℝ)(hb:0<b)(hbb:b≤D.b₀),b≤bP→∀
      (J:Finset ℝ)(φ:ℝ→ℝ→ℝ)
      (hφ:∀m∈J,ContDiff ℝ ∞ (φ m)∧HasCompactSupport (φ m)∧∀u,0≤φ m u)
      (hSq:∀u,∑m∈J,φ m u^2≤1),
      let F:=D.family b hb hbb J φ hφ hSq
      ∃B:ℝ,0≤B∧(∀ᶠ i in atTop,P.σ i*(∫x,‖actualProductForm (F.coefficient i) (F.volumeFactor i) x‖^2∂vol)≤B)∧
        (∀ᶠ i in atTop,P.σ i*(∫x,actualProductExteriorEnergy (F.coefficient i) (F.volumeFactor i) x∂vol)≤B)

set_option maxHeartbeats 5000000
/-- Final finite-profile scalar assembly, with actual sign, normalizing
constant and exact trace/volume decomposition. The only three inputs
are the independent first-line, angular and Hodge energy bounds. -/
theorem actualSamplingFrame_compose
    {P:SelectedPhysicalData M hM}{hn:2≤n}(T:ActualSelectedSamplingFrame P hn)
    (μ:Measure G₀)[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {a:S}(ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {w:V}(D:ActualSelectedSamplingKernelData T μ ν w)
    (hAng:ActualSamplingFrameAngular T μ ν w)
    (hInc:ActualSamplingFrameIncrement D)(hAlpha:ActualSamplingFrameAlpha D):
    ActualProfileSamplingEstimate (P.filtered (show 0<n by omega)) μ T.F.I T.F.r T.F.chi:=by
  obtain ⟨CA,bA,hCA,hbA,hA⟩:=hAng
  obtain ⟨Cinc,bI,hCinc,hbI,hbID,hI⟩:=hInc
  obtain ⟨bP,hbP,hbPD,hP⟩:=hAlpha
  obtain ⟨δ,C,hδ,hC,hTV⟩:=actualSamplingFrame_trace_value T μ ν D hCA
  obtain ⟨Ctr,Cpot,hCtr,hCpot,hTS⟩:=actualSamplingFrame_trace_scalar T D
  obtain ⟨Cvol,hCvol,hV⟩:=actualSamplingFrame_volume_uniform T D
  obtain ⟨Cmean,hCmean,hMean⟩:=actualSamplingFrame_mean_uniform T D
  let b₀:=min (δ/2) (min bA (min bI bP))
  have hb₀:0<b₀:=lt_min (half_pos hδ) (lt_min hbA (lt_min hbI hbP))
  let K:=Cinc/(2*(n:ℝ))+2*(Ctr*C)/(n:ℝ)+Cvol+Cpot*C+Cmean/(n:ℝ)
  have hK:0≤K:=by dsimp [K];positivity
  refine ⟨K,b₀,hK,hb₀,?_⟩
  intro b hb hbb J φ hφ hSq
  have hbδ:b<δ:=hbb.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hbA':b≤bA:=hbb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbI':b≤bI:=hbb.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbP':b≤bP:=hbb.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hbbD:b≤D.b₀:=hbI'.trans hbID
  let F:=D.family b hb hbbD J φ hφ hSq
  letI:IsProbabilityMeasure F.μ := (inferInstance : IsProbabilityMeasure μ)
  letI:IsHaarMeasure F.μ := (inferInstance : IsHaarMeasure μ)
  letI:IsMulRightInvariant F.μ := (inferInstance : IsMulRightInvariant μ)
  letI:IsProbabilityMeasure F.ν := (inferInstance : IsProbabilityMeasure ν)
  letI:IsHaarMeasure F.ν := (inferInstance : IsHaarMeasure ν)
  letI:IsMulLeftInvariant F.ν := (inferInstance : IsMulLeftInvariant ν)
  obtain ⟨B,eA,heA0,heA,hBE⟩:=hA b hb hbA'
  obtain ⟨e,he0,he,hTraceValue⟩:=hTV b hb hbbD hbδ B eA heA0 heA hBE J φ hφ hSq
  obtain ⟨hTrace,hPot,hGrad,Bval,hBval,hSize⟩:=hTS b hb hbbD J φ hφ hSq hC.le e he0 he hTraceValue
  obtain ⟨hOver,hBand,hUnrot,Bcut,hBcut,hCutG,hCutV⟩:=actualSamplingFrame_basic T D b hb hbbD J φ hφ hSq
  obtain ⟨eInc,heInc,hIn⟩:=hI b hb hbbD hbI' J φ hφ hSq
  obtain ⟨Bα,hBα,hBulk,hExt⟩:=hP b hb hbbD hbP' J φ hφ hSq
  let B₀:=Bcut+Bα+(C*b+1)^2
  have hB₀:0≤B₀:=by dsimp [B₀];positivity
  have hn0:0<n:=by omega
  have hMain:=F.selected_mainpair P hn0 rfl hBval hB₀ (4*J.card)
    (fun i x _=>hOver i x) (fun i x hx j h=>hBand i x hx j h)
    (fun i x hx j h=>hSize i j x hx h)
    (hCutG.mono fun i hi=>hi.trans (by dsimp[B₀];nlinarith only [hBα,sq_nonneg (C*b+1)]))
    (hCutV.mono fun i hi=>hi.trans (by dsimp[B₀];nlinarith only [hBα,sq_nonneg (C*b+1)]))
    (hGrad.mono fun i hi=>hi.trans (by dsimp[B₀];linarith))
    (hBulk.mono fun i hi=>hi.trans (by dsimp[B₀];nlinarith only [hBcut,sq_nonneg (C*b+1)]))
    (hExt.mono fun i hi=>hi.trans (by dsimp[B₀];nlinarith only [hBcut,sq_nonneg (C*b+1)]))
  exact F.fixed_sampling (hbbD.trans (D.bsmall.trans (by norm_num))) hCinc
    (mul_nonneg hCtr hC.le) hCvol (mul_nonneg hCpot hC.le) hCmean
    hMain hUnrot eInc (fun i=>Ctr*e i) heInc (by simpa using he.const_mul Ctr) hIn hTrace
    (hV b hb hbbD J φ hφ hSq) hPot (hMean b hb hbbD J φ hφ hSq)

/-- Genuine physical cutoff displacement bound, with no bad-set
or oscillation assumption. -/
theorem actualSamplingFrame_shift
    {P:SelectedPhysicalData M hM}{hn:2≤n}(T:ActualSelectedSamplingFrame P hn)
    {μ:Measure G₀}{a:S}{ν:Measure (orthogonalStabilizer (a:V))}{w:V}
    (D:ActualSelectedSamplingKernelData T μ ν w):
    ∃Cshift bshift:ℝ,0≤Cshift∧0<bshift∧∀b,0<b→b≤bshift→
      ∀ᶠ i in atTop,∀j∈T.F.I i,∀y∈(P.filtered (show 0<n by omega)).M i,
        T.F.chi i j y≠0→∀U∈shortRotationBall V (b*T.F.r i j),
          T.F.chi i j (stabilizerValue 0 U y)≤T.F.chi i j y+Cshift*b:=by
  refine ⟨D.A,D.b₀,D.Apos.le,D.bpos,?_⟩
  intro b hb hbb
  apply Eventually.of_forall
  intro i j hj y hy _ U hU
  let Q:=P.filtered (show 0<n by omega)
  have hS:y∈unitSphere n:=(Q.hM i).2.2.1 y hy
  have hS':stabilizerValue 0 U y∈unitSphere n:=
    (ContinuousLinearMap.norm_map_of_mem_unitary U.1.property y).trans hS
  have hD:dist (stabilizerValue 0 U y) y≤b*T.F.r i j:=by
    rw [dist_eq_norm]
    have hY:‖y‖=1:=hS
    have h:=shortRotation_displacement hU y
    change ‖stabilizerValue 0 U y-y‖≤b*T.F.r i j*‖y‖ at h
    rwa [hY,mul_one] at h
  have hR:0<T.F.r i j:=(T.F.scale i j hj).1
  have hL:=D.lip i j hj y hS _ hS'
  have h:|T.F.chi i j (stabilizerValue 0 U y)-T.F.chi i j y|≤D.A*b:=
    hL.trans ((mul_le_mul_of_nonneg_left hD (div_nonneg D.Apos.le hR.le)).trans_eq (by field_simp <;> ring))
  linarith only [le_abs_self (T.F.chi i j (stabilizerValue 0 U y)-T.F.chi i j y),h]

end YauGap.Limit
