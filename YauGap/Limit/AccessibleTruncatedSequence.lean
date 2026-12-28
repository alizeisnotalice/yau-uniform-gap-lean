module

public import YauGap.Limit.PhysicalTruncatedProfileBudget
public import YauGap.Limit.SelectedPhysicalSequence

@[expose] public noncomputable section

open scoped ENNReal Topology BigOperators ContDiff Classical NNReal
open Filter MeasureTheory Metric Set Finset Function
namespace YauGap.Limit
open Harmonic Geometry Separation Sampling

/-- Upstream data before choosing the retained radii, positive profile,
and countably many shrinking rotation fractions. These are the actual
§4.5 center-mass/gradient estimates, §§3/4 band energies, and the
fixed-parameter oscillation inequality (6.7). -/
structure AccessibleTruncatedPhysicalData {n:ℕ}(P:PhysicalNormalSequence n)(δ θ:ℝ)(L:ℝ≥0) where
  C : ℕ→Set (E (n+2))
  subsetSphere : ∀i,C i⊆unitSphere n
  q : ℝ
  qpos : 0<q
  centerMass : ∀ᶠ i in atTop,q≤(P.area i).real (C i)
  centerBand : ∀i x,x∈C i→(P.B i).value x∈Icc (3/4:ℝ) (9/4)
  σzero : Tendsto P.σ atTop (𝓝 0)
  gradA : ∀ᶠ i in atTop,∀x∈C i,∀s y,y∈region (P.M i) (P.c i) s→
    y∈ball x (20*θ*P.radius δ i x)→
      ‖roundGradient ((P.A i).chambers s) y‖≤(L/(P.radius δ i x).toNNReal:ℝ≥0)
  gradB : ∀ᶠ i in atTop,∀x∈C i,∀s y,y∈region (P.M i) (P.c i) s→
    y∈ball x (20*θ*P.radius δ i x)→
      ‖roundGradient ((P.B i).chambers s) y‖≤(L/(P.radius δ i x).toNNReal:ℝ≥0)
  R : ℝ
  valuesA : ∀ᶠ i in atTop,∀x∈C i,∀y∈ball x (20*θ*P.radius δ i x)∩unitSphere n,
    ‖(P.A i).value y‖≤R
  W : ℝ
  W_nonneg : 0≤W
  bulkBand : ∀ᶠ i in atTop,
    P.σ i*(∫ q in {q|(P.B i).value q.val∈Icc (1/4:ℝ) 4},
      ‖glueSphereRegions (P.M i) (P.c i) (roundGradient∘(P.B i).chambers) q.val‖^2
        ∂samplingSphereVolume (F:=E (n+2)) (n+1))≤W
  traceBand : ∀ᶠ i in atTop,
    (∫ q in {q|P.f i q∈Icc (1/4:ℝ) 4},‖surfaceGradient (P.M i) (P.f i) q‖^2∂P.area i)≤W
  tail : ∀ᶠ i in atTop,(∫ q in {q|1/4≤|P.f i q|},|P.f i q|^(3/2:ℝ)∂P.area i)≤W
  reilly_zero : Tendsto (fun i=>P.κ i*thresholdForm (P.M i) (P.a i) (P.f i)) atTop (𝓝 0)
  c₁ : ℝ
  c₁pos : 0<c₁
  Ebad : ℕ→ℝ→ℕ→Set (E (n+2))
  Ebad_meas : ∀ k b i,MeasurableSet (Ebad k b i)
  -- Membership is needed only at physical surface points in retained
  -- patches, so no volume-a.e. replacement of the true trace occurs.
  physical : ∀(k:ℕ) (b:ℝ),0<b→∀ᶠ i in atTop,∀x∈C i,∀ᵐ y∂surfaceMeasure (P.M i),
    y∈ball x (15*θ*P.radius δ i x)→
    (∃u∈unitSphere n,∃v∈unitSphere n,
      u∈ball y (c₁*b*P.radius δ i y)∧v∈ball y (c₁*b*P.radius δ i y)∧
      (1/((k:ℝ)+1))*b<(P.A i).value u-(P.A i).value v)→y∈Ebad k b i
  oscillation : ∀k,∃C b₀:ℝ,0≤C∧0<b₀∧∀b,0<b→b≤b₀→
    IsBoundedUnder (·≤·) atTop (fun i=>(P.area i).real (Ebad k b i))∧
    limsup (fun i=>(P.area i).real (Ebad k b i)) atTop ≤ C*b

/-- Produce all retained-set data from the actual preselection
estimates; no local rescaled energy, relative ball mass, selected
exception prefix, profile-cost bound, nor sequence of radii is assumed. -/
theorem retained_of_accessible_truncated {n:ℕ}(P:PhysicalNormalSequence n)(hn:0<n)
    {δ θ:ℝ}(hδ:0<δ)(hδ₁:δ≤1)(hθ:0<θ)(hθsmall:20*θ≤1/4)
    (L:ℝ≥0)(hLθ:40*θ*(L:ℝ)≤1/4)
    (T:AccessibleTruncatedPhysicalData P δ θ L):
    Nonempty (RetainedPhysicalData P δ θ):=by
  obtain ⟨U,rMax,hU,hrmax,hr₀,hRet,hRad,hBand⟩:=exists_physical_retained_band P hn hδ hδ₁ hθ hθsmall
    T.qpos T.σzero L hLθ T.C T.subsetSphere T.centerMass T.centerBand T.gradB
  obtain ⟨D,hD,hDeriv⟩:=physicalBandProfile_deriv_bound
  let W:ℝ:=(2*D^2+16)*T.W
  have hW:0≤W:=mul_nonneg (by positivity) T.W_nonneg
  have hCost:∀ᶠ i in atTop,P.profileCost physicalBandProfile i≤W:=by
    filter_upwards[T.bulkBand,T.traceBand,T.tail] with i hb ht htail
    refine (P.profileCost_le_truncated_bands hD hDeriv i).trans ?_
    calc
      _≤D^2*T.W+16*T.W+D^2*T.W:=add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
          (mul_le_mul_of_nonneg_left htail (by norm_num)))
        (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
      _=W:=by dsimp[W];ring
  obtain ⟨b,hbAnti,hb₀,hb,hExc⟩:=exists_rotation_fractions
    (fun k t i=>(P.area i).real (T.Ebad k t i)) T.oscillation
  let ε:ℕ→ℝ:=fun k=>1/((k:ℝ)+1)
  have hSmall (i:ℕ)(x:E (n+2))(hx:x∈U i):0<P.radius δ i x:=by
    obtain ⟨a,ha,hLow⟩:=physicalDensityRadius_positive (P.hM i) hn (P.κ i) (P.hσ i) hδ hδ₁
    exact ha.trans_le (hLow x (T.subsetSphere i (hU i hx))).1
  have hSub (i:ℕ)(x:E (n+2))(hx:x∈U i):ball x (15*θ*P.radius δ i x)⊆
      ball x (20*θ*P.radius δ i x):=
    ball_subset_ball (by nlinarith[mul_nonneg hθ.le (hSmall i x hx).le])
  refine ⟨{
    U:=U
    subsetSphere:=fun i=>(hU i).trans (T.subsetSphere i)
    q:=T.q/2
    qpos:=by linarith[T.qpos]
    retainedMass:=hRet
    rMax:=rMax
    rMax_zero:=hr₀
    radiusSmall:=fun i x hx=>(hRad i x hx).le
    ζ:=physicalBandProfile
    smoothζ:=physicalBandProfile_smooth
    ζ_one:=fun _ h=>physicalBandProfile_one h
    profileBound:=W
    profileBound_nonneg:=hW
    profileBudget:=hCost
    band:=hBand
    L:=L
    gradA:=T.gradA.mono (fun i hi x hx s y hy hyB=>hi x (hU i hx) s y hy (hSub i x hx hyB))
    gradB:=T.gradB.mono (fun i hi x hx s y hy hyB=>hi x (hU i hx) s y hy (hSub i x hx hyB))
    R:=max T.R 3
    values:=?_
    reilly_zero:=T.reilly_zero
    b:=b
    ε:=ε
    hb:=hb
    hε:=fun _=>by dsimp[ε];positivity
    b_zero:=hb₀
    ε_zero:=tendsto_one_div_add_atTop_nhds_zero_nat
    c₁:=T.c₁
    c₁pos:=T.c₁pos
    Ebad:=fun i k=>T.Ebad k (b k) i
    Ebad_meas:=fun i k=>T.Ebad_meas k (b k) i
    physical:=fun k=>(T.physical k (b k) (hb k)).mono (fun i hi x hx=>hi x (hU i hx))
    majorant:=fun k=>(1/2:ℝ)^k
    majorant_nonneg:=fun _=>by positivity
    majorant_sum:=summable_geometric_of_lt_one (by norm_num) (by norm_num)
    globalException:=hExc
  }⟩
  filter_upwards[T.valuesA] with i hi
  intro x hx y hy
  have hyB: y∈ball x (20*θ*P.radius δ i x)∩unitSphere n:=⟨hSub i x hx hy.1,hy.2⟩
  have hV:= (hBand i x hx y hyB).2
  refine ⟨(hi x (hU i hx) y hyB).trans (le_max_left _ _),?_,hV.1⟩
  rw[Real.norm_eq_abs,abs_of_nonneg (by linarith[hV.1])]
  exact hV.2.trans (le_max_right _ _)

/-- Genuine §6 receiver after selecting the relative radius small in
terms of the upstream gradient constant. The fixed-list oscillation
estimate is the only sampling input; the countable diagonalization is
proved inside the receiver. -/
theorem no_accessible_truncated_physical_normalPair_sequence {n:ℕ}(hn:0<n)
    {θ:ℝ}(hθ:0<θ)(hθsmall:20*θ≤1/4)(L:ℝ≥0)(hLθ:40*θ*(L:ℝ)≤1/4):
    ∃δ₀:ℝ,0<δ₀∧δ₀≤1/3∧∀δ:ℝ,0<δ→δ≤δ₀→
      ∀P:PhysicalNormalSequence n,AccessibleTruncatedPhysicalData P δ θ L→False:=by
  obtain ⟨δ₀,hδ₀,hδsmall,H⟩:=no_retained_physical_normalPair_sequence hn hθ hθsmall
  refine ⟨δ₀,hδ₀,hδsmall,fun δ hδ hd P T=>?_⟩
  obtain ⟨R⟩:=retained_of_accessible_truncated P hn hδ (hd.trans (hδsmall.trans (by norm_num)))
    hθ hθsmall L hLθ T
  exact H δ hδ hd P R

end YauGap.Limit
