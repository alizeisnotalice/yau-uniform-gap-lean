module

public import YauGap.Limit.PhysicalNormalSequence

@[expose] public noncomputable section

open scoped ENNReal Topology BigOperators ContDiff Classical NNReal
open Filter MeasureTheory Metric Set Finset
namespace YauGap.Limit
open Harmonic Sampling Separation Geometry

variable {n:ℕ}

/-- Literal §4.5 end: the part of the physical sphere with density
radius at least t carries at most a fixed dimensional constant times
sigma. The finite compact net is independent of the hypersurface. -/
theorem physical_largeRadius_mass (n:ℕ){t:ℝ}(ht:0<t):
    ∃C:ℝ,0≤C∧∀{M:Set (E (n+2))},Hypersurface M→
      ∀(κ:ℝ){σ δ:ℝ},0<σ→0<δ→
      (ENNReal.ofReal κ • surfaceMeasure M).real
        {x∈unitSphere n|t≤physicalDensityRadius M κ σ δ x}≤C*σ:=by
  classical
  obtain ⟨s,hs⟩:=(isCompact_unitSphere n).elim_finite_subcover
    (fun x:E (n+2)=>ball x (t/4)) (fun _=>isOpen_ball)
    (fun x hx=>mem_iUnion.mpr ⟨x,mem_ball_self (by linarith)⟩)
  refine ⟨(s.card:ℝ)*(t/2)^(n-1),by positivity,?_⟩
  intro M hM κ σ δ hσ hδ
  let μ:=ENNReal.ofReal κ • surfaceMeasure M
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure μ:=⟨by
    change ENNReal.ofReal κ * surfaceMeasure M univ<⊤
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  let A:={x∈unitSphere n|t≤physicalDensityRadius M κ σ δ x}
  have hCover:A⊆⋃y∈s,A∩ball y (t/4):=by
    intro x hx
    obtain ⟨y,hy⟩:=mem_iUnion.mp (hs hx.1)
    obtain ⟨hys,hxy⟩:=mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨hys,hx,hxy⟩⟩
  have hBound (y:E (n+2))(hy:y∈s):μ.real (A∩ball y (t/4))≤σ*(t/2)^(n-1):=by
    by_cases h:(A∩ball y (t/4)).Nonempty
    · obtain ⟨x,hx⟩:=h
      have hSub:A∩ball y (t/4)⊆closedBall x (t/2):=by
        intro z hz
        have H:=dist_triangle z y x
        rw[dist_comm y x] at H
        exact mem_closedBall.mpr (by linarith [mem_ball.mp hx.2,mem_ball.mp hz.2])
      have hBelow:t/2<densityRadius μ n σ δ x:=
        (show t/2<t by linarith).trans_le hx.1.2
      exact (measureReal_mono hSub (measure_ne_top μ _)).trans
        (real_closedBall_measure_lt_threshold_of_lt_densityRadius hσ hδ.le (by linarith) hBelow).le
    · rw[Set.not_nonempty_iff_eq_empty.mp h,measureReal_empty]
      positivity
  calc
    _≤∑ y∈s,μ.real (A∩ball y (t/4)):=mass_le_sum_of_cover s μ A _ hCover
    _≤∑ y∈s,σ*(t/2)^(n-1):=sum_le_sum hBound
    _=_:=by rw[sum_const,nsmul_eq_mul];ring

/-- The retained mass can discard large-radius points at an actual
slowly vanishing radius, keeping a positive amount of mass. No
convergence in measure of independently postulated radius fields. -/
theorem exists_physical_slow_retention (P:PhysicalNormalSequence n)
    {δ t₀ q:ℝ}(hδ:0<δ)(ht₀:0<t₀)(hq:0<q)(hσ:Tendsto P.σ atTop (𝓝 0))
    (C:ℕ→Set (E (n+2)))(hC:∀i,C i⊆unitSphere n)
    (hMass:∀ᶠ i in atTop,q≤(P.area i).real (C i)):
    ∃rMax:ℕ→ℝ,(∀i,0<rMax i∧rMax i≤t₀)∧Tendsto rMax atTop (𝓝 0)∧
      ∀ᶠ i in atTop,q/2≤(P.area i).real {x∈C i|P.radius δ i x<rMax i}:=by
  let t:ℕ→ℝ:=fun k=>t₀/(k+1)
  have ht (k:ℕ):0<t k:=div_pos ht₀ (by positivity)
  have htUpper (k:ℕ):t k≤t₀:=div_le_self ht₀.le (by norm_num)
  have hT:Tendsto t atTop (𝓝 0):=by
    have H:=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
    simpa only[t,mul_one_div,mul_zero] using H.const_mul t₀
  let A:=fun i k=>{x∈unitSphere n| t k≤P.radius δ i x}
  let E:=fun i k=>(P.area i).real (A i k)
  have hE (k:ℕ):Tendsto (fun i=>E i k) atTop (𝓝 0):=by
    obtain ⟨K,hK,hUpper⟩:=physical_largeRadius_mass n (ht k)
    exact squeeze_zero (fun _=>ENNReal.toReal_nonneg)
      (fun i=>hUpper (P.hM i) (P.κ i) (P.hσ i) hδ)
      (by simpa using hσ.const_mul K)
  have hEventually (k:ℕ):∀ᶠ i in atTop,E i k≤q/2:=
    ((hE k).eventually_lt_const (by linarith)).mono (fun _ h=>h.le)
  obtain ⟨N,hN,hPre⟩:=exists_slow_prefix hEventually
  let k:=fun i=>N i-1
  have hK:Tendsto k atTop atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards[(Filter.tendsto_atTop.mp hN) (b+1)] with i hi
    dsimp[k];omega
  let r:=fun i=>t (k i)
  refine ⟨r,fun i=>⟨ht _,htUpper _⟩,hT.comp hK,?_⟩
  filter_upwards[hMass,(Filter.tendsto_atTop.mp hN) 1] with i hMi hNi
  letI:IsFiniteMeasure (P.area i):=P.area_finite i
  have hSub:C i⊆{x∈C i|P.radius δ i x<r i}∪A i (k i):=by
    intro x hx
    by_cases h:P.radius δ i x<r i
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨hC i hx,le_of_not_gt h⟩
  have hA:E i (k i)≤q/2:=hPre i _ (mem_range.mpr (by dsimp[k];omega))
  have hMi':q≤(P.area i).real {x∈C i|P.radius δ i x<r i}+
      (P.area i).real (A i (k i)):=hMi.trans ((measureReal_mono hSub
        (measure_ne_top _ _)).trans (measureReal_union_le _ _))
  change (P.area i).real (A i (k i))≤q/2 at hA
  linarith


/-- True retained centers have the wider positive value band and the
uncapped nearby density radius automatically. The input gradient is
the local estimate from §4.2, and the center value lies in [3/4,9/4].
Shrinking the fixed relative radius and choosing a slow vanishing
cutoff preserves positive mass. -/
theorem exists_physical_retained_band (P:PhysicalNormalSequence n)(hn:0<n)
    {δ θ q:ℝ}(hδ:0<δ)(hδ₁:δ≤1)(hθ:0<θ)(hθsmall:20*θ≤1/4)
    (hq:0<q)(hσ:Tendsto P.σ atTop (𝓝 0))(L:ℝ≥0)(hLθ:40*θ*(L:ℝ)≤1/4)
    (C:ℕ→Set (E (n+2)))(hC:∀i,C i⊆unitSphere n)
    (hMass:∀ᶠ i in atTop,q≤(P.area i).real (C i))
    (hCenter:∀i x,x∈C i→(P.B i).value x∈Icc (3/4:ℝ) (9/4))
    (hGrad:∀ᶠ i in atTop,∀x∈C i,∀s y,y∈region (P.M i) (P.c i) s →
      y∈ball x (20*θ*P.radius δ i x)→
      ‖roundGradient ((P.B i).chambers s) y‖ ≤ (L/(P.radius δ i x).toNNReal:ℝ≥0)):
    ∃ (U:ℕ→Set (E (n+2))) (rMax:ℕ→ℝ),
      (∀i,U i⊆C i) ∧ (∀i,0<rMax i) ∧ Tendsto rMax atTop (𝓝 0) ∧
      (∀ᶠ i in atTop,q/2≤(P.area i).real (U i)) ∧
      (∀i x,x∈U i→P.radius δ i x<rMax i) ∧
      (∀i x,x∈U i→∀y∈ball x (20*θ*P.radius δ i x)∩unitSphere n,
        P.radius δ i y<δ/4 ∧ (P.B i).value y∈Icc (1/2:ℝ) 3):=by
  let d:=P.radius δ
  let K:=physicalRadiusConstant n
  have hK:0<K:=zero_lt_one.trans_le (physicalRadiusConstant_ge_one n)
  let t₀:=δ/(8*K)
  have ht₀:0<t₀:=div_pos hδ (mul_pos (by norm_num) hK)
  let C' (i:ℕ):={x∈C i|∀s y,y∈region (P.M i) (P.c i) s →
      y∈ball x (20*θ*d i x)→
      ‖roundGradient ((P.B i).chambers s) y‖ ≤ (L/(d i x).toNNReal:ℝ≥0)}
  have hC' (i:ℕ):C' i⊆unitSphere n:=fun x hx=>hC i hx.1
  have hMass':∀ᶠ i in atTop,q≤(P.area i).real (C' i):=by
    filter_upwards[hMass,hGrad] with i hm hg
    have hEq:C' i=C i:=by
      ext x
      exact ⟨fun h=>h.1,fun h=>⟨h,hg x h⟩⟩
    rwa[hEq]
  obtain ⟨rMax,hrmax,hr₀,hRet⟩:=exists_physical_slow_retention P hδ ht₀ hq hσ C' hC' hMass'
  let U (i:ℕ):={x∈C' i|d i x<rMax i}
  refine ⟨U,rMax,fun i x hx=>hx.1.1,fun i=>(hrmax i).1,hr₀,hRet,fun i x hx=>hx.2,?_⟩
  intro i x hx y hy
  have hxS:=hC' i hx.1
  obtain ⟨a,ha,hD⟩:=physicalDensityRadius_positive (P.hM i) hn (P.κ i) (P.hσ i) hδ hδ₁
  have hPos:0<d i x:=ha.trans_le (hD x hxS).1
  have hdist:dist y x≤d i x/4:=by
    refine (mem_ball.mp hy.1).le.trans ?_
    calc
      20*θ*d i x≤(1/4)*d i x:=mul_le_mul_of_nonneg_right hθsmall hPos.le
      _=d i x/4:=by ring
  have hNear:d i y≤K*d i x:=(physicalDensityRadius_near (P.hM i) hn (P.κ i)
    (P.hσ i) hδ hδ₁ hxS hy.2 hdist).2
  have hRadSmall:d i x<t₀:=hx.2.trans_le (hrmax i).2
  have hNearSmall:d i y<δ/4:=by
    refine hNear.trans_lt ((mul_lt_mul_of_pos_left hRadSmall hK).trans ?_)
    dsimp[t₀]
    rw[show K*(δ/(8*K))=δ/8 by field_simp[hK.ne']]
    linarith
  refine ⟨hNearSmall,?_⟩
  have hBallPos:0<20*θ*d i x:=mul_pos (mul_pos (by norm_num) hθ) hPos
  have hBallSmall:20*θ*d i x≤1:=by
    calc
      _≤(1/4)*d i x:=mul_le_mul_of_nonneg_right hθsmall hPos.le
      _≤(1/4)*δ:=mul_le_mul_of_nonneg_left (hD x hxS).2 (by norm_num)
      _≤1:=by linarith
  have hLip: LipschitzOnWith (2*(L/(d i x).toNNReal)) (P.B i).value
      (ball x (20*θ*d i x)∩unitSphere n):=
    (P.B i).lipschitzOn_cap_of_open_gradient hxS hBallPos hBallSmall _ hx.1.2
  have hAbs:=hLip.dist_le_mul y hy x ⟨mem_ball_self hBallPos,hxS⟩
  rw[Real.dist_eq,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_div,Real.coe_toNNReal _ hPos.le] at hAbs
  have hDiff: |(P.B i).value y-(P.B i).value x|≤1/4:=by
    calc
      _≤2*((L:ℝ)/d i x)*dist y x:=hAbs
      _≤2*((L:ℝ)/d i x)*(20*θ*d i x):=
        mul_le_mul_of_nonneg_left (mem_ball.mp hy.1).le (by positivity)
      _=40*θ*(L:ℝ):=by field_simp[hPos.ne'];ring
      _≤1/4:=hLθ
  have hCenter': (P.B i).value x∈Icc (3/4:ℝ) (9/4):=hCenter i x hx.1.1
  obtain ⟨hLo,hHi⟩:=abs_le.mp hDiff
  exact ⟨by linarith[hCenter'.1],by linarith[hCenter'.2]⟩

end YauGap.Limit
