module
public import YauGap.Hodge.ActualProductTestWedgePatchGroup
public import YauGap.Sampling.ActualSpatialCutoffPhysicalLip

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit YauGap.Normalization
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal Classical
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs}{hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}(T:ActualSpatialContactFamily G a C Lc ε)

theorem actualProduct_wedge_charge_eq_on {M:Set V}(hM:Hypersurface M){c:Round n→Bool}
    {g g':V→ℝ}(he:EqOn g g' M)(weight t:ℝ)(k:ℝ→ℝ):
    wedgeActualPotential M weight t k g=wedgeActualPotential M weight t k g'∧
      wedgeActualNormal M c weight t k g=wedgeActualNormal M c weight t k g'∧
      intrinsicTraceGradient M g=intrinsicTraceGradient M g':=by
  refine ⟨?_,?_,intrinsicTraceGradient_congr_on hM he⟩
  · funext x
    unfold wedgeActualPotential
    apply integral_congr_ae
    filter_upwards[ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    rw[he hy]
  · funext x
    unfold wedgeActualNormal
    apply integral_congr_ae
    filter_upwards[ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    rw[he hy]

/-- The selected profile source is genuinely Lipschitz on the sphere.
A global extension is used for integration by parts only, and agrees
with the literal source and its intrinsic gradient on the actual wall. -/
theorem actualProduct_selected_charge_extension (hn2:2≤n)(ha:0<a)(hC:0<C)(hK:0<K)(hδ:0<δ)
    (hcap:0<cap)(hcap1:cap≤1)(hLc:0<Lc)(hε:0<ε)
    (i:ℕ)(hi:G.N ≤ i)(j:ℤ)(hj:j∈T.F.I i){φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφ0:∀s,0≤φ s):
    let Q:=P.filtered hn
    let g:=fun y=>T.F.chi i j y*φ (Q.f i y)
    ∃g':V→ℝ,Continuous g'∧EqOn g g' (unitSphere n)∧Nonempty (ActualProductScalarData (Q.M i) g')∧
      (∀y∈Q.M i,y∉support (T.F.chi i j)→g' y=0∧intrinsicTraceGradient (Q.M i) g' y=0):=by
  intro Q g
  obtain ⟨b,A,hb,hA,hLip⟩:=actualSpatial_family_physicalLip hn2 hK hδ ha hC hLc hε
  let R:ℝ≥0:=(A/T.F.r i j).toNNReal
  have hr:0<T.F.r i j:=(T.F.scale i j hj).1
  have hχ:LipschitzOnWith R (T.F.chi i j) (unitSphere n):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw[Real.dist_eq,Real.coe_toNNReal _ (by positivity)]
    exact (hLip hcap hcap1 P G T.F T.lower_Ddist T.upper_Ddist i hi j hj).1 y hy x hx |>.1
  obtain ⟨S,hS⟩:=(actualProduct_profile_cutoff_factors (hf:=Q.hf i) (Q.A i) (T.F.chi i j) hχ hφ).1
  obtain ⟨g',hg',he⟩:=hS.extend_real
  obtain ⟨D⟩:=actualProduct_scalar_data_sphere (Q.hM i) (Q.hc i) g' hg'.lipschitzOnWith
  have heM:EqOn g g' (Q.M i):=fun y hy=>he ((Q.hM i).2.2.1 y hy)
  refine ⟨g',hg'.continuous,he,⟨D⟩,?_⟩
  intro y hy hy0
  have h0:g y=0:=by dsimp[g];rw[notMem_support.mp hy0,zero_mul]
  have h01:∀x,0≤g x:=fun x=>mul_nonneg (T.F.chi_range i j x).1 (hφ0 _)
  refine ⟨(heM hy).symm.trans h0,?_⟩
  rw[←intrinsicTraceGradient_congr_on (Q.hM i) heM]
  exact actualSpatial_intrinsic_zero (Q.hM i) h01 h0

/-- Ordinary global row for the literal selected source patch. This
keeps the actual physical σ/κ normalization even without compensation. -/
theorem actualProduct_wedge_selected_row (hn2:2≤n)(ha:0<a)(hC:0<C)(hK:0<K)(hδ:0<δ)
    (hcap:0<cap)(hcap1:cap≤1)(hLc:0<Lc)(hε:0<ε):
    ∃b C₂:ℝ,0<b∧0<C₂∧∀i (hi:G.N ≤ i),∀j∈T.F.I i,∀z:V,∀h:ℝ,0<h→h≤b*T.F.r i j→
      let Q:=P.filtered hn
      ((surfaceMeasure (Q.M i)).restrict (support (T.F.chi i j))) (ball z h)
        ≤ENNReal.ofReal ((C₂*Q.σ i/Q.κ i/T.F.r i j)*h^n):=by
  obtain ⟨τ,b₀,C₁,hτ,hτ16,hb₀,hC₁,hLocal⟩:=T.actualSpatial_local_physical hn2 ha hC hK hδ hcap hcap1 hε
  refine ⟨b₀/2,2^n*C₁,by positivity,by positivity,?_⟩
  intro i hi j hj z h hh hsmall Q
  have hκ:0<Q.κ i:=P.hκ i
  let M:=Q.M i
  let μ:=surfaceMeasure M
  let Src:=support (T.F.chi i j)
  let r:=T.F.r i j
  have hr:0<r:=(T.F.scale i j hj).1
  have hSr:MeasurableSet Src:=((measurableSet_eq_fun (T.F.chi_measurable i j hLc) measurable_const)).compl
  letI:IsFiniteMeasure μ:=surfaceMeasure_finite (Q.hM i).1 (Q.hM i).2.2.2.1
  change (μ.restrict Src) (ball z h)≤_
  by_cases hne:(ball z h∩Src∩M).Nonempty
  · obtain ⟨y,hy⟩:=hne
    have hyS:y∈unitSphere n:=(Q.hM i).2.2.1 y hy.2
    obtain ⟨Δ,hΔ,hΔ0,hΔb,hGrowth,_⟩:=hLocal i hi j hj y hyS (Or.inl hy.1.2)
    have hGrow:(Q.area i).real (closedBall y (2*h))≤C₁*(Q.σ i/r)*(2*h)^n:=
      (hGrowth y ⟨mem_ball_self (mul_pos hb₀ hr),hyS⟩ (2*h) (by positivity) (by linarith)).1
    have hInc:ball z h∩Src∩M⊆closedBall y (2*h):=by
      intro w hw
      rw[mem_closedBall]
      exact (dist_triangle w z y).trans (by linarith [mem_ball.mp hw.1.1,show dist z y<h by rw[dist_comm];exact mem_ball.mp hy.1.1])
    have hL:(μ.restrict Src) (ball z h)≤μ (closedBall y (2*h)):=by
      rw[Measure.restrict_apply measurableSet_ball]
      unfold μ surfaceMeasure
      rw[Measure.restrict_apply (measurableSet_ball.inter hSr),Measure.restrict_apply measurableSet_closedBall]
      exact measure_mono (fun w hw=>⟨hInc hw,hw.2⟩)
    have hReal:μ.real (closedBall y (2*h))≤(2^n*C₁*Q.σ i/Q.κ i/r)*h^n:=by
      have hEq:(Q.area i).real (closedBall y (2*h))=Q.κ i*μ.real (closedBall y (2*h)):=by
        change ((ENNReal.ofReal (Q.κ i) • surfaceMeasure (Q.M i)) (closedBall y (2*h))).toReal=Q.κ i*(μ (closedBall y (2*h))).toReal
        rw[Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hκ.le]
      rw[hEq] at hGrow
      apply (le_of_mul_le_mul_left ?_ hκ)
      refine hGrow.trans_eq ?_
      rw[mul_pow]
      field_simp[hκ.ne',hr.ne'] <;> ring
    exact hL.trans (by rw[←ENNReal.ofReal_toReal (measure_ne_top μ _)];exact ENNReal.ofReal_le_ofReal hReal)
  · have hEmpty:ball z h∩Src∩M=∅:=Set.not_nonempty_iff_eq_empty.mp hne
    have hZero:(μ.restrict Src) (ball z h)=0:=by
      rw[Measure.restrict_apply measurableSet_ball]
      unfold μ surfaceMeasure
      rw[Measure.restrict_apply (measurableSet_ball.inter hSr),hEmpty,measure_empty]
    rw[hZero]
    exact zero_le

end YauGap.Hodge
