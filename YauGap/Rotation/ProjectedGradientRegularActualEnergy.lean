module
public import YauGap.Rotation.ProjectedGradientRegularActualFields
public import YauGap.Rotation.AngularScaleGeometryCompactTraceLinear
public import YauGap.Sampling.ActualSpatialCutoffSelectedGate

@[expose] public noncomputable section
open Filter Function MeasureTheory MeasureTheory.Measure Set Metric Finset
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation YauGap.Spectral YauGap.Normal YauGap.Frequency YauGap.Resolvent
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {M:ℕ→Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}(T:ActualSpatialContactFamily G a C Lc ε)
set_option maxHeartbeats 2500000

/-- Actual union of all broad spatial supports on the physical wall. -/
def actualRegularFieldSupport (i:ℕ):Set V:=
  (P.filtered hn).M i∩⋃j∈T.F.I i,support (T.F.Aroot i j)

theorem actualRegularFieldSupport_measurable (hLc:0<Lc)(i:ℕ):
    MeasurableSet (actualRegularFieldSupport T i):=by
  apply ((P.filtered hn).hM i).1.measurableSet.inter
  exact MeasurableSet.biUnion (T.F.I i).countable_toSet
    (fun j _=>(measurableSet_eq_fun (T.F.Aroot_measurable_actual i j hLc) measurable_const).compl)

/-- The actual broad support lies in the positive value band and in
the bounded H region. The same H majorizes the canonical V and XF. -/
theorem actualRegularFieldSupport_bands (ha:0<a)(hC:0<C)(hK:0<K)(hδ:0<δ)(hcap:0<cap)(hε:0<ε)
    (i:ℕ)(hi:G.N ≤ i)(x:V)(hx:x∈actualRegularFieldSupport T i):
    let Q:=P.filtered hn
    let M₀:ℝ:=(4:ℝ)^(n+8)*(2:ℝ)^(n+10)
    Q.f i x∈Icc (1/4:ℝ) 4 ∧
      (G.H i).h.value x∈Icc (1/(4*M₀)) (4*K) ∧
      |(actualRegularV P hn i).q.value x|≤M₀*(4*K):=by
  intro Q M₀
  obtain ⟨j,hj⟩:=mem_iUnion.mp hx.2
  obtain ⟨hjI,hA⟩:=mem_iUnion.mp hj
  have hxS:x∈unitSphere n:=(Q.hM i).2.2.1 x hx.1
  have hWide: x∈(G.D i hi).widerRegion (G.H i):=
    (T.actualSpatial_active_radius ha hC hK hδ hcap hε i hi j hjI x hxS (Or.inr hA)).1
  change x∈unitSphere n∧(1/4:ℝ)<(Q.B i).value x∧(Q.B i).value x<4∧
      (G.H i).A.value x<4*K∧_ at hWide
  rw [(Q.B i).eqOn_value hx.1,(G.H i).A.eqOn_value hx.1] at hWide
  have hMaj:=five_physicalFilters_trace_majorant (Q.hM i) hn (div_pos (P.hσ i) (P.hκ i))
    (P.u i) (P.H i) (fun y _=>P.majorant i y) x hx.1
  have hMx:|Q.f i x|≤M₀*(G.H i).h.value x:=by
    rw[(G.H i).trace_eq hx.1]
    exact hMaj.2.2.2.1
  have hQx:|(actualRegularV P hn i).q.value x|≤M₀*(G.H i).h.value x:=by
    rw[(G.H i).trace_eq hx.1]
    exact hMaj.2.2.2.2.1
  have hM₀:0<M₀:=by dsimp[M₀];positivity
  have hLower:1/(4*M₀)≤(G.H i).h.value x:=by
    apply (div_le_iff₀ (by positivity : 0<4*M₀)).mpr
    rw[abs_of_pos (by linarith [hWide.2.1])] at hMx
    nlinarith only [hWide.2.1,hMx]
  exact ⟨⟨hWide.2.1.le,hWide.2.2.1.le⟩,⟨hLower,hWide.2.2.2.1.le⟩,
    hQx.trans (mul_le_mul_of_nonneg_left hWide.2.2.2.1.le hM₀.le)⟩

/-- Actual global Hessian bound in the physical σ scaling. Both
filtered adjacent fields have Hessian energies tending to zero;
the H and Z bounds are their exact supported-resolvent controls. -/
theorem actualRegularField_hessian (hB:0≤B):
    ∃ W:ℝ,0<W∧∀i (hi:G.N ≤ i) (l:Fin 5),
      P.σ i*(∫q,(actualRegularField G i hi l).A.hessianEnergyDensity q∂sphereVolume n)≤W:=by
  let Q:=P.filtered hn
  let U i:=actualRegularV P hn i
  have hV:Tendsto (fun i=>P.κ i*thresholdForm (Q.M i) (U i).a.value (U i).q.value) atTop (𝓝 0):=
    physical_filtered_cross_tendsto hn Q.M Q.hM (fun i=>P.σ i/P.κ i) P.κ
      (fun i=>div_pos (P.hσ i) (P.hκ i)) P.hκ P.u (n+8) (n+8) (n+7)
      (b:=n+8) (d:=n+9) (by omega) (by omega) P.defect_zero
  have hW:Tendsto (fun i=>P.κ i*thresholdForm (Q.M i) (Q.a i) (Q.f i)) atTop (𝓝 0):=
    filteredPhysicalSequence_reilly_zero hn Q.M Q.hM P.u P.κ P.σ P.hκ P.hσ P.defect_zero
  obtain ⟨CV,hCV⟩:=isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hV)
  obtain ⟨CW,hCW⟩:=isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hW)
  obtain ⟨CH,hCH,hBound⟩:=P.majorant_bounded
  let H₀:=2*((Finset.Icc (n+6) (2*(n+8))).card:ℝ)^2*CH
  have hH₀:0≤H₀:=by dsimp[H₀];positivity
  let W:=1+2*max 0 CV+2*max 0 CW+H₀+B
  refine ⟨W,by dsimp[W];linarith [le_max_left (0:ℝ) CV,le_max_left (0:ℝ) CW],?_⟩
  intro i hi l
  have hV' :P.σ i*(∫q,(U i).A.hessianEnergyDensity q∂sphereVolume n)≤2*max 0 CV:=by
    obtain ⟨Aq⟩:=exists_actualChamberExtension (Q.hM i) (Q.hc i) (U i).q.smooth
    rw[(U i).A.normalPair_hessianEnergy Aq (P.hκ i).le (P.hσ i) (U i).pair]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hCV _ ⟨i,rfl⟩).trans (le_max_right _ _))) (by norm_num)
  have hW' :P.σ i*(∫q,(Q.A i).hessianEnergyDensity q∂sphereVolume n)≤2*max 0 CW:=by
    rw[(Q.A i).normalPair_hessianEnergy (Q.B i) (P.hκ i).le (P.hσ i) (Q.pair i)]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hCW _ ⟨i,rfl⟩).trans (le_max_right _ _))) (by norm_num)
  have hH' :P.σ i*(∫q,(G.H i).A.hessianEnergyDensity q∂sphereVolume n)≤H₀:=
    (G.H i).hess.trans (mul_le_mul_of_nonneg_left (hBound i).1 (by positivity))
  have hZ' :P.σ i*(∫q,(G.D i hi).Z.hessianEnergyDensity q∂sphereVolume n)≤B:=(G.D i hi).hess_Z
  have hJV:2*max 0 CV≤W:=by dsimp[W];linarith [le_max_left (0:ℝ) CW]
  have hJW:2*max 0 CW≤W:=by dsimp[W];linarith [le_max_left (0:ℝ) CV]
  have hJH:H₀≤W:=by dsimp[W];linarith [le_max_left (0:ℝ) CV,le_max_left (0:ℝ) CW]
  have hJZ:B≤W:=by dsimp[W];linarith [le_max_left (0:ℝ) CV,le_max_left (0:ℝ) CW]
  fin_cases l
  · exact hV'.trans hJV
  · exact hH'.trans hJH
  · exact hZ'.trans hJZ
  · exact hW'.trans hJW
  · exact hW'.trans hJW

/-- True wall H¹ energy on the positive V-band, for the actual w trace.
Unlike a lower bound on |j|, this follows from the genuine global
H¹ difference of the two filters. -/
theorem actualRegularW_trace_band :
    ∃ W:ℝ,0≤W∧∀i,
      let Q:=P.filtered hn
      (∫q in {q|Q.f i q∈Icc (1/4:ℝ) 4},‖surfaceGradient (Q.M i) (Q.a i) q‖^2∂Q.area i)≤W:=by
  let Q:=P.filtered hn
  obtain ⟨F,hF,hBand⟩:=selectedF_intrinsic_bands P hn
  have hD:Tendsto (fun i=>∫q,‖surfaceGradient (Q.M i) (fun y=>Q.a i y-Q.f i y) q‖^2∂Q.area i) atTop (𝓝 0):=
    physicalFilters_H1_difference_tendsto hn Q.M Q.hM (fun i=>P.σ i/P.κ i) P.κ
      (fun i=>div_pos (P.hσ i) (P.hκ i)) P.hκ P.u (p:=n+8) (a:=n+9) (b:=n+7) (c:=n+8) (d:=n+8)
      (by omega) (by omega) P.defect_zero P.reflection_zero
  obtain ⟨D,hD'⟩:=isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hD)
  let W:=2*(max 0 D+F)
  refine ⟨W,by dsimp[W];positivity,?_⟩
  intro i
  let S:={q:V|Q.f i q∈Icc (1/4:ℝ) 4}
  let μ:=Q.area i
  let A:=fun q=>‖surfaceGradient (Q.M i) (Q.a i) q‖^2
  let B₀:=fun q=>‖surfaceGradient (Q.M i) (Q.f i) q‖^2
  let E:=fun q=>‖surfaceGradient (Q.M i) (fun y=>Q.a i y-Q.f i y) q‖^2
  have hI (f:V→ℝ)(hf:ContDiff ℝ ∞ f):Integrable (fun q=>‖surfaceGradient (Q.M i) f q‖^2) μ:=
    ((memLp_surfaceGradient (Q.hM i) (hf.of_le (by simp))).smul_measure ENNReal.ofReal_ne_top).integrable_norm_pow (by decide)
  have hAI:Integrable A μ:=hI _ (Q.ha i)
  have hBI:Integrable B₀ μ:=hI _ (Q.hf i)
  have hEI:Integrable E μ:=hI _ ((Q.ha i).sub (Q.hf i))
  have hBound(q:V):A q≤2*(E q+B₀ q):=by
    dsimp[A,E,B₀]
    rw[angularScale_surfaceGradient_sub (Q.M i) ((Q.ha i).differentiable (by simp) q) ((Q.hf i).differentiable (by simp) q)]
    let u:=surfaceGradient (Q.M i) (Q.a i) q
    let v:=surfaceGradient (Q.M i) (Q.f i) q
    change ‖u‖^2≤2*(‖u-v‖^2+‖v‖^2)
    have hh:‖u‖≤‖u-v‖+‖v‖:=(show ‖u‖=‖(u-v)+v‖ by rw[sub_add_cancel]).le.trans (norm_add_le (u-v) v)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hh 2,sq_nonneg (‖u-v‖-‖v‖)]
  have hE' :(∫q in S,E q∂μ)≤max 0 D:=by
    have hAll:(∫q,E q∂μ)≤max 0 D:=(le_abs_self _).trans ((hD' _ ⟨i,rfl⟩).trans (le_max_right _ _))
    refine (show (∫q in S,E q∂μ)≤∫q,E q∂μ from by
      simpa only [setIntegral_univ] using setIntegral_mono_set (s:=S) (t:=Set.univ) hEI.integrableOn
        (Eventually.of_forall fun _=>sq_nonneg _) (Eventually.of_forall fun _ _=>mem_univ _)).trans hAll
  change (∫q in S,A q∂μ)≤W
  calc
    _≤∫q in S,2*(E q+B₀ q)∂μ:=integral_mono hAI.integrableOn ((hEI.add hBI).const_mul 2).integrableOn hBound
    _=2*((∫q in S,E q∂μ)+(∫q in S,B₀ q∂μ)):=by rw[integral_const_mul,integral_add hEI.integrableOn hBI.integrableOn]
    _≤W:=mul_le_mul_of_nonneg_left (add_le_add hE' (hBand i).2) (by norm_num)

end YauGap.Rotation
