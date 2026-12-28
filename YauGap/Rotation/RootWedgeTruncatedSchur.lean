module
public import YauGap.Rotation.RootWedgeENNRealDyadic

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal BigOperators Topology
namespace YauGap.Rotation
variable {X:Type*}[PseudoMetricSpace X][SecondCountableTopology X][MeasurableSpace X][BorelSpace X]

/-- The actual truncated inverse-power kernel and its half-open annuli.
The diagonal is zero, as required for the atomic-source-free output. -/
def rootWedgeMetricTruncated (d:ℕ)(r:ℝ)(x y:X):ℝ≥0∞:=
  if 0<dist x y∧dist x y<r then ENNReal.ofReal (1/(dist x y)^d) else 0

def rootWedgeMetricAnnulus (d:ℕ)(h:ℝ)(x y:X):ℝ≥0∞:=
  if h/2≤dist x y∧dist x y<h then ENNReal.ofReal (1/(dist x y)^d) else 0

theorem root_wedge_metric_annulus_measurable (d:ℕ)(h:ℝ):
    Measurable (Function.uncurry (rootWedgeMetricAnnulus (X:=X) d h)):=by
  unfold rootWedgeMetricAnnulus Function.uncurry
  have hm:Measurable (fun p:X×X=>dist p.1 p.2):=measurable_fst.dist measurable_snd
  exact (measurable_const.div (hm.pow_const d)).ennreal_ofReal.ite
    ((measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)) measurable_const

theorem root_wedge_metric_annulus_support (d:ℕ)(h:ℝ)(x y:X)(hy:y∉ball x h):
    rootWedgeMetricAnnulus d h x y=0:=by
  unfold rootWedgeMetricAnnulus
  have h' : ¬dist x y<h:=by simpa [mem_ball,dist_comm] using hy
  simp [h']

theorem root_wedge_metric_annulus_size (d:ℕ){h:ℝ}(hh:0<h)(x y:X):
    rootWedgeMetricAnnulus d h x y≤ENNReal.ofReal ((2:ℝ)^d/h^d):=by
  unfold rootWedgeMetricAnnulus
  split_ifs with H
  · apply ENNReal.ofReal_le_ofReal
    calc
      _≤1/(h/2)^d:=div_le_div_of_nonneg_left (by norm_num) (pow_pos (by positivity) _) (pow_le_pow_left₀ (by positivity) H.1 _)
      _=_:=by rw [div_pow];field_simp
  · exact zero_le

theorem root_wedge_metric_annulus_partition (d:ℕ){r:ℝ}(hr:0<r)(x y:X)(N:ℕ):
    (∑ j∈Finset.range N,rootWedgeMetricAnnulus d (rootWedgeDyadicRadius r j) x y)=
      if rootWedgeDyadicRadius r N≤dist x y∧dist x y<r then ENNReal.ofReal (1/(dist x y)^d) else 0:=by
  let l:=dist x y
  induction N with
  | zero=>simp[rootWedgeDyadicRadius]
  | succ N ih=>
    rw [Finset.sum_range_succ,ih,rootWedgeMetricAnnulus,root_wedge_dyadicRadius_succ]
    have hp:0<rootWedgeDyadicRadius r N:=by unfold rootWedgeDyadicRadius;positivity
    have hhalf:rootWedgeDyadicRadius r N/2≤rootWedgeDyadicRadius r N:=by linarith
    have hTop:=root_wedge_dyadicRadius_le hr.le N
    by_cases h₁:rootWedgeDyadicRadius r N≤l
    · by_cases h₂:l<r
      · simp[l,h₁,h₂,not_lt_of_ge h₁,hhalf.trans h₁]
      · simp[l,h₁,h₂,not_lt_of_ge h₁]
    · have hlt:l<rootWedgeDyadicRadius r N:=lt_of_not_ge h₁
      have htt:l<r:=hlt.trans_le hTop
      by_cases h₂:rootWedgeDyadicRadius r N/2≤l
      · simp[l,h₁,h₂,hlt,htt]
      · simp[l,h₁,h₂,hlt,htt]

theorem root_wedge_metric_truncated_tsum (d:ℕ){r:ℝ}(hr:0<r)(x y:X):
    rootWedgeMetricTruncated d r x y=∑' j,rootWedgeMetricAnnulus d (rootWedgeDyadicRadius r j) x y:=by
  have hZ:Tendsto (rootWedgeDyadicRadius r) atTop (𝓝 0):=by
    unfold rootWedgeDyadicRadius
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1))
  have hlim:Tendsto (fun N=>∑ j∈Finset.range N,rootWedgeMetricAnnulus d (rootWedgeDyadicRadius r j) x y) atTop
      (𝓝 (rootWedgeMetricTruncated d r x y)):=by
    by_cases hdist:0<dist x y
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards[hZ.eventually (Iio_mem_nhds hdist)] with N hn
      rw [root_wedge_metric_annulus_partition d hr,rootWedgeMetricTruncated]
      simp[hn.le,hdist]
    · have hzero:dist x y=0:=le_antisymm (le_of_not_gt hdist) dist_nonneg
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun N=>?_)
      dsimp only
      rw [root_wedge_metric_annulus_partition d hr,rootWedgeMetricTruncated]
      have hPos:0<rootWedgeDyadicRadius r N:=by unfold rootWedgeDyadicRadius;positivity
      simp[hzero,not_le_of_gt hPos]
  exact tendsto_nhds_unique hlim (ENNReal.tendsto_nat_tsum _)

/-- Actual order-n truncated Riesz surface-to-volume bound, from literal
ball growth and geometric dyadic Schur. There is no global Schur row bound
at the singular diagonal and none is assumed. -/
theorem root_wedge_truncated_derivative_schur (μ ν:Measure X)[SFinite μ][SFinite ν]
    (d:ℕ){r κ V:ℝ}(hr:0<r)(hκ:0≤κ)(hV:0≤V)
    (hRow:∀x s,0<s→s≤r→μ (ball x s)≤ENNReal.ofReal (κ*s^d))
    (hCol:∀y s,0<s→s≤r→ν (ball y s)≤ENNReal.ofReal (V*s^(d+1)))
    (a:X→ℝ≥0∞)(ha:Measurable a):
    (∫⁻ x,(∫⁻ y,rootWedgeMetricTruncated d r x y*a y∂μ)^2∂ν)≤
      12*(ENNReal.ofReal (((2:ℝ)^d)^2*κ*V*r)*(∫⁻ y,a y^2∂μ)):=by
  let u (j:ℕ)(x:X):=∫⁻ y,rootWedgeMetricAnnulus d (rootWedgeDyadicRadius r j) x y*a y∂μ
  have hM (j:ℕ):Measurable (u j):=
    ((root_wedge_metric_annulus_measurable (X:=X) d _).mul (ha.comp measurable_snd)).lintegral_prod_right'
  have hB (j:ℕ): (∫⁻ x,(u j x)^2∂ν)≤ENNReal.ofReal ((1/2:ℝ)^j)*
      (ENNReal.ofReal (((2:ℝ)^d)^2*κ*V*r)*(∫⁻ y,a y^2∂μ)):=by
    let h:=rootWedgeDyadicRadius r j
    have hh:0<h:=by unfold h rootWedgeDyadicRadius;positivity
    have hle:h≤r:=root_wedge_dyadicRadius_le hr.le _
    refine (root_wedge_derivative_annulus_schur μ ν d hh hκ hV (by positivity)
      (rootWedgeMetricAnnulus d h) (root_wedge_metric_annulus_measurable d h) (root_wedge_metric_annulus_support d h)
      (root_wedge_metric_annulus_size d hh) (fun x=>hRow x h hh hle) (fun y=>hCol y h hh hle) a ha).trans_eq ?_
    rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
    congr 1
    congr 1
    unfold h rootWedgeDyadicRadius
    ring
  have hEq(x:X):(∫⁻ y,rootWedgeMetricTruncated d r x y*a y∂μ)=∑' j,u j x:=by
    simp_rw [root_wedge_metric_truncated_tsum d hr,←ENNReal.tsum_mul_right]
    exact lintegral_tsum (fun j=>(((root_wedge_metric_annulus_measurable (X:=X) d _).comp (measurable_const.prodMk measurable_id)).mul ha).aemeasurable)
  simp_rw [hEq]
  exact root_wedge_ennreal_dyadic ν u hM _ hB

end YauGap.Rotation
