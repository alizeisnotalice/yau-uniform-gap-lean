module
public import YauGap.Rotation.RootWedgeTruncatedSchur
public import YauGap.Rotation.RootWedgeReverseSchur

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation

variable {X:Type*}[PseudoMetricSpace X][SecondCountableTopology X][MeasurableSpace X][BorelSpace X]

def projectedRegular_pairMass (μ τ : Measure X) (A:X→X→ℝ≥0∞) (r:ℝ) : ℝ≥0∞ :=
  ∫⁻ x,∫⁻ y,(ball x r).indicator (fun y=>A x y^2) y ∂μ ∂τ

theorem projectedRegular_angular_annulus (μ τ:Measure X) [SFinite μ][SFinite τ]
    (d:ℕ) {s κ:ℝ} (hs:0<s) (hκ:0≤κ) (hRow:∀x,μ (ball x s)≤ENNReal.ofReal (κ*s^d))
    (A:X→X→ℝ≥0∞) (hA:Measurable (Function.uncurry A)) :
    (∫⁻ x,(∫⁻ y,rootWedgeMetricAnnulus d s x y*A x y ∂μ)^2 ∂τ)≤
      ENNReal.ofReal (((2:ℝ)^d)^2*κ/s^d)*projectedRegular_pairMass μ τ A s := by
  let K:=rootWedgeMetricAnnulus (X:=X) d s
  let D:=ENNReal.ofReal ((2:ℝ)^d/s^d)
  let B:=ENNReal.ofReal ((2:ℝ)^d*κ)
  have hK:=root_wedge_metric_annulus_measurable (X:=X) d s
  have hPt (x y:X):K x y≤(ball x s).indicator (fun _=>D) y := by
    by_cases hy:y∈ball x s
    · rw [indicator_of_mem hy]
      exact root_wedge_metric_annulus_size d hs x y
    · rw [indicator_of_notMem hy]
      exact (root_wedge_metric_annulus_support d s x y hy).le
  have hMass (x:X):(∫⁻ y,K x y ∂μ)≤B := by
    calc
      _≤∫⁻ y,(ball x s).indicator (fun _=>D) y∂μ:=lintegral_mono (hPt x)
      _=D*μ (ball x s):=by rw [lintegral_indicator measurableSet_ball,lintegral_const,Measure.restrict_apply_univ]
      _≤D*ENNReal.ofReal (κ*s^d):=mul_le_mul_right (hRow x) _
      _=B:=by
        dsimp [B,D]
        rw [←ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
  have hSq (x:X) : (∫⁻ y,K x y*A x y ∂μ)^2≤
      B*(D*∫⁻ y,(ball x s).indicator (fun y=>A x y^2) y∂μ) := by
    have hAX:Measurable (A x):=hA.comp (measurable_const.prodMk measurable_id)
    refine (root_wedge_weighted_sq μ _ _ (hK.comp (measurable_const.prodMk measurable_id)) hAX).trans ?_
    refine mul_le_mul' (hMass x) ?_
    rw [←lintegral_const_mul _ ((hAX.pow_const 2).indicator measurableSet_ball)]
    apply lintegral_mono
    intro y
    change K x y*A x y^2≤D*(ball x s).indicator (fun y=>A x y^2) y
    by_cases hy:y∈ball x s
    · rw [indicator_of_mem hy]
      exact mul_le_mul_left (by simpa only [indicator_of_mem hy] using hPt x y) _
    · rw [indicator_of_notMem hy,mul_zero]
      simp [K,root_wedge_metric_annulus_support d s x y hy]
  have hJoint : Measurable (fun p:X×X=>(ball p.1 s).indicator (fun y=>A p.1 y^2) p.2) := by
    have he : (fun p:X×X=>(ball p.1 s).indicator (fun y=>A p.1 y^2) p.2)=
        {p:X×X|dist p.2 p.1<s}.indicator (fun p=>A p.1 p.2^2):=by
      funext p
      change (ball p.1 s).indicator (fun y=>A p.1 y^2) p.2=_
      by_cases hp:dist p.2 p.1<s
      · rw [indicator_of_mem (mem_ball.mpr hp),indicator_of_mem hp]
      · rw [indicator_of_notMem (fun h=>hp (mem_ball.mp h)),indicator_of_notMem hp]
    rw [he]
    exact (hA.pow_const 2).indicator (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  calc
    _≤∫⁻ x,B*(D*∫⁻ y,(ball x s).indicator (fun y=>A x y^2) y∂μ) ∂τ :=
      lintegral_mono hSq
    _=B*D*projectedRegular_pairMass μ τ A s:=by
      unfold projectedRegular_pairMass
      simp_rw [←mul_assoc]
      rw [lintegral_const_mul _ hJoint.lintegral_prod_right']
    _=_:=by
      dsimp [B,D]
      rw [←ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- Literal center angular Riesz estimate under exactly the positive
localized pair-energy condition used in the paper. -/
theorem projectedRegular_angular_center_schur (μ τ:Measure X) [SFinite μ][SFinite τ]
    (d:ℕ) {r κ T:ℝ} (hr:0<r) (hκ:0≤κ) (hT:0≤T)
    (hRow:∀x s,0<s→s≤r→μ (ball x s)≤ENNReal.ofReal (κ*s^d))
    (A:X→X→ℝ≥0∞) (hA:Measurable (Function.uncurry A))
    (hPair:∀s,0<s→s≤r→projectedRegular_pairMass μ τ A s≤ENNReal.ofReal (T*s^(d+1))) :
    (∫⁻ x,(∫⁻ y,rootWedgeMetricTruncated d r x y*A x y ∂μ)^2 ∂τ)≤
      12*ENNReal.ofReal (((2:ℝ)^d)^2*κ*T*r) := by
  let u (j:ℕ)(x:X):=∫⁻ y,rootWedgeMetricAnnulus d (rootWedgeDyadicRadius r j) x y*A x y∂μ
  have hM (j:ℕ):Measurable (u j):=
    ((root_wedge_metric_annulus_measurable (X:=X) d _).mul hA).lintegral_prod_right'
  have hB (j:ℕ): (∫⁻ x,(u j x)^2∂τ)≤ENNReal.ofReal ((1/2:ℝ)^j)*
      ENNReal.ofReal (((2:ℝ)^d)^2*κ*T*r):=by
    let s:=rootWedgeDyadicRadius r j
    have hs:0<s:=by unfold s rootWedgeDyadicRadius;positivity
    have hle:s≤r:=root_wedge_dyadicRadius_le hr.le _
    calc
      _≤ENNReal.ofReal (((2:ℝ)^d)^2*κ/s^d)*projectedRegular_pairMass μ τ A s:=
        projectedRegular_angular_annulus μ τ d hs hκ (fun x=>hRow x s hs hle) A hA
      _≤ENNReal.ofReal (((2:ℝ)^d)^2*κ/s^d)*ENNReal.ofReal (T*s^(d+1)):=
        mul_le_mul_right (hPair s hs hle) _
      _=_:=by
        rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [pow_succ]
        dsimp [s,rootWedgeDyadicRadius]
        field_simp <;> ring
  have hEq(x:X):(∫⁻ y,rootWedgeMetricTruncated d r x y*A x y∂μ)=∑' j,u j x:=by
    simp_rw [root_wedge_metric_truncated_tsum d hr,←ENNReal.tsum_mul_right]
    exact lintegral_tsum (fun j=>(((root_wedge_metric_annulus_measurable (X:=X) d _).comp
      (measurable_const.prodMk measurable_id)).mul (hA.comp (measurable_const.prodMk measurable_id))).aemeasurable)
  simp_rw [hEq]
  exact root_wedge_ennreal_dyadic τ u hM _ hB

end YauGap.Rotation
