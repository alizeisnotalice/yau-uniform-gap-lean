module

public import YauGap.Rotation.ProjectorVariableActualChartSmooth
public import YauGap.Rotation.ProjectorVariableActualVectorSumMeasure
public import YauGap.Rotation.ProjectorVariableActualVectorJet

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Sampling
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "T" x => (ℝ ∙ x)ᗮ

set_option maxHeartbeats 700000 in
/-- Actual local smoothing for all tangent-vector coordinates, with physical
support, discarded and retained trace, squared supremum, and bulk first-order
budgets. All constants depend only on dimension and the smoothing parameter. -/
theorem projectorVariable_vector_chart_smoothing {x:V} (hx:‖x‖=1) {Y:V → V} (hY:ContDiff ℝ ∞ Y)
    {R r ε κ:ℝ} (hR:0<R) (hr:0<r) (hε:0<ε) (hε1:ε≤1) (hκ:0≤κ)
    (hSmall:R+ε*r≤1/16) (hSupport:∀q∈unitSphere n,q∉ball x R → radialTangentField Y q=0)
    {μ:Measure V} [IsFiniteMeasure μ] {U:Set (T x)} (hUmeas:MeasurableSet U) (hU:U⊆ball 0 (1/2))
    (hGrowth:∀q∈sphereVolumeChart x '' U,∀l,0<l → l≤6*r → μ (ball q l)≤ENNReal.ofReal (κ*l^n)) :
    let d:ℝ≥0∞:=n+2
    let v:ℝ:=(volumeChartUnitBall (n+1)).toReal
    let A:=∫⁻ q,ENNReal.ofReal (‖radialTangentField Y q‖^2)∂sphereVolume n
    let B:=∫⁻ q,ENNReal.ofReal (‖oneFormJetRep Y q‖^2)∂sphereVolume n
    ∃Z:V→V,ContDiff ℝ ∞ Z ∧
      (∀q∈unitSphere n,q∉closedBall x (2*(R+ε*r))→Z q=0) ∧
      (∫⁻ q,ENNReal.ofReal (‖Z q‖^2)∂sphereVolume n)≤d*2^(n+1)*A ∧
      (∫⁻ q,ENNReal.ofReal (‖fderiv ℝ Z q‖^2)∂sphereVolume n)≤d^2*2^(n+1)*8*B ∧
      (∫⁻ q in sphereVolumeChart x '' U,ENNReal.ofReal (‖Z q-radialTangentField Y q‖^2)∂μ)≤
        d*ENNReal.ofReal (34*ε*(κ*6^n*r)/v)*8*B ∧
      (∀q,ENNReal.ofReal ((ε*r)^(n+1)*‖Z q‖^2)≤
        d*ENNReal.ofReal ((2:ℝ)^(2*(n+1))/v)*A) ∧
      (∫⁻ q in sphereVolumeChart x '' U,ENNReal.ofReal (‖Z q‖^2)∂μ)≤
        d*(ENNReal.ofReal (2*(κ*6^n)/(v*r))*A + ENNReal.ofReal (8*(κ*6^n)*r/v)*8*B) := by
  intro d v A B
  let w:ℝ:=(volume (closedBall (0:T x) 1)).toReal
  obtain ⟨hv,hvw⟩:=projectorVariable_chart_volume_lower hx
  have hw:0<w:=hv.trans_le hvw
  have hInv (a:ℝ) (ha:0≤a):a/w≤a/v:=div_le_div_of_nonneg_left ha hv hvw
  have hR1:R≤1/8:=by linarith only [hSmall,mul_pos hε hr]
  choose z hz hS h₀ h₁ hE hSup hT using fun a:Fin (n+2)=>
    projectorVariable_chart_smoothing_full hx hY hR hr hε hε1 hκ hSmall hSupport a hUmeas hU hGrowth
  let Z:=projectorVariableCoordinateVector z
  have hAeq (c:ℝ≥0∞): (∑ _a:Fin (n+2),c)=d*c:=by simp [d]
  have hSph : ∀ᵐ q∂μ.restrict (sphereVolumeChart x '' U),‖q‖=1:=by
    filter_upwards [ae_restrict_mem ((measurableEmbedding_sphereVolumeChart x).measurableSet_image' hUmeas)] with q hq
    obtain ⟨u,hu,rfl⟩:=hq
    exact norm_sphereVolumeChart_eq_one x hx u (by have h:=mem_ball.mp (hU hu);rw [dist_zero_right] at h;linarith)
  refine ⟨Z,projectorVariable_coordinateVector_smooth hz,?_,?_,?_,?_,?_,?_⟩
  · intro q hq hOff
    unfold Z projectorVariableCoordinateVector
    simp only [(hS _ q hq hOff).1,zero_smul,Finset.sum_const_zero]
  · rw [projectorVariable_vector_sum_measure z hz]
    exact (Finset.sum_le_sum fun a _=>h₀ a).trans_eq (by rw [hAeq,mul_assoc])
  · refine (projectorVariable_vector_derivative_measure z hz _).trans ?_
    calc
      _≤d*∑ _a:Fin (n+2),2^(n+1)*8*B:=mul_le_mul' (by rw [ENNReal.ofReal_add (by positivity) (by norm_num),ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]) (Finset.sum_le_sum fun a _=>h₁ a)
      _=_:=by rw [hAeq,pow_two];ac_rfl
  · rw [projectorVariable_vector_error_measure z hz hY _ hSph]
    calc
      _≤∑ _a:Fin (n+2),ENNReal.ofReal (34*ε*(κ*6^n*r)/w)*8*B:=Finset.sum_le_sum fun a _=>hE a
      _≤∑ _a:Fin (n+2),ENNReal.ofReal (34*ε*(κ*6^n*r)/v)*8*B:=Finset.sum_le_sum fun _ _=>
        mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (hInv _ (by positivity))) le_rfl) le_rfl
      _=_:=by rw [hAeq];ac_rfl
  · intro q
    rw [projectorVariable_coordinateVector_norm_sq]
    have hSup' a:ENNReal.ofReal ((ε*r)^(n+1)*(z a q)^2)≤ENNReal.ofReal ((2:ℝ)^(2*(n+1))/v)*A:=by
      have hY0: (∫⁻ u,ENNReal.ofReal (‖projectorVariableChartPull x Y a u‖^2))≤A:=
        (projectorVariable_chartPull_energy hx hY hR hR1 hSupport a).1
      have hFC:HasCompactSupport (projectorVariableChartPull x Y a):=(isCompact_closedBall _ _).of_isClosed_subset
        isClosed_closure (projectorVariable_chartPull_value_support hx hR hR1 hSupport a).2
      have hF₂:MemLp (projectorVariableChartPull x Y a) 2 volume:=(projectorVariable_chartPull_smooth hY a).continuous.memLp_of_hasCompactSupport hFC
      have hInt:=ofReal_integral_eq_lintegral_ofReal (hF₂.integrable_norm_pow (by decide)) (Eventually.of_forall fun _=>sq_nonneg _)
      have hh:=hSup a q
      rw [Real.norm_eq_abs,sq_abs] at hh
      have hK:((2:ℝ)^(n+1)/w)^2*w=(2:ℝ)^(2*(n+1))/w:=by rw [div_pow,←pow_mul,Nat.mul_comm (n+1) 2];field_simp [hw.ne']
      rw [hK] at hh
      refine (ENNReal.ofReal_le_ofReal hh).trans ?_
      rw [ENNReal.ofReal_mul (by positivity),hInt]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hInv _ (by positivity))) hY0
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity)]
    exact (Finset.sum_le_sum fun a _=>hSup' a).trans_eq (by rw [hAeq];ac_rfl)
  · rw [projectorVariable_vector_sum_measure z hz]
    calc
      _≤∑ _a:Fin (n+2),(ENNReal.ofReal (2*(κ*6^n)/(w*r))*A+ENNReal.ofReal (8*(κ*6^n)*r/w)*8*B):=Finset.sum_le_sum fun a _=>hT a
      _≤∑ _a:Fin (n+2),(ENNReal.ofReal (2*(κ*6^n)/(v*r))*A+ENNReal.ofReal (8*(κ*6^n)*r/v)*8*B):=by
        apply Finset.sum_le_sum;intro a _
        apply add_le_add
        · apply mul_le_mul' _ le_rfl
          exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) (mul_pos hv hr) (mul_le_mul_of_nonneg_right hvw hr.le))
        · exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (hInv _ (by positivity))) le_rfl) le_rfl
      _=_:=by rw [hAeq]

end YauGap.Rotation
