module
public import YauGap.Rotation.ExponentialSmoothPushforward
public import YauGap.Rotation.ExponentialSmoothSection

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "B" => V→L[ℝ]V

variable {E H:Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- A smooth local receiver of arbitrary bounded measured data with a
rotation matrix label. The data may come from a volume field or a singular
surface measure. -/
def localSmoothReceiver {α:Type*} [MeasurableSpace α] (m:Measure α) (y:V)
    (D:B→ℝ)(Q:B→E→H)(R:α→B)(f:α→E)(x:V):H:=
  ∫ a,D (stabilizerValue 0 (smoothSection y x)*R a) •
    Q (stabilizerValue 0 (smoothSection y x)*R a) (f a) ∂m

theorem localSmoothReceiver_contDiffOn {α:Type*} [MeasurableSpace α] (m:Measure α) [IsFiniteMeasure m]
    (y:V) {D:B→ℝ} (hD:ContDiff ℝ ∞ D) {Q:B→E→H} (hQ:ContDiff ℝ ∞ (Function.uncurry Q))
    {R:α→B} (hR:Measurable R) {f:α→E}(hf:Measurable f)
    {A:ℝ}(hBds:∀a,‖R a‖≤A ∧ ‖f a‖≤A):
    ContDiffOn ℝ ∞ (localSmoothReceiver m y D Q R f) ({-y}ᶜ):=by
  let s:Set V:={-y}ᶜ
  let P(x:V)(z:B×E):B:=stabilizerValue 0 (smoothSection y x)*z.1
  have hs:IsOpen s:=isClosed_singleton.isOpen_compl
  have hP1:ContDiffOn ℝ ∞ (fun x:V=>stabilizerValue 0 (smoothSection y x)) s:=fun x hx=>
    (smoothSection_contDiffAt y (show x≠-y from hx)).contDiffWithinAt
  have hMap:MapsTo (Prod.fst:V×(B×E)→V) (s×ˢ (univ:Set (B×E))) s:=fun p hp=>hp.1
  have hP0:ContDiffOn ℝ ∞ (fun p:V×(B×E)=>stabilizerValue 0 (smoothSection y p.1)) (s×ˢ (univ:Set (B×E))):=
    hP1.comp contDiff_fst.contDiffOn hMap
  have hP:ContDiffOn ℝ ∞ (Function.uncurry P) (s×ˢ (univ:Set (B×E))):=
    hP0.mul (contDiff_fst.comp contDiff_snd).contDiffOn
  let F(x:V)(z:B×E):H:=D (P x z) • Q (P x z) z.2
  have hF:ContDiffOn ℝ ∞ (Function.uncurry F) (s×ˢ (univ:Set (B×E))):=
    (hD.contDiffOn.comp hP (fun _ _=>mem_univ _)).smul
      (hQ.contDiffOn.comp (hP.prodMk (contDiff_snd.comp contDiff_snd).contDiffOn) (fun _ _=>mem_univ _))
  have HB(a:α):‖(R a,f a)‖≤A:=by
    rw [Prod.norm_def]
    exact max_le (hBds a).1 (hBds a).2
  exact contDiffOn_integral_comp_bounded (m:=m) hs (hR.prodMk hf) HB hF

/-- The integral representing the true group average of any bounded
measurable field on the sphere, acted on by its actual rotation matrix. -/
def smoothVolumeReceiver (μ:Measure G) (D:B→ℝ) (Q:B→E→H) (f:S→E) (x:S):H:=
  ∫ U,D (stabilizerValue 0 U) • Q (stabilizerValue 0 U) (f (rotationEvaluation x U⁻¹))∂μ

/-- Exact local-coordinate formula, by genuine left Haar translation. -/
theorem smoothVolumeReceiver_local (μ:Measure G) [IsHaarMeasure μ]
    {D:B→ℝ}(hD:Continuous D) {Q:B→E→H}(hQ:Continuous (Function.uncurry Q))
    {f:S→E}(hf:Measurable f)(y x:S)(hne:(x:V)≠-(y:V)):
    smoothVolumeReceiver μ D Q f x=
      localSmoothReceiver μ (y:V) D Q (stabilizerValue 0) (fun U=>f (rotationEvaluation y U⁻¹)) (x:V):=by
  let R:=smoothSection (y:V) (x:V)
  have hR:rotationEvaluation y R=x:=smoothSection_sends y x hne
  let J(U:G):H:=D (stabilizerValue 0 U) • Q (stabilizerValue 0 U) (f (rotationEvaluation x U⁻¹))
  have hM:StronglyMeasurable J:=by
    have hU:Measurable (stabilizerValue (0:V)):=(isometry_stabilizerValue (0:V)).continuous.measurable
    have hV:Measurable (fun U:G=>f (rotationEvaluation x U⁻¹)):=hf.comp ((measurable_rotationEvaluation x).comp measurable_inv)
    exact (hD.comp (isometry_stabilizerValue (0:V)).continuous).stronglyMeasurable.smul
      (hQ.stronglyMeasurable.comp_measurable (hU.prodMk hV))
  have hP:=measurePreserving_mul_left μ R
  have hEq:(∫ U,J U∂μ)=∫ U,J (R*U)∂μ:=by
    exact (integral_map (μ:=μ) hP.measurable.aemeasurable hM.aestronglyMeasurable).symm.trans (by rw [hP.map_eq]) |>.symm
  change (∫ U,J U∂μ)=_
  rw [hEq]
  apply integral_congr_ae
  apply ae_of_all
  intro U
  have hE:rotationEvaluation x (R*U)⁻¹=rotationEvaluation y U⁻¹:=by
    rw [mul_inv_rev,rotationEvaluation_mul,←hR,rotationEvaluation_inv]
  change D (stabilizerValue 0 (R*U)) • Q (stabilizerValue 0 (R*U)) (f (rotationEvaluation x (R*U)⁻¹))=
    D (stabilizerValue 0 R*stabilizerValue 0 U) • Q (stabilizerValue 0 R*stabilizerValue 0 U) (f (rotationEvaluation y U⁻¹))
  rw [hE]
  rfl

theorem smoothVolumeReceiver_ext_local (μ:Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    {D:B→ℝ}(hD:ContDiff ℝ ∞ D) {Q:B→E→H}(hQ:ContDiff ℝ ∞ (Function.uncurry Q))
    {f:S→E}(hf:Measurable f){A:ℝ}(hfB:∀x,‖f x‖≤A)(y:S):
    ∃ F:V→H,ContDiffOn ℝ ∞ F ({-(y:V)}ᶜ) ∧
      ∀ x:S,(x:V)≠-(y:V)→F x=smoothVolumeReceiver μ D Q f x:=by
  refine ⟨localSmoothReceiver μ (y:V) D Q (stabilizerValue 0)
    (fun U=>f (rotationEvaluation y U⁻¹)),?_,?_⟩
  · apply localSmoothReceiver_contDiffOn μ (y:V) hD hQ (isometry_stabilizerValue (0:V)).continuous.measurable
      (hf.comp ((measurable_rotationEvaluation y).comp measurable_inv)) (A:=max 1 A)
    intro U
    exact ⟨(norm_unitary_le_one U.1.property).trans (le_max_left _ _),(hfB _).trans (le_max_right _ _)⟩
  · exact fun x hx=>(smoothVolumeReceiver_local μ hD.continuous hQ.continuous hf y x hx).symm

end YauGap.Rotation
