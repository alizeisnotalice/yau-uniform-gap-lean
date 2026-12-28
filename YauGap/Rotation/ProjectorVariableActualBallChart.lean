module

public import YauGap.Rotation.ProjectorVariableActualVectorSmooth

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Sampling
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "T" x => (ℝ ∙ x)ᗮ

/-- The actual local closed physical ball on the sphere is the image of a
measurable orthogonal graph patch in the half tangent disk. -/
theorem projectorVariable_closed_ball_chart {x:V} (hx:‖x‖=1) {a:ℝ} (ha:0≤a) (ha':a<1/2):
    ∃U:Set (T x),MeasurableSet U ∧ U⊆ball 0 (1/2) ∧
      sphereVolumeChart x '' U=unitSphere n∩closedBall x a := by
  let C:=sphereVolumeChart x
  let U:=ball (0:T x) (1/2) ∩ C ⁻¹' closedBall x a
  refine ⟨U,isOpen_ball.measurableSet.inter ((measurableEmbedding_sphereVolumeChart x).measurable isClosed_closedBall.measurableSet),inter_subset_left,?_⟩
  ext q
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨norm_sphereVolumeChart_eq_one x hx u (by have h:=mem_ball.mp hu.1;rw [dist_zero_right] at h;linarith),hu.2⟩
  · intro hq
    obtain ⟨u,hu,rfl⟩:=(sphereVolumeChart_ball_sandwich x hx (by norm_num : (0:ℝ)<1/2) le_rfl).2
      ⟨mem_sphere.mpr (by rw [dist_zero_right];exact hq.1),mem_ball.mpr ((mem_closedBall.mp hq.2).trans_lt ha')⟩
    exact ⟨u,⟨hu,hq.2⟩,rfl⟩

/-- All actual vector smoothing bounds on an actual closed spherical patch,
without imposing an artificial chart-domain measurability hypothesis on
the selected surface measure. -/
theorem projectorVariable_vector_ball_smoothing {x:V} (hx:‖x‖=1) {Y:V → V} (hY:ContDiff ℝ ∞ Y)
    {R r ε κ L:ℝ} (hR:0<R) (hr:0<r) (hε:0<ε) (hε1:ε≤1) (hκ:0≤κ)
    (hSmall:R+ε*r≤1/16) (hL:0≤L) (hL':L<1/2)
    (hSupport:∀q∈unitSphere n,q∉ball x R → radialTangentField Y q=0)
    {μ:Measure V} [IsFiniteMeasure μ] (hμ:∀ᵐ q∂μ,q∈unitSphere n)
    (hGrowth:∀q∈unitSphere n∩closedBall x L,∀l,0<l → l≤6*r → μ (ball q l)≤ENNReal.ofReal (κ*l^n)) :
    let d:ℝ≥0∞:=n+2
    let v:ℝ:=(volumeChartUnitBall (n+1)).toReal
    let A:=∫⁻ q,ENNReal.ofReal (‖radialTangentField Y q‖^2)∂sphereVolume n
    let B:=∫⁻ q,ENNReal.ofReal (‖oneFormJetRep Y q‖^2)∂sphereVolume n
    ∃Z:V→V,ContDiff ℝ ∞ Z ∧
      (∀q∈unitSphere n,q∉closedBall x (2*(R+ε*r))→Z q=0) ∧
      (∫⁻ q,ENNReal.ofReal (‖Z q‖^2)∂sphereVolume n)≤d*2^(n+1)*A ∧
      (∫⁻ q,ENNReal.ofReal (‖fderiv ℝ Z q‖^2)∂sphereVolume n)≤d^2*2^(n+1)*8*B ∧
      (∫⁻ q in closedBall x L,ENNReal.ofReal (‖Z q-radialTangentField Y q‖^2)∂μ)≤
        d*ENNReal.ofReal (34*ε*(κ*6^n*r)/v)*8*B ∧
      (∀q,ENNReal.ofReal ((ε*r)^(n+1)*‖Z q‖^2)≤
        d*ENNReal.ofReal ((2:ℝ)^(2*(n+1))/v)*A) ∧
      (∫⁻ q in closedBall x L,ENNReal.ofReal (‖Z q‖^2)∂μ)≤
        d*(ENNReal.ofReal (2*(κ*6^n)/(v*r))*A + ENNReal.ofReal (8*(κ*6^n)*r/v)*8*B) := by
  intro d v A B
  obtain ⟨U,hUm,hUd,hUeq⟩:=projectorVariable_closed_ball_chart hx hL hL'
  have hI:μ.restrict (sphereVolumeChart x '' U)=μ.restrict (closedBall x L):=by
    rw [hUeq,inter_comm,←Measure.restrict_restrict isClosed_closedBall.measurableSet,
      Measure.restrict_eq_self_of_ae_mem hμ]
  have hG:∀q∈sphereVolumeChart x '' U,∀l,0<l → l≤6*r → μ (ball q l)≤ENNReal.ofReal (κ*l^n):=by
    rw [hUeq];exact hGrowth
  obtain ⟨Z,hZ,hS,h₀,h₁,hE,hSup,hRet⟩:=projectorVariable_vector_chart_smoothing hx hY hR hr hε hε1 hκ hSmall hSupport hUm hUd hG
  rw [hI] at hE hRet
  exact ⟨Z,hZ,hS,h₀,h₁,hE,hSup,hRet⟩

end YauGap.Rotation
