module
public import YauGap.Rotation.IncrementSelectedPhysicalBridge

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling YauGap.Normalization YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
namespace YauGap.Rotation
variable {n:ℕ}{Ms:ℕ→Set (E (n+2))}{hMs:∀i,Hypersurface (Ms i)} {P:SelectedPhysicalData Ms hMs}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 1800000

def incrementSelectedErrPhysical (T:ActualSelectedSamplingFrame P hn)(i:ℕ)(j:ℤ)(Φ:ℝ→ℝ)(q:V):V:=
  let Q:=P.filtered (show 0<n by omega)
  (T.F.chi i j q*(deriv Φ (Q.f i q)-Φ (Q.f i q)/Q.f i q))•surfaceGradient (Q.M i) (Q.f i) q

theorem incrementSelectedErr_eq_physical (T:ActualSelectedSamplingFrame P hn)(i:ℕ)(j:ℤ)(hj:j∈T.F.I i)(Φ:ℝ→ℝ):
    let Q:=P.filtered (show 0<n by omega)
    EqOn (incrementSelectedErr T i j Φ) (fun q=>Q.κ i•incrementSelectedErrPhysical T i j Φ q) (Q.M i):=by
  dsimp only
  let Q:=P.filtered (show 0<n by omega)
  let H:=projectorVariable_frameContact T
  have hi:T.G.N ≤ i:=by by_contra h;simp [ActualSpatialCutoffFamily.I,h] at hj
  intro q hq
  by_cases hχ:T.F.chi i j q=0
  · simp [incrementSelectedErr,incrementSelectedErrPhysical,hχ]
  · have hw:q∈(T.G.D i hi).widerRegion (T.G.H i):=
      (H.actualSpatial_active_radius T.a_pos T.Cpos T.Kpos T.δpos T.cap_pos T.εpos i hi j hj q
        ((Q.hM i).2.2.1 q hq) (Or.inl hχ)).1
    have hf:1/4<Q.f i q:=by
      change q∈unitSphere n∧1/4<(Q.B i).value q∧_ at hw
      rw [(Q.B i).eqOn_value hq] at hw
      exact hw.2.1
    unfold incrementSelectedErr incrementSelectedErrPhysical
    dsimp only
    change Q.κ i•((T.F.chi i j q*(deriv Φ (Q.f i q)-Φ (Q.f i q)/max (1/4:ℝ) (Q.f i q)))•
      surfaceGradient (Q.M i) (Q.f i) q)=_
    rw [max_eq_right hf.le]

/-- Exact normalized pairing when the physical projector coefficient
uses the original f denominator on active support. -/
theorem increment_selected_error_pair_physical (T:ActualSelectedSamplingFrame P hn)
    (i:ℕ)(j:ℤ)(hj:j∈T.F.I i)(Φ:ℝ→ℝ)(hΦ:ContDiff ℝ ∞ Φ)
    (Y:V→V)(hY:ContinuousOn Y ((P.filtered (show 0<n by omega)).M i)):
    let Q:=P.filtered (show 0<n by omega)
    (∫q:S,⟪incrementSelectedErr T i j Φ q,Y q⟫_ℝ∂sphericalSurfaceMeasure (Q.M i))=
      W⁻¹*(∫q,⟪incrementSelectedErrPhysical T i j Φ q,Y q⟫_ℝ∂Q.area i):=by
  dsimp only
  let Q:=P.filtered (show 0<n by omega)
  have h:=increment_selected_error_pair T i j Φ hΦ Y hY
  refine h.trans ?_
  congr 1
  apply integral_congr_ae
  have hM:∀ᵐ q∂Q.area i,q∈Q.M i:=ae_smul_measure
    (ae_restrict_mem (μ:=(μHE[n]:Measure V)) (Q.hM i).1.measurableSet) _
  have hE:=incrementSelectedErr_eq_physical T i j hj Φ
  filter_upwards [hM] with q hq
  have he:=hE hq
  unfold incrementSelectedErr at he
  dsimp only at he
  change ⟪(T.F.chi i j q*(deriv Φ (Q.f i q)-Φ (Q.f i q)/max (1/4:ℝ) (Q.f i q)))•
    surfaceGradient (Q.M i) (Q.f i) q,Y q⟫_ℝ=⟪incrementSelectedErrPhysical T i j Φ q,Y q⟫_ℝ
  have hκ:0<Q.κ i:=P.hκ i
  change Q.κ i•((T.F.chi i j q*(deriv Φ (Q.f i q)-Φ (Q.f i q)/max (1/4:ℝ) (Q.f i q)))•
    surfaceGradient (Q.M i) (Q.f i) q)=Q.κ i•incrementSelectedErrPhysical T i j Φ q at he
  have hEq:=congrArg (fun v:V=>⟪v,Y q⟫_ℝ) he
  simp only [real_inner_smul_left] at hEq
  rw [real_inner_smul_left]
  exact mul_left_cancel₀ hκ.ne' hEq

end YauGap.Rotation
