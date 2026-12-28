module
public import YauGap.Limit.ActualPoissonCanonicalTensor
public import YauGap.Hodge.WeakConstantGradientCharge
public import YauGap.Hodge.WeakStressBound
public import YauGap.Hodge.CoexactLimit

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Limit
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Derivative slot of the actual smooth one-form jet (volume). -/
def projectorAbstractTensorTest (Y:V→V) (hY:ContDiff ℝ ∞ Y) : Lp (CovariantTensor n) 2 (sphereVolume n) :=
  (WithLp.sndL 2 ℝ V (CovariantTensor n)).compLpL 2 (sphereVolume n) (oneFormJetL2 Y hY)

theorem projectorAbstractTensorTest_ae {Y:V→V} (hY:ContDiff ℝ ∞ Y) :
    (projectorAbstractTensorTest Y hY : V→CovariantTensor n) =ᵐ[sphereVolume n]
      fun q=>covariantCoordinates (covariantDerivative Y q) := by
  filter_upwards [(WithLp.sndL 2 ℝ V (CovariantTensor n)).coeFn_compLpL (oneFormJetL2 Y hY),
    oneFormJetL2_ae hY] with q hq hYq
  exact hq.trans (congrArg (WithLp.sndL 2 ℝ V (CovariantTensor n)) hYq)

theorem projectorAbstractTensorTest_norm_le {Y:V→V} (hY:ContDiff ℝ ∞ Y):
    ‖projectorAbstractTensorTest Y hY‖≤‖oneFormJetL2 Y hY‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _)
  filter_upwards [projectorAbstractTensorTest_ae hY,oneFormJetL2_ae hY] with q hq hJ
  rw [hq,hJ,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,oneFormJetRep_norm_sq]
  rw [covariantCoordinates_norm_sq,covariantEnergy]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Exact weak gradient-charge identity for the actual compensated
smooth chamber approximants, in the physical measures. -/
theorem projectorAbstract_smooth_weak {M:Set V}{c:Round n→Bool}
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {d:ℝ}(F:ActualSmoothPoissonCharge M c d)
    {Y:V→V}(hY:ContDiff ℝ ∞ Y):
    ⟪F.J hM,surfaceTangentFieldL2 hM Y hY⟫_ℝ =
      ⟪F.T hM hc,projectorAbstractTensorTest Y hY⟫_ℝ+
        (n:ℝ)*⟪F.p hM hc,oneFormValueL2 n (oneFormJetL2 Y hY)⟫_ℝ := by
  have hw:=weak_regularHessian_gradientCharge_constant hM hc F.hf F.radial F.laplace F.ha F.hb
    F.trace F.charge (Y:=fun _=>Y) (fun _ _ _=>hY.contDiffAt) (fun _ _=>rfl)
  rw [restrict_sphere_sdiff_hypersurface hM,←sphereVolume_eq_hausdorff_restrict] at hw
  change ⟪surfaceGradientL2 hM F.b (F.hb.of_le (by simp)),surfaceTangentFieldL2 hM Y hY⟫_ℝ = _
  rw [inner_surfaceGradient_traceField hM F.hb hY,←hw,L2.inner_def,L2.inner_def,←integral_const_mul]
  rw [←integral_add (L2.integrable_inner _ _) ((L2.integrable_inner _ _).const_mul _)]
  apply integral_congr_ae
  filter_upwards [actualChamberPL2_ae hM hc F.hf,actualChamberTL2_ae hM hc F.hf,
    projectorAbstractTensorTest_ae hY,oneFormValueL2_smooth_ae hY] with q hp ht hJ hV
  change _=⟪actualChamberTL2 hM hc F.hf q,projectorAbstractTensorTest Y hY q⟫_ℝ+
      (n:ℝ)*⟪actualChamberPL2 hM hc F.hf q,oneFormValueL2 n (oneFormJetL2 Y hY) q⟫_ℝ
  rw [hp,ht,hJ,hV]
  unfold actualChamberP actualChamberT glueSphereRegions Set.piecewise
  split <;> dsimp only <;> rw [covariantTensorPair_eq_inner]

/-- Actual canonical regular Hessian and gradient of the compensated
sphere single-layer potential, with arbitrary smooth charge (not necessarily
mean zero).  The full weak divergence follows by the genuine strong limits. -/
theorem projectorAbstract_canonical_weak {M:Set V}{c:Round n→Bool}
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b)
    {Y:V→V}(hY:ContDiff ℝ ∞ Y):
    ⟪surfaceGradientL2 hM b (hb.of_le (by simp)),surfaceTangentFieldL2 hM Y hY⟫_ℝ =
      ⟪actualCanonicalPoissonT hM hc hn b hb,projectorAbstractTensorTest Y hY⟫_ℝ+
        (n:ℝ)*⟪sphereGradientVolume n (spherePoissonJet hM (surfaceL2 hM b hb.continuous)),
          oneFormValueL2 n (oneFormJetL2 Y hY)⟫_ℝ := by
  obtain ⟨F,_,hJ,hP,hT⟩:=actualCanonicalPoissonT_approx hM hc hn hb
  have hL:=hJ.inner (tendsto_const_nhds (x:=surfaceTangentFieldL2 hM Y hY)) (𝕜:=ℝ)
  have hR:=(hT.inner (tendsto_const_nhds (x:=projectorAbstractTensorTest Y hY)) (𝕜:=ℝ)).add
    ((hP.inner (tendsto_const_nhds (x:=oneFormValueL2 n (oneFormJetL2 Y hY))) (𝕜:=ℝ)).const_mul (n:ℝ))
  exact tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall fun j=>
    (projectorAbstract_smooth_weak hM hc (F j) hY).symm))

theorem projectorAbstract_canonical_dual {M:Set V}{c:Round n→Bool}
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b)
    {t p:ℝ}(ht:‖actualCanonicalPoissonT hM hc hn b hb‖≤t)(hp:0≤p)
    (hP:∀Y:V→V,∀hY:ContDiff ℝ ∞ Y,
      |⟪sphereGradientVolume n (spherePoissonJet hM (surfaceL2 hM b hb.continuous)),
        oneFormValueL2 n (oneFormJetL2 Y hY)⟫_ℝ|≤p*‖oneFormJetL2 Y hY‖)
    {Y:V→V}(hY:ContDiff ℝ ∞ Y):
    |⟪surfaceGradientL2 hM b (hb.of_le (by simp)),surfaceTangentFieldL2 hM Y hY⟫_ℝ|≤
      (t+(n:ℝ)*p)*‖oneFormJetL2 Y hY‖ := by
  rw [projectorAbstract_canonical_weak hM hc hn hb hY]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ))]
  refine (add_le_add ((abs_real_inner_le_norm _ _).trans (mul_le_mul ht
      (projectorAbstractTensorTest_norm_le hY) (norm_nonneg _) ((norm_nonneg _).trans ht)))
    (mul_le_mul_of_nonneg_left (hP Y hY) (by positivity))).trans_eq ?_
  ring
end YauGap.Rotation
