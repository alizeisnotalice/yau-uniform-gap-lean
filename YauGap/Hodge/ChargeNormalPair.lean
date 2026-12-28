module

public import YauGap.Hodge.CenteredStress
public import YauGap.Hodge.ScaledBudget

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Separation YauGap.Resolvent YauGap.Normal YauGap.Spectral

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)}

/-- Exact inequality for an actual smooth neighboring centered normal pair:
the coexact trace pairing is controlled by the regular Reilly cross energy
and the volume-centered scalar of the true Poisson solution. -/
theorem adjacent_normal_coexact_bound (hM : Hypersurface M) (hn : 0<n)
    {s : ℝ} (hs : 0<s) (k j : testSpace hM)
    (hPair : IsNormalPair hM (embed hM k).val (s⁻¹ • (embed hM j).val))
    (V : ℕ→LocalAmbient n→LocalAmbient n) (hV : ∀ i, ContDiff ℝ ∞ (V i))
    {z : OneFormJetL2 n} {η : VectorL2 M}
    (hz : Tendsto (fun i=>oneFormJetL2 (V i) (hV i)) atTop (𝓝 z))
    (hη : Tendsto (fun i=>surfaceTangentFieldL2 hM (V i) (hV i)) atTop (𝓝 η)) :
    |⟪j.val.snd,η⟫_ℝ|≤
      (Real.sqrt (2*s*B hM k j)+(n:ℝ)*Real.sqrt (n+2)*
        ‖sphereValueL2 n (spherePoissonJet hM (embed hM j).val).val‖)*‖z‖ := by
  obtain ⟨a,ha,hka⟩ := represent hM k
  have hka' : (embed hM k).val=surfaceL2 hM a ha.continuous := congrArg WithLp.fst hka
  obtain ⟨c,hc⟩ := Separation.exists_global_sides hM hn
  obtain ⟨A⟩ := exists_actualChamberExtension hM hc ha
  let f := radialExtension ∘ A.chambers
  obtain ⟨hf,hRad,hHar,hTr⟩ := radial_sides_of_ae_valueSlot hM hc ha A.smooth A.rep
  obtain ⟨b,hb,hB,hP,_,_,hHess,_⟩ := normalPair_reilly_of_ae_valueSlot hM hc ha A.smooth A.rep
  let G := surfaceL2 hM b hb.continuous
  have hG : G=s⁻¹ • (embed hM j).val :=
    Reciprocal.unique (centered hM) (inverseNormal hM) hP (hka' ▸ hPair)
  have hj : j.val.fst=s • G := by
    change (embed hM j).val=_
    rw [hG,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  have hj' : j.val=s • smoothPair hM b hb := by
    have h' : inClosure hM j=s • smoothGraphVector hM b hb := by
      apply injective_Jambient hM
      exact hj
    exact congrArg Subtype.val h'
  have hBkj : B hM k j=s*thresholdForm M a b := by
    rw [B_apply]
    change ⟪k.val.snd,j.val.snd⟫_ℝ-(n:ℝ)/2*⟪k.val.fst,j.val.fst⟫_ℝ=_
    rw [hka,hj']
    change ⟪surfaceGradientL2 hM a (ha.of_le (by simp : (1:ℕ∞ω)≤∞)),
      s • surfaceGradientL2 hM b (hb.of_le (by simp : (1:ℕ∞ω)≤∞))⟫_ℝ-
      (n:ℝ)/2*⟪surfaceL2 hM a ha.continuous,s • surfaceL2 hM b hb.continuous⟫_ℝ=_
    rw [real_inner_smul_right,real_inner_smul_right,inner_surfaceGradientL2,inner_surfaceL2,thresholdForm]
    ring
  let d := sphereJetAverage n (gluedHarmonicSideJet hM hc a ha)
  have hηB := weak_gradientCharge_centered_coexact_bound hM hc hf
    (fun s _ _ => Eventually.of_forall (hRad s)) hHar ha hb hTr hB d V hV hz hη
  have hμ : sphereVolume n=(μHE[n+1] : Measure (LocalAmbient n)).restrict (sphere 0 1 \ M) :=
    sphereVolume_eq_chamberVolume hM
  have hHE : (∫ q in sphere 0 1 \ M,glueSphereRegions M c (sphereHessianSquared ∘ f) q ∂μHE[n+1])=
    2*thresholdForm M a b := by simpa only [← hμ,f] using hHess
  have hValue := normal_chain_centered_value_ae hM hc hb A hP
  have hVal : (∫ q in sphere 0 1 \ M,(glueSphereRegions M c f q-d)^2 ∂μHE[n+1])=
      ‖sphereValueL2 n (spherePoissonJet hM G).val‖^2 := by
    rw [← hμ,← real_inner_self_eq_norm_sq,L2.inner_def]
    have hI (u : LocalAmbient n→ℝ) : (∫ q,u q ∂sideMeasure (unitSphere n))=
        ∫ q,u q ∂sphereVolume n := by rw [sideMeasure_unitSphere]
    rw [hI]
    have hS : ∀ᵐ q ∂sphereVolume n, q∈sphere (0:LocalAmbient n) 1 \ M := by
      rw [hμ]
      exact ae_restrict_mem (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
    apply integral_congr_ae
    filter_upwards [hS,hValue] with q hq hval
    have hq₁ : ‖q‖=1 := by simpa only [mem_sphere,dist_zero_right] using hq.1
    have hE : glueSphereRegions M c f q=A.value q := by
      classical
      by_cases hF : q∈region M c false <;>
        simp [f,ActualChamberExtension.value,glueSphereRegions,hF,radialExtension_eq_on_unit _ hq₁]
    rw [hE,show sphereValueL2 n (spherePoissonJet hM G).val q=A.value q-d from hval]
    rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  rw [hHE,hVal,Real.sqrt_sq (norm_nonneg _)] at hηB
  have hJ : (embed hM j).val=s • G := hj
  have hJV : ‖sphereValueL2 n (spherePoissonJet hM (embed hM j).val).val‖=
      s*‖sphereValueL2 n (spherePoissonJet hM G).val‖ := by
    rw [hJ,map_smul]
    change ‖sphereValueL2 n (s • (spherePoissonJet hM G).val)‖=_
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  have hη' : |⟪j.val.snd,η⟫_ℝ|=s*|⟪surfaceGradientL2 hM b (hb.of_le (by simp : (1:ℕ∞ω)≤∞)),η⟫_ℝ| := by
    rw [hj']
    change |⟪s • surfaceGradientL2 hM b (hb.of_le (by simp : (1:ℕ∞ω)≤∞)),η⟫_ℝ|=_
    rw [real_inner_smul_left,abs_mul,abs_of_pos hs]
  rw [hη',hJV,hBkj,show 2*s*(s*thresholdForm M a b)=s^2*(2*thresholdForm M a b) by ring,
    Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs.le]
  exact (mul_le_mul_of_nonneg_left hηB hs.le).trans_eq (by ring)

end YauGap.Hodge
