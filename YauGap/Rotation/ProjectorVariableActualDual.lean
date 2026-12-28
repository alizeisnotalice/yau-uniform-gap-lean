module

public import YauGap.Normalization.SelectedPhysicalHodge
public import YauGap.Hodge.ChargeNormalPair
public import YauGap.Frequency.PhysicalHodgeBridge
public import YauGap.Hodge.WeakStressBound

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Geometry YauGap.Limit YauGap.Separation YauGap.Harmonic YauGap.Resolvent
open YauGap.Normal YauGap.Intrinsic YauGap.Frequency YauGap.Spectral YauGap.Hodge YauGap.Normalization

namespace YauGap.Rotation

variable {n:ℕ} {M:ℕ→Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)}
local notation "V" => LocalAmbient n

/-- The small distributional gradient-charge dual constant for the actual
same selected filterF. The centered volume offset is handled by the true
adjacent normal-pair estimate, not by an ambient measure replacement. -/
theorem selected_projectorVariable_dual_small (P:SelectedPhysicalData M hM) (hn:0<n) :
    ∃ e:ℕ→ℝ,(∀i,0≤e i) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ (i:ℕ) (Y:V→V) (hY:ContDiff ℝ ∞ Y),
        |∫ q,⟪surfaceGradient (M (P.k i)) ((P.filtered hn).f i) q,radialTangentField Y q⟫_ℝ
            ∂(P.filtered hn).area i|≤
          Real.sqrt (P.σ i)*e i*‖oneFormJetL2 Y hY‖ := by
  let t i := P.σ i/P.κ i
  have ht (i:ℕ):0<t i:=div_pos (P.hσ i) (P.hκ i)
  let J i:=filterJ (hM (P.k i)) hn (ht i) (P.u i)
  let F i:=filterF (hM (P.k i)) hn (ht i) (P.u i)
  let j i:=centeredPhysicalTest (hM (P.k i)) (J i)
  let f i:=centeredPhysicalTest (hM (P.k i)) (F i)
  let W i:=‖sphereValueL2 n (spherePoissonJet (hM (P.k i)) ((F i).vec (hM (P.k i)))).val‖
  let e i:=Real.sqrt (2*P.κ i*B (hM (P.k i)) (j i) (f i))+
    (n:ℝ)*Real.sqrt (n+2)*(P.κ i/Real.sqrt (P.σ i)*W i)
  have hJ (i:ℕ):(J i).vec (hM (P.k i))∈centered (hM (P.k i)):=
    physicalFilter_centered (hM (P.k i)) hn (ht i) (n+8) (n+9) (by omega) (P.u i)
  have hF (i:ℕ):(F i).vec (hM (P.k i))∈centered (hM (P.k i)):=
    physicalFilter_centered (hM (P.k i)) hn (ht i) (n+8) (n+8) (by omega) (P.u i)
  have hB (i:ℕ):0≤B (hM (P.k i)) (j i) (f i):=by
    -- The actual adjacent pair is positive by the regular Reilly identity.
    have hCross := (P.filtered hn).A i |>.normalPair_hessianEnergy ((P.filtered hn).B i)
      ((P.filtered hn).hκ i) ((P.filtered hn).hσ i) ((P.filtered hn).pair i)
    have hN : 0≤(P.filtered hn).σ i*(∫ q,((P.filtered hn).A i).hessianEnergyDensity q∂sphereVolume n):=
      mul_nonneg ((P.filtered hn).hσ i).le
        (integral_nonneg_of_ae ((P.filtered hn).A i).ae_hessianEnergyDensity_nonneg)
    rw [hCross] at hN
    have hRepJ:=centeredPhysicalTest_repr_of_centered (hM (P.k i)) (J i) (hJ i)
    have hRepF:=centeredPhysicalTest_repr_of_centered (hM (P.k i)) (F i) (hF i)
    have he:B (hM (P.k i)) (j i) (f i)=thresholdForm (M (P.k i)) (J i).value (F i).value:=by
      rw [B_apply]
      change ⟪(j i).val.snd,(f i).val.snd⟫_ℝ-(n:ℝ)/2*⟪(j i).val.fst,(f i).val.fst⟫_ℝ=_
      rw [hRepJ,hRepF]
      change ⟪surfaceGradientL2 (hM (P.k i)) (J i).value ((J i).smooth.of_le (by simp : (1:ℕ∞ω)≤(∞:ℕ∞ω))),
        surfaceGradientL2 (hM (P.k i)) (F i).value ((F i).smooth.of_le (by simp : (1:ℕ∞ω)≤(∞:ℕ∞ω)))⟫_ℝ-
          (n:ℝ)/2*⟪surfaceL2 (hM (P.k i)) (J i).value (J i).smooth.continuous,surfaceL2 (hM (P.k i)) (F i).value (F i).smooth.continuous⟫_ℝ=_
      rw [inner_surfaceGradientL2,inner_surfaceL2,thresholdForm]
    rw [he]
    change 0≤2*(P.κ i*thresholdForm (M (P.k i)) (J i).value (F i).value) at hN
    exact nonneg_of_mul_nonneg_right (by nlinarith only [hN]) (P.hκ i)
  have hCross := physicalFilter_pair_cross_test_tendsto hn (fun i=>M (P.k i)) (fun i=>hM (P.k i))
    t P.κ ht P.hκ P.u (n+8) (n+9) (n+7) (n+8) (n+8) P.defect_zero
  have he1:Tendsto (fun i=>Real.sqrt (2*P.κ i*B (hM (P.k i)) (j i) (f i))) atTop (𝓝 0):=by
    have h2:Tendsto (fun i=>2*(P.κ i*B (hM (P.k i)) (j i) (f i))) atTop (𝓝 0):=by
      simpa [J,F,j,f,filterJ,filterF,zero_mul,mul_zero] using hCross.const_mul 2
    simpa [mul_assoc,Real.sqrt_zero] using h2.sqrt
  have he2:Tendsto (fun i=>(P.κ i/Real.sqrt (P.σ i))*W i) atTop (𝓝 0):=P.hodge_bulk_F hn
  refine ⟨e,fun i=>by dsimp [e,W]; exact add_nonneg (Real.sqrt_nonneg _) (by have hk:0<P.κ i:=P.hκ i; positivity),?_,?_⟩
  · simpa only [e,zero_add,mul_zero] using he1.add (he2.const_mul ((n:ℝ)*Real.sqrt (n+2)))
  intro i Y hY
  have hjv:=embed_centeredPhysicalTest_val (hM (P.k i)) (J i) (hJ i)
  have hfv:=embed_centeredPhysicalTest_val (hM (P.k i)) (F i) (hF i)
  have hPair : IsNormalPair (hM (P.k i)) (embed (hM (P.k i)) (j i)).val
      ((t i)⁻¹ • (embed (hM (P.k i)) (f i)).val) := by
    change IsNormalPair (hM (P.k i)) (embed (hM (P.k i)) (centeredPhysicalTest (hM (P.k i)) (J i))).val
      ((t i)⁻¹ • (embed (hM (P.k i)) (centeredPhysicalTest (hM (P.k i)) (F i))).val)
    rw [hjv,hfv,show (t i)⁻¹=P.κ i/P.σ i by dsimp [t]; field_simp]
    exact (filtered_adjacent_pairs (hM (P.k i)) hn (P.hκ i) (P.hσ i) (P.u i)).2.1
  have hh:=adjacent_normal_coexact_bound (hM (P.k i)) hn (ht i) (j i) (f i) hPair
    (fun _=>Y) (fun _=>hY) tendsto_const_nhds tendsto_const_nhds
  change |⟪(f i).val.snd,surfaceTangentFieldL2 (hM (P.k i)) Y hY⟫_ℝ|≤_ at hh
  have heF:=centeredPhysicalTest_repr_of_centered (hM (P.k i)) (F i) (hF i)
  rw [heF] at hh
  change |⟪surfaceGradientL2 (hM (P.k i)) (F i).value
    ((F i).smooth.of_le (by simp : (1:ℕ∞ω)≤(∞:ℕ∞ω))),surfaceTangentFieldL2 (hM (P.k i)) Y hY⟫_ℝ|≤_
    at hh
  rw [inner_surfaceGradient_traceField (hM (P.k i)) (F i).smooth, hfv] at hh
  change |∫ q in M (P.k i),⟪surfaceGradient (M (P.k i)) (F i).value q,radialTangentField Y q⟫_ℝ ∂μHE[n]|≤_ at hh
  change |∫ q,⟪surfaceGradient (M (P.k i)) (F i).value q,radialTangentField Y q⟫_ℝ
    ∂(ENNReal.ofReal (P.κ i)•surfaceMeasure (M (P.k i)))|≤_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (P.hκ i).le,smul_eq_mul,abs_mul,abs_of_pos (P.hκ i)]
  refine (mul_le_mul_of_nonneg_left hh (P.hκ i).le).trans_eq ?_
  have hroot : Real.sqrt (P.σ i)*Real.sqrt (2*P.κ i*B (hM (P.k i)) (j i) (f i))=
      P.κ i*Real.sqrt (2*t i*B (hM (P.k i)) (j i) (f i)) := by
    rw [←Real.sqrt_mul (P.hσ i).le,←Real.sqrt_sq (P.hκ i).le,←Real.sqrt_mul (sq_nonneg (P.κ i))]
    congr 1
    dsimp [t]
    field_simp
    rw [Real.sqrt_sq (P.hκ i).le]
  dsimp only [e,W]
  rw [mul_add,hroot]
  have hσr:=Real.sqrt_pos.2 (P.hσ i)
  field_simp [hσr.ne']

end YauGap.Rotation
