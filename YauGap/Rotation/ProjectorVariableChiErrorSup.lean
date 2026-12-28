module
public import YauGap.Rotation.ProjectorVariableChiErrorNorm
public import YauGap.Rotation.ProjectorVariableActualSpatialLocal

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation YauGap.Spectral
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "W" => Measure.real (roundVolume n) univ
variable {M:ℕ → Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:2 ≤ n}

theorem projectorChi_error_set_bdd (T:ActualSelectedSamplingFrame P hn)
    {d g Mass η C:ℝ}(hd:0<d)(hMass:0<Mass)(hη:0<η)(hηg:6*η ≤ g)(hη1:η ≤ 1/8)(hC:0 ≤ C)
    (hGrow:∀i j,j ∈ T.F.I i → ∀q ∈ projectorVariable_spatialS T d i j,q ∈ unitSphere n → 
      ∀l,0<l → l ≤ g*T.F.r i j → (P.filtered (show 0<n by omega)).area i (ball q l) ≤ 
        ENNReal.ofReal (Mass*(P.σ i/T.F.r i j)*l^n))
    (i:ℕ)(j:ℤ)(hj:j ∈ T.F.I i)(Φ:ℝ → ℝ)(hΦ:ContDiff ℝ ∞ Φ)(A:SelectedIncrementGraph T i j Φ):
    let Q:=P.filtered (show 0<n by omega)
    BddAbove (incrementErrorSet (Q.M i) (Q.c i) (fun q:S=>incrementSelectedErr T i j Φ q) (η*T.F.r i j) C):=by
  let Q:=P.filtered (show 0<n by omega)
  let r:=T.F.r i j
  let R:=η*r
  let Wall:=incrementSelectedWall T d i j
  let κ:=Mass*(Q.σ i/r)/Q.κ i
  obtain ⟨_,_,hB⟩:=increment_error_set_bdd n
  have hr:0<r:=(T.F.scale i j hj).1
  have hR:0<R:=mul_pos hη hr
  have hRs:R ≤ 1/8:=(mul_le_mul_of_nonneg_right hη1 hr.le).trans
    ((mul_le_mul_of_nonneg_left (T.F.scale i j hj).2 (by norm_num : (0:ℝ) ≤ 1/8)).trans_eq (mul_one _))
  have hκ:0 ≤ κ:=div_nonneg (mul_nonneg hMass.le (div_nonneg (Q.hσ i).le hr.le)) (Q.hκ i)
  have hWall:MeasurableSet Wall:=(Q.hM i).1.measurableSet.inter isClosed_cthickening.measurableSet
  have hWallM:Wall ⊆ Q.M i:=inter_subset_left
  have hG(q:V)(hq:q ∈ Wall)(s:ℝ)(hs:0<s)(hsR:s ≤ 6*R):
      surfaceMeasure (Q.M i) (ball q s) ≤ ENNReal.ofReal (κ*s^n):=by
    have hsr:s ≤ g*r:=hsR.trans (by dsimp[R];nlinarith only [mul_le_mul_of_nonneg_right hηg hr.le])
    have hh:=increment_selected_unweighted_growth P hn i
      (mul_nonneg (mul_nonneg hMass.le (div_nonneg (Q.hσ i).le hr.le)) (pow_nonneg hs.le _))
      (hGrow i j hj q hq.2 ((Q.hM i).2.2.1 q hq.1) s hs hsr)
    refine hh.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    dsimp[κ];ring
  exact hB (Q.hM i) (Q.hc i) hWall hWallM hR hRs hκ hC hG
    (fun q:S=>incrementSelectedErr T i j Φ q) (A.lead_err_memLp hΦ).2
    ((A.lead_support (d:=d)).mono fun q hq ho=>(hq ho).2)

set_option maxHeartbeats 3000000 in
/-- The actual χ profile error sequence, supremum only over genuine
inverse component tests at ηr, with normalized signed errors and no
extra local norm hypothesis. -/
theorem selected_projectorChi_error_sup_single (T:ActualSelectedSamplingFrame P hn)
    {d g Mass η C:ℝ}(hd:0<d)(hMass:0<Mass)(hη:0<η)(hηg:6*η ≤ g)(hη1:η ≤ 1/8)(hC:0 ≤ C)
    (hGrow:∀i j,j ∈ T.F.I i → ∀q ∈ projectorVariable_spatialS T d i j,q ∈ unitSphere n → 
      ∀l,0<l → l ≤ g*T.F.r i j → (P.filtered (show 0<n by omega)).area i (ball q l) ≤ 
        ENNReal.ofReal (Mass*(P.σ i/T.F.r i j)*l^n))
    (Φ:ℝ → ℝ)(hΦ:ContDiff ℝ ∞ Φ)(hc:HasCompactSupport Φ)
    (A:∀i j,j ∈ T.F.I i → SelectedIncrementGraph T i j Φ)
    (hAngular:∀d:ℝ,0<d → (∀i j,j ∈ T.F.I i → ∀q ∈ projectorVariable_spatialS T d i j,q ∈ unitSphere n → T.F.A i j q=1) → 
       ProjectorVariableSpatialPair T d):
    let Q:=P.filtered (show 0<n by omega)
    let Err i j (q:S):V:=incrementSelectedErr T i j Φ q
    let E i j:=incrementErrorSup (Q.M i) (Q.c i) (Err i j) (η*T.F.r i j) C
    (∀i j,j ∈ T.F.I i → 0 ≤ E i j ∧ ∀ b c,IncrementComponentTest (η*T.F.r i j) C b c → ∀ a z:Fin (n+2),
      incrementErrorValue (Q.M i) (Q.c i) (Err i j) b a z ≤ E i j) ∧
    Tendsto (fun i=>(∑j ∈ T.F.I i,(E i j)^2)/P.σ i) atTop (𝓝 0) := by
  let Q:=P.filtered (show 0<n by omega)
  let Err i j (q:S):V:=incrementSelectedErr T i j Φ q
  let E i j:=incrementErrorSup (Q.M i) (Q.c i) (Err i j) (η*T.F.r i j) C
  have hB i j (hj:j ∈ T.F.I i):BddAbove (incrementErrorSet (Q.M i) (Q.c i) (Err i j) (η*T.F.r i j) C):=
    projectorChi_error_set_bdd T hd hMass hη hηg hη1 hC hGrow i j hj Φ hΦ (A i j hj)
  have hR i j (hj:j ∈ T.F.I i):0 ≤ η*T.F.r i j:=mul_nonneg hη.le (T.F.scale i j hj).1.le
  constructor
  · intro i j hj
    obtain ⟨hE,hTest,_⟩:=increment_error_sup_spec (hR i j hj) hC (hB i j hj)
    exact ⟨hE,fun b c hbc a z=>hTest (hR i j hj) le_rfl b c a z hbc⟩
  · refine increment_error_sup_sequence T.F.I (fun i j=>η*T.F.r i j) P.σ P.hσ hR hC Q.M Q.c Err
      (Eventually.of_forall hB) ?_
    intro b c v e hTest
    have hTest' i j (hj:j ∈ T.F.I i):IncrementComponentTest (T.F.r i j) C (b i j) (c i j):=
      increment_component_test_mono (hR i j hj)
        ((mul_le_mul_of_nonneg_right (hη1.trans (by norm_num)) (T.F.scale i j hj).1.le).trans_eq (one_mul _))
        hC (hTest i j hj)
    have H:=selected_projectorVariable_actual_component_error T Φ hΦ hc hC b c e v hTest' hAngular
    have hH:=H.const_mul ((W⁻¹)^2)
    simp only [mul_zero] at hH
    apply hH.congr
    intro i
    rw [←mul_div_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [projectorChi_error_value_eq T i j hj Φ hΦ]
    change _=(W⁻¹*(|∫q,⟪incrementSelectedErrPhysical T i j Φ q,incrementSurfaceWedgeTest (Q.M i) (Q.c i)
        (coordinateVector (e i j)) (fun _=>coordinateVector (v i j)) (gradient (b i j).val) q⟫_ℝ∂Q.area i|+
      |∫q,incrementScalarDivTest (b i j).val (coordinateVector (v i j)) q*
        ⟪incrementSelectedErrPhysical T i j Φ q,coordinateVector (e i j)⟫_ℝ∂Q.area i|))^2
    rw [mul_pow]
    rfl

/-- A fixed finite original profile list, as consumed by the grouped
first-line estimate. Both E selection and the o(σ) limit are unconditional
after the independently proved actual angular-pair condition. -/
theorem selected_projectorChi_error_sup_list (T:ActualSelectedSamplingFrame P hn)
    {d g Mass η C:ℝ}(hd:0<d)(hMass:0<Mass)(hη:0<η)(hηg:6*η ≤ g)(hη1:η ≤ 1/8)(hC:0 ≤ C)
    (hGrow:∀i j,j ∈ T.F.I i → ∀q ∈ projectorVariable_spatialS T d i j,q ∈ unitSphere n → 
      ∀l,0<l → l ≤ g*T.F.r i j → (P.filtered (show 0<n by omega)).area i (ball q l) ≤ 
        ENNReal.ofReal (Mass*(P.σ i/T.F.r i j)*l^n))
    {ι:Type*}(J:Finset ι)(Φ:ι → ℝ → ℝ)
    (hΦ:∀m ∈ J,ContDiff ℝ ∞ (Φ m))(hc:∀m ∈ J,HasCompactSupport (Φ m))
    (A:∀i j,j ∈ T.F.I i → ∀m ∈ J,SelectedIncrementGraph T i j (Φ m))
    (hAngular:∀d:ℝ,0<d → (∀i j,j ∈ T.F.I i → ∀q ∈ projectorVariable_spatialS T d i j,q ∈ unitSphere n → T.F.A i j q=1) → 
       ProjectorVariableSpatialPair T d):
    let Q:=P.filtered (show 0<n by omega)
    ∃E:ℕ → ℤ → ι → ℝ,
    (∀i j,j ∈ T.F.I i → ∀m ∈ J,0 ≤ E i j m ∧ ∀ b c,IncrementComponentTest (η*T.F.r i j) C b c → ∀ a z:Fin (n+2),
      incrementErrorValue (Q.M i) (Q.c i) (fun q:S=>incrementSelectedErr T i j (Φ m) q) b a z ≤ E i j m) ∧
    Tendsto (fun i=>(∑j ∈ T.F.I i,∑m ∈ J,(E i j m)^2)/P.σ i) atTop (𝓝 0) := by
  let Q:=P.filtered (show 0<n by omega)
  let E i j m:=incrementErrorSup (Q.M i) (Q.c i) (fun q:S=>incrementSelectedErr T i j (Φ m) q) (η*T.F.r i j) C
  have h m (hm:m ∈ J):=selected_projectorChi_error_sup_single (n:=n) (hn:=hn) T hd hMass hη hηg hη1 hC hGrow (Φ m)
    (hΦ m hm) (hc m hm) (fun i j hj=>A i j hj m hm) hAngular
  refine ⟨E,fun i j hj m hm=>(h m hm).1 i j hj,?_⟩
  have hh m (hm:m ∈ J):Tendsto (fun i=>(∑j ∈ T.F.I i,(E i j m)^2)/P.σ i) atTop (𝓝 0):=(h m hm).2
  have hT:=tendsto_finsetSum J hh
  have hT':Tendsto (fun i=>∑m ∈ J,(∑j ∈ T.F.I i,(E i j m)^2)/P.σ i) atTop (𝓝 0):=by
    simpa only [Finset.sum_const_zero] using hT
  apply hT'.congr
  intro i
  rw [Finset.sum_comm (s:=T.F.I i) (t:=J),Finset.sum_div]

end YauGap.Rotation
