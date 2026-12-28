module

public import YauGap.Rotation.ProjectorVariableActualCrossBudget
public import YauGap.Rotation.ProjectorVariableActualSurfaceBudget
public import YauGap.Rotation.ProjectorDiscardedResidual

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Separation YauGap.Spectral YauGap.Intrinsic YauGap.Resolvent

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The actual selected filtered charge loses vanishing derivative energy on
the discarded union. Both cutoff tests are genuinely derived from patch
geometry, with the true glued harmonic extension for the cross term. -/
theorem selected_projectorVariable_discarded_energy {M:ℕ → Set V} {hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM) (hn:0<n)
    {ι:Type*} (I:ℕ → Finset ι) (S:ℕ → ι → Set V) (r:ℕ → ι → ℝ) (rMax:ℕ → ℝ)
    (ψ:ℕ → V → ℝ) (hψ:∀i,ContDiff ℝ ∞ (ψ i))
    (bad:ℕ → Set V) (hBad:∀i,MeasurableSet (bad i))
    {B D L C K F:ℝ} (hB:0≤B) (hD:0≤D) (hL:0≤L) (hC:0≤C) (hK:0≤K) (hF:0≤F)
    (hS:∀i j,j∈I i → MeasurableSet (S i j))
    (hr:∀i j,j∈I i → r i j∈Ioc (0:ℝ) 1)
    (hrMax:∀i j,j∈I i → r i j≤rMax i) (hMax:Tendsto rMax atTop (𝓝 0))
    (hRange:∀i q,ψ i q∈Icc (0:ℝ) 1)
    (hOne:∀i,∀q∈bad i,ψ i q=1)
    (hSupport:∀i,tsupport (ψ i)⊆⋃ j∈I i,S i j)
    (hCost:∀i,∑ j∈I i,P.σ i*(r i j)^n/(r i j)^3≤K)
    (hVol:∀i j,j∈I i → (sphereVolume n).real (S i j)≤L*(r i j)^(n+1))
    (hCut:∀i j,j∈I i → ∀q∈S i j,‖fderiv ℝ (ψ i) q‖≤D/r i j ∧
      ‖fderiv ℝ (fderiv ℝ (ψ i)) q‖≤D/(r i j)^2) :
    let Q:=P.filtered hn
    (∀i j,j∈I i → (Q.area i).real (S i j)≤C*(P.σ i*(r i j)^n/r i j)) → 
    (∀i q,q∈Q.M i → q∈⋃ j∈I i,S i j → |Q.f i q|≤B) → 
    (∀i,(∫ q in ⋃ j∈I i,S i j,‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂Q.area i)≤F) → 
    (∀i j,j∈I i → ∀s q,q∈S i j → q∈region (Q.M i) (Q.c i) s → 
      |(Q.B i).chambers s q|≤B ∧ ‖roundGradient ((Q.B i).chambers s) q‖≤B/r i j) → 
    Tendsto (fun i=>∫ q in bad i,‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂Q.area i) atTop (𝓝 0) := by
  intro Q hMass hfB hfEnergy hMult
  obtain ⟨e,he0,he,hDual⟩:=selected_projectorVariable_dual_small P hn
  let A i:=∫ q,ψ i q*(Q.f i q)^2∂Q.area i
  let E i:=∫ q,ψ i q*‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂Q.area i
  let X i:=∫ q,Q.f i q*⟪surfaceGradient (Q.M i) (Q.f i) q,surfaceGradient (Q.M i) (ψ i) q⟫_ℝ∂Q.area i
  let R i:=P.κ i*thresholdForm (Q.M i) (fun q=>ψ i q*Q.f i q) (Q.f i)
  let T:=L*(4*B^2*(8*D^2+(n+2:ℝ)^2*(16*D)^2))*K
  have hT:0≤T:=by dsimp [T];positivity
  have hSbudget i := projectorVariable_surface_budget (Q.hM i) (P.hκ i) (Q.hf i) (hψ i)
    (I i) (S i) (r i) hB hD (hS i) (fun j hj=>(hr i j hj).1)
    (hRange i) (hSupport i) (hfB i) (fun j hj q hq=>(hCut i j hj q hq).1)
  have hSum i : ∑ j∈I i,(Q.area i).real (S i j)/(r i j)^2≤C*K:=by
    calc
      _≤∑ j∈I i,C*(P.σ i*(r i j)^n/r i j)/(r i j)^2:=Finset.sum_le_sum fun j hj=>
        div_le_div_of_nonneg_right (hMass i j hj) (sq_nonneg _)
      _=C*∑ j∈I i,P.σ i*(r i j)^n/(r i j)^3:=by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
        rw [pow_succ (r i j) 2];field_simp [(hr i j hj).1.ne'] <;> ring
      _≤_:=mul_le_mul_of_nonneg_left (hCost i) hC
  have hTest i : P.κ i*dirichletEnergy (Q.M i) (fun q=>ψ i q*Q.f i q)≤2*F+2*B^2*D^2*(C*K):=
    (hSbudget i).2.trans (add_le_add (mul_le_mul_of_nonneg_left (hfEnergy i) (by norm_num))
      (mul_le_mul_of_nonneg_left (hSum i) (by positivity)))
  have hR:Tendsto R atTop (𝓝 0):=selected_projectorVariable_cutoff_residual P hn ψ hψ
    (show 0≤2*F+2*B^2*D^2*(C*K) by positivity) hTest
  have hX i : |X i|≤Real.sqrt (P.σ i)*e i*Real.sqrt (T/P.σ i) := by
    have hμ:∀ᵐ q∂Q.area i,q∈Q.M i:=Measure.ae_smul_measure (ae_restrict_mem
      (μ:=(μHE[n]:Measure V)) (Q.hM i).1.measurableSet) _
    have h:=projectorVariable_actual_cross_budget (Q.hM i) (Q.hc i) (Q.B i) (hψ i) (Q.area i) hμ
      (I i) (S i) (r i) hB hD hL (mul_nonneg (Real.sqrt_nonneg _) (he0 i))
      (hS i) (hr i) (hSupport i) (hVol i) (hMult i) (hCut i) (hDual i)
    have hCost' : (∑ j∈I i,(r i j)^n/(r i j)^3)≤K/P.σ i:=by
      apply (le_div_iff₀ (P.hσ i)).mpr
      rw [mul_comm,Finset.mul_sum]
      convert hCost i using 1
      apply Finset.sum_congr rfl; intro j hj; ring
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
      dsimp [T]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hCost' (by positivity))) (mul_nonneg (Real.sqrt_nonneg _) (he0 i)))
  let dual i:=Real.sqrt (P.σ i)*e i
  let normTest i:=Real.sqrt (T/P.σ i)
  have hDual' : Tendsto (fun i=>dual i/Real.sqrt (P.σ i)) atTop (𝓝 0):=by
    apply he.congr
    intro i
    dsimp [dual]
    field_simp [(Real.sqrt_pos.2 (P.hσ i)).ne']
  have hTest' i : P.σ i*(normTest i)^2≤T:=by
    dsimp [normTest]
    rw [Real.sq_sqrt (div_nonneg hT (P.hσ i).le)]
    exact le_of_eq (by field_simp [(P.hσ i).ne'])
  have hE:Tendsto E atTop (𝓝 0) := projector_discarded_energy_tendsto_zero n I r
    (fun i j=>(Q.area i).real (S i j)) P.σ rMax A (fun _=>(n:ℝ)/2) E X R dual normTest
    hC (sq_nonneg B) hT P.hσ (fun i j hj=>(hr i j hj).1) hrMax hMax hCost hMass
    (fun i=>integral_nonneg fun q=>mul_nonneg (hRange i q).1 (sq_nonneg _))
    (fun i=>(hSbudget i).1)
    (fun _=>by rw [abs_of_nonneg (by positivity : 0≤(n:ℝ)/2)])
    (fun i=>integral_nonneg fun q=>mul_nonneg (hRange i q).1 (sq_nonneg _))
    (fun i=>selected_projectorVariable_cutoff_identity P hn i (hψ i))
    hR (fun i=>mul_nonneg (Real.sqrt_nonneg _) (he0 i)) hDual' hTest' hX
  refine squeeze_zero (fun i=>setIntegral_nonneg (hBad i) fun _ _=>sq_nonneg _) ?_ hE
  intro i
  have hI:Integrable (fun q=>‖surfaceGradient (Q.M i) (Q.f i) q‖^2) (Q.area i):=
    ((memLp_surfaceGradient (Q.hM i) ((Q.hf i).of_le (by simp))).smul_measure ENNReal.ofReal_ne_top).integrable_norm_pow (by decide)
  rw [←integral_indicator (hBad i)]
  apply integral_mono_ae (hI.indicator (hBad i))
    ((surface_integrable_of_continuousOn (Q.hM i) ((hψ i).continuous.continuousOn.mul
      ((continuousOn_surfaceGradient (Q.hM i).2.2.2.1 ((Q.hf i).of_le (by simp))).norm.pow 2))).smul_measure ENNReal.ofReal_ne_top)
  filter_upwards [] with q
  change (bad i).indicator (fun q=>‖surfaceGradient (Q.M i) (Q.f i) q‖^2) q≤ψ i q*‖surfaceGradient (Q.M i) (Q.f i) q‖^2
  by_cases hq:q∈bad i
  · rw [indicator_of_mem hq,hOne i q hq,one_mul]
  · rw [indicator_of_notMem hq]
    exact mul_nonneg (hRange i q).1 (sq_nonneg _)

end YauGap.Rotation
