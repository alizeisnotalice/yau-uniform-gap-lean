module

public import YauGap.Rotation.ProjectorVariableActualCutoff
public import YauGap.Rotation.ProjectorRemovalBudget

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Separation YauGap.Spectral YauGap.Sampling

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem projectorVariable_surface_inner_radial {M:Set V} (hM:Hypersurface M)
    (f:V → ℝ) (Y:V → V) {q:V} (hq:q∈M) :
    ⟪surfaceGradient M f q,Y q⟫_ℝ=⟪surfaceGradient M f q,radialTangentField Y q⟫_ℝ := by
  rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one (hM.2.2.1 q hq),roundProjection]
  have hPos : ⟪surfaceGradient M f q,q⟫_ℝ=0:=by
    change ⟪surfaceTangent M q (gradient f q),q⟫_ℝ=0
    have h:=local_surfaceTangent_pair hM hq q (gradient f q)
    rw [surfaceTangent_position_zero hM hq,inner_zero_left] at h
    rw [real_inner_comm]
    exact h.symm
  rw [inner_sub_right,real_inner_smul_right,hPos,mul_zero,sub_zero]

/-- Exact physical fixed-threshold assembly. All four pairings refer to the
same actual selected charge and true coordinate of the normal matrix.
The smoothing/cover data are actual geometric test budgets, not any assumed
small projector pairing. The discarded energy is the conclusion of
selected_projectorVariable_discarded_energy. -/
theorem selected_projectorVariable_inserted_fixed {M:ℕ → Set V} {hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM) (hn:0<n)
    {ι β:Type*} (I:ℕ → Finset ι) (J G:ℕ → ι → Finset β)
    (S:ℕ → ι → Set V) (L:ℕ → ι → β → Set V) (bad:ℕ → Set V) (χ:ℕ → ι → β → V → ℝ)
    (r:ℕ → ι → ℝ) (Y Z:ℕ → ι → V → V) (hY:∀i k,ContDiff ℝ ∞ (Y i k)) (hZ:∀i k,ContDiff ℝ ∞ (Z i k))
    (hχ:∀i k j,ContDiff ℝ ∞ (χ i k j))
    (a b:Fin (n+2)) (N N':ℕ) (supSq:ℕ → ι → β → ℝ)
    {ε η Q₀ R₀ C E EGood D K:ℝ} (hε:0≤ε) (hη:0≤η) (hQ:0≤Q₀) (hR:0≤R₀)
    (hC:0≤C) (hE:0≤E) (hEG:0≤EGood) (hD:0≤D) (hK:0≤K)
    (hr:∀i k,k∈I i → 0<r i k)
    (hS:∀i k,k∈I i → MeasurableSet (S i k))
    (hL:∀i k,k∈I i → ∀j∈J i k,MeasurableSet (L i k j))
    (hBad:∀i,MeasurableSet (bad i))
    (hOverlap:∀i q,((I i).filter fun k=>q∈S i k).card≤N)
    (hOverlap':∀i k,k∈I i → ∀q∈unitSphere n,((J i k).filter fun j=>q∈L i k j).card≤N')
    (hYS:∀i k,k∈I i → tsupport (Y i k)⊆S i k)
    (hZS:∀i k,k∈I i → tsupport (Z i k)⊆S i k)
    (hGI:∀i k,k∈I i → G i k⊆J i k)
    (hχSupp:∀i k,k∈I i → ∀j∈J i k,tsupport (χ i k j)⊆L i k j)
    (hχ₀:∀i k,k∈I i → ∀j∈J i k,∀q,0≤χ i k j q)
    (hχ₁:∀i k,k∈I i → ∀q,∑ j∈J i k,χ i k j q≤1)
    (hPartition:∀i k,k∈I i → ∀q,Z i k q≠0 → ∑ j∈J i k,χ i k j q=1)
    (hχBad:∀i k,k∈I i → ∀j∈J i k\G i k,∀q∉bad i,χ i k j q=0)
    (hχDer:∀i k,k∈I i → ∀j∈J i k,∀q∈unitSphere n,‖fderiv ℝ (χ i k j) q‖≤D/r i k)
    (hZ₀:∀i k,k∈I i → (∫ q,‖radialTangentField (Z i k) q‖^2∂sphereVolume n)≤K*(r i k)^2)
    (hZ₁:∀i k,k∈I i → ‖oneFormJetL2 (Z i k) (hZ i k)‖^2≤K)
    (hSup:∀i k,k∈I i → ∀j∈G i k,0≤supSq i k j)
    (hZSup:∀i k,k∈I i → ∀j∈G i k,∀q∈L i k j,‖Z i k q‖^2≤supSq i k j)
    (hSupSum:∀i k,k∈I i → (r i k)^(n+1)*∑ j∈G i k,supSq i k j≤C*(r i k)^2) :
    let Q:=P.filtered hn
    let proj i q:=projectorVariableMatrix (Q.M i) (Q.c i) q (a,b)
    let d i:=surfaceGradient (Q.M i) (Q.f i)
    (∀i k,k∈I i → (∫ q in S i k,‖Y i k q-Z i k q‖^2∂Q.area i)≤Q₀*ε*P.σ i) → 
    (∀i k,k∈I i → (∫ q in S i k,‖Z i k q‖^2∂Q.area i)≤R₀*P.σ i) → 
    (∀i,∑ k∈I i,∫ q in S i k,‖d i q‖^2∂Q.area i≤E) → 
    (∀i,∑ k∈I i,∑ j∈G i k,∫ q in L i k j,‖d i q‖^2∂Q.area i≤EGood) → 
    (∀i k,k∈I i → ∀j∈G i k,projectorVariance ((Q.area i).restrict (L i k j))
      (projectorVariableMatrix (Q.M i) (Q.c i))≤η*(P.σ i/r i k)*(r i k)^n) → 
    Tendsto (fun i=>∫ q in bad i,‖d i q‖^2∂Q.area i) atTop (𝓝 0) → 
    ∃ e:ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∀i,
      (∑ k∈I i,(∫ q,proj i q*⟪d i q,Y i k q⟫_ℝ∂Q.area i)^2)/P.σ i
        ≤4*(Q₀*ε*E+EGood*C*η)+e i := by
  intro Q proj d hSmooth hTrace hEnergy hGoodEnergy hVar hDiscard
  let m i k j:=projectorMean ((Q.area i).restrict (L i k j)) (projectorVariableMatrix (Q.M i) (Q.c i)) (a,b)
  let F i k:=projectorMeanField (G i k) (χ i k) (m i k)
  let B:=max 1 (2*(N':ℝ)*D)
  have hB:0≤B:=zero_le_one.trans (le_max_left _ _)
  have hF i k:ContDiff ℝ ∞ (F i k):=ContDiff.sum fun j _=>(hχ i k j).mul contDiff_const
  have hm i k j : |m i k j|≤1:=by
    letI:IsFiniteMeasure (Q.area i):=Q.area_finite i
    exact projectorVariable_actual_mean_entry (Q.hM i) (Q.hc i) ((Q.area i).restrict (L i k j)) a b
  have hFbound i k (hk:k∈I i) := projectorVariable_meanField_bound (J i k) (G i k) (hGI i k hk)
    (χ i k) (hχ i k) (L i k) (m i k) (hr i k hk) hD N'
    (hχSupp i k hk) (hOverlap' i k hk) (hχ₀ i k hk) (hχ₁ i k hk) (fun j _=>hm i k j) (hχDer i k hk)
  have hMean := selected_projectorVariable_uninserted P hn I Z F hZ hF S r N hZS
    (fun i q _=>hOverlap i q) hK hB hr
    (fun i k hk q _=>((hFbound i k hk).2.1 q).trans (le_max_left _ _))
    (fun i k hk q hq=>((hFbound i k hk).2.2 q hq).trans (div_le_div_of_nonneg_right (le_max_right _ _) (hr i k hk).le))
    hZ₀ hZ₁
  let Mean i:=∑ k∈I i,(∫ q,F i k q*⟪d i q,Z i k q⟫_ℝ∂Q.area i)^2
  have hMean' : Tendsto (fun i=>Mean i/P.σ i) atTop (𝓝 0):=by
    apply hMean.congr
    intro i
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    apply integral_congr_ae
    have hμ:∀ᵐ q∂Q.area i,q∈Q.M i:=Measure.ae_smul_measure (ae_restrict_mem
      (μ:=(μHE[n]:Measure V)) (Q.hM i).1.measurableSet) _
    filter_upwards [hμ] with q hq
    rw [show ⟪d i q,Z i k q⟫_ℝ=⟪d i q,radialTangentField (Z i k) q⟫_ℝ from projectorVariable_surface_inner_radial (Q.hM i) (Q.f i) (Z i k) hq]
  let e i:=4*(R₀*(N:ℝ)*(∫ q in bad i,‖d i q‖^2∂Q.area i)+Mean i/P.σ i)
  have he:Tendsto e atTop (𝓝 0):=by
    simpa only [e,mul_zero,zero_add] using ((hDiscard.const_mul (R₀*(N:ℝ))).add hMean').const_mul 4
  refine ⟨e,he,fun i=>?_⟩
  letI:IsFiniteMeasure (Q.area i):=Q.area_finite i
  let μ:=Q.area i
  have hp : Measurable (proj i):=(PiLp.continuous_apply 2 (fun _ :Fin (n+2)×Fin (n+2)=>ℝ) (a,b)).measurable.comp
    (projectorVariableMatrix_measurable (Q.hM i) (Q.hc i))
  have hpB q : |proj i q|≤1:=(PiLp.norm_apply_le (projectorVariableMatrix (Q.M i) (Q.c i) q) (a,b)).trans
    (projectorVariableMatrix_bound (Q.hM i) (Q.hc i) q)
  have hd:MemLp (d i) 2 μ:=(memLp_surfaceGradient (Q.hM i) ((Q.hf i).of_le (by simp))).smul_measure ENNReal.ofReal_ne_top
  have hYL k:MemLp (Y i k) 2 μ:=by
    apply (memLp_two_iff_integrable_sq_norm (hY i k).continuous.aestronglyMeasurable).2
    exact exceptional_integrable (Q.hM i) ((hY i k).continuous.norm.pow 2).continuousOn (P.κ i)
  have hZL k:MemLp (Z i k) 2 μ:=by
    apply (memLp_two_iff_integrable_sq_norm (hZ i k).continuous.aestronglyMeasurable).2
    exact exceptional_integrable (Q.hM i) ((hZ i k).continuous.norm.pow 2).continuousOn (P.κ i)
  have hRange k (hk:k∈I i) j (hj:j∈G i k) q:χ i k j q∈Icc (0:ℝ) 1:=
    ⟨hχ₀ i k hk j (hGI i k hk hj) q,
      (Finset.single_le_sum (fun l hl=>hχ₀ i k hk l hl q) (hGI i k hk hj)).trans (hχ₁ i k hk q)⟩
  have hGood:=projectorVariable_actual_good_budget (Q.hM i) (Q.hc i) μ (I i) (G i) (L i) (χ i) (Z i)
    (d i) a b (r i) (supSq i) hη (P.hσ i).le hC (hr i)
    (fun k hk j hj=>hL i k hk j (hGI i k hk hj))
    (fun k _ j _=>(hχ i k j).continuous.measurable) hRange
    (fun k hk j hj q hq=>image_eq_zero_of_notMem_tsupport (fun hh=>hq (hχSupp i k hk j (hGI i k hk hj) hh)))
    hd (fun k _=>hZL k) (hSup i) (hZSup i) (hVar i) (hSupSum i) (hGoodEnergy i)
  have hPair:=projector_removal_pairing_budget (I i) (J i) (G i) (χ i) (m i) (proj i) (d i) (Y i) (Z i)
    (S i) (bad i) N (B:=1) (Q:=Q₀*ε*P.σ i) (R:=R₀*P.σ i) (E:=E)
    (EGood:=EGood*(C*η*P.σ i)) (EMean:=Mean i) (by norm_num) (mul_nonneg (mul_nonneg hQ hε) (P.hσ i).le) (mul_nonneg hR (P.hσ i).le)
    hp hpB hd (fun k _=>hYL k) (fun k _=>hZL k) (hS i) (hBad i) (hOverlap i)
    (fun k hk q hq=>image_eq_zero_of_notMem_tsupport (fun hh=>hq (hYS i k hk hh)))
    (fun k hk q hq=>image_eq_zero_of_notMem_tsupport (fun hh=>hq (hZS i k hk hh)))
    (hGI i) (fun k _ j _=>(hχ i k j).continuous.measurable) (hχ₀ i) (hχ₁ i) (hPartition i)
    (hχBad i) (fun k _ j _=>hm i k j) (hSmooth i) (hTrace i) (hEnergy i) hGood (le_rfl)
  refine (div_le_div_of_nonneg_right hPair (P.hσ i).le).trans_eq ?_
  dsimp [e]
  field_simp [(P.hσ i).ne']
  ring

end YauGap.Rotation
