module
public import YauGap.Rotation.ProjectorVariableActualRegroupMean

public import YauGap.Rotation.ProjectorVariableActualTraceExtension
public import YauGap.Rotation.ProjectorVariableActualAssemble

public import YauGap.Rotation.ProjectorVariableAbstractFinite

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem abstract_projectorVariable_regroup_mean (Q:ProjectorVariableAbstractData n) (hn:0<n) (hSmall:Q.Small hn) {ι β:Type*} (I:ℕ→Finset ι) (G:ℕ→ι→Finset β)
    (Z:ℕ→ι→β→V→V) (hZ:∀i k j,ContDiff ℝ ∞ (Z i k j))
    (m:ℕ→ι→β→ℝ) (hm:∀i k,k∈I i→∀j∈G i k,|m i k j|≤1)
    (L:ℕ→ι→β→Set V) (S:ℕ→ι→Set V)
    (hL:∀i k,k∈I i→∀j∈G i k,IsClosed (L i k j))
    (hS:∀i k,k∈I i→IsClosed (S i k))
    (hSub:∀i k,k∈I i→∀j∈G i k,L i k j⊆S i k)
    (hZS:∀i k,k∈I i→∀j∈G i k,∀q∈unitSphere n,q∉L i k j→Z i k j q=0)
    (N N':ℕ) (hN:∀i q,q∈unitSphere n→((I i).filter fun k=>q∈S i k).card≤N)
    (hN':∀i k,k∈I i→∀q∈unitSphere n,((G i k).filter fun j=>q∈L i k j).card≤N')
    {K:ℝ} (hK:0≤K) (hJ:∀i k,k∈I i→(∑j∈G i k,∫q,‖oneFormJetRep (Z i k j) q‖^2∂sphereVolume n)≤K):

    Tendsto (fun i=>(∑ k∈I i,(∑j∈G i k,m i k j*(∫q,⟪surfaceGradient (Q.M i) (Q.f i) q,Z i k j q⟫_ℝ∂Q.area i))^2)/Q.σ i) atTop (𝓝 0) := by
  let W i k q:=∑j∈G i k,m i k j•Z i k j q
  let W' i k:=traceRadialExtension (W i k)
  have hW i k:ContDiff ℝ ∞ (W i k):=ContDiff.sum fun j _=>(contDiff_const (c:=m i k j)).smul (hZ i k j)
  have hW' i k:ContDiff ℝ ∞ (W' i k):=contDiff_traceRadialExtension (hW i k)
  have hWS i k (hk:k∈I i) {q:V} (hq:q∈unitSphere n) (ho:q∉S i k):W i k q=0:=by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hZS i k hk j hj q hq (fun h=>ho (hSub i k hk j hj h)),smul_zero]
  have hWspec i k (hk:k∈I i):=projectorVariable_trace_extension_support_jet (hW i k) (hS i k hk) (fun q hq ho=>hWS i k hk hq ho)
  have hJ' i k (hk:k∈I i): ‖oneFormJetL2 (W' i k) (hW' i k)‖^2≤(N':ℝ)*K:=by
    have he:‖oneFormJetL2 (W' i k) (hW' i k)‖^2=∫q,‖oneFormJetRep (W i k) q‖^2∂sphereVolume n:=by
      rw [projectorVariable_jet_norm_sq]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=(μHE[n+1]:Measure V)) (isCompact_unitSphere n).measurableSet] with q hq
      rw [(hWspec i k hk).2.2 q hq |>.1]
    rw [he]
    exact (projectorVariable_regroup_mean_jet (G i k) (Z i k) (hZ i k) (m i k) (hm i k hk) (L i k) (hL i k hk)
      (hZS i k hk) N' (hN' i k hk)).trans (mul_le_mul_of_nonneg_left (hJ i k hk) (by positivity))
  have hDual:=abstract_projectorVariable_finite_dual Q hn hSmall I W' hW' (fun i k=>radialRetraction ⁻¹' S i k) N
    (fun i k hk=>(hWspec i k hk).2.1)
    (fun i q hq=>by simpa only [mem_preimage,radialRetraction_eq_self_of_norm_eq_one hq] using hN i q hq)
    (show 0≤(N':ℝ)*K by positivity) hJ'
  apply hDual.congr
  intro i
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  have hμ:∀ᵐ q∂Q.area i,q∈Q.M i:=Measure.ae_smul_measure
    (ae_restrict_mem (μ:=(μHE[n]:Measure V)) (Q.hM i).1.measurableSet) _
  have hI j:Integrable (fun q=>⟪surfaceGradient (Q.M i) (Q.f i) q,Z i k j q⟫_ℝ) (Q.area i):=
    (surface_integrable_of_continuousOn (Q.hM i)
      ((continuousOn_surfaceGradient (Q.hM i).2.2.2.1 ((Q.hf i).of_le (by simp))).inner (hZ i k j).continuous.continuousOn)).smul_measure ENNReal.ofReal_ne_top
  rw [←show (∫q,∑j∈G i k,m i k j*⟪surfaceGradient (Q.M i) (Q.f i) q,Z i k j q⟫_ℝ∂Q.area i)=∑j∈G i k,m i k j*(∫q,⟪surfaceGradient (Q.M i) (Q.f i) q,Z i k j q⟫_ℝ∂Q.area i) from by
    rw [integral_finsetSum _ (fun j _=>(hI j).const_mul _)];simp only [integral_const_mul]]
  apply integral_congr_ae
  filter_upwards [hμ] with q hq
  rw [(hWspec i k hk).2.2 q ((Q.hM i).2.2.1 q hq) |>.2,
    ←projectorVariable_surface_inner_radial (Q.hM i) (Q.f i) (W i k) hq]
  simp only [W,inner_sum,real_inner_smul_right]


end YauGap.Rotation
