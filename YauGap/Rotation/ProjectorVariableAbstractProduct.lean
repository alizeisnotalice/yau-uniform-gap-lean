module
public import YauGap.Rotation.ProjectorVariableActualProduct

public import YauGap.Rotation.ProjectorVariableActualFinite
public import YauGap.Hodge.ProductTest

public import YauGap.Rotation.ProjectorVariableAbstractFinite

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem abstract_projectorVariable_uninserted (Q:ProjectorVariableAbstractData n) (hn:0<n) (hSmall:Q.Small hn)
    {ι:Type*} (I:ℕ→Finset ι) (Y:ℕ→ι→V→V) (b:ℕ→ι→V→ℝ)
    (hY:∀i j,ContDiff ℝ ∞ (Y i j)) (hb:∀i j,ContDiff ℝ ∞ (b i j))
    (S:ℕ→ι→Set V) (r:ℕ→ι→ℝ) (N:ℕ)
    (hS:∀i j,j∈I i→tsupport (b i j)⊆S i j)
    (hN:∀i q,q∈unitSphere n→((I i).filter fun j=>q∈S i j).card≤N)
    {K B:ℝ} (hK:0≤K) (hB:0≤B) (hr:∀i j,j∈I i→0<r i j)
    (hb₀:∀i j,j∈I i→∀q∈unitSphere n,|b i j q|≤B)
    (hb₁:∀i j,j∈I i→∀q∈unitSphere n,‖roundGradient (b i j) q‖≤B/r i j)
    (hY₀:∀i j,j∈I i→(∫ q,‖radialTangentField (Y i j) q‖^2∂sphereVolume n)≤K*(r i j)^2)
    (hY₁:∀i j,j∈I i→‖oneFormJetL2 (Y i j) (hY i j)‖^2≤K) :

    Tendsto (fun i=>(∑ j∈I i,(∫ q,b i j q*⟪surfaceGradient (Q.M i) (Q.f i) q,
      radialTangentField (Y i j) q⟫_ℝ ∂Q.area i)^2)/Q.σ i) atTop (𝓝 0) := by

  let Z (i:ℕ) (j:ι) (q:V):=b i j q•Y i j q
  have hZ (i:ℕ) (j:ι):ContDiff ℝ ∞ (Z i j):=(hb i j).smul (hY i j)
  have hZS i j (hj:j∈I i):tsupport (Z i j)⊆S i j:=by
    refine (closure_mono ?_).trans (hS i j hj)
    intro q hq
    by_contra hn
    have hz:b i j q=0:=notMem_support.mp hn
    exact (mem_support.mp hq) (by simp only [Z,hz,zero_smul])
  have hZB i j (hj:j∈I i):‖oneFormJetL2 (Z i j) (hZ i j)‖^2≤4*B^2*K:=
    projectorVariable_product_jet_budget (hb i j) (hY i j) (hr i j hj) hB hK
      (hb₀ i j hj) (hb₁ i j hj) (hY₀ i j hj) (hY₁ i j hj)
  have h:=abstract_projectorVariable_finite_dual Q hn hSmall I Z hZ S N hZS hN
    (show 0≤4*B^2*K by positivity) hZB
  apply h.congr
  intro i
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply integral_congr_ae
  filter_upwards [Q.area_ae_sphere i] with q hq
  have hq1 : ‖q‖=1:=hq
  simp only [Z,radialTangentField_smul]
  change ⟪surfaceGradient (Q.M i) (Q.f i) q,radialExtension (b i j) q•radialTangentField (Y i j) q⟫_ℝ=_
  rw [radialExtension,Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one hq1,real_inner_smul_right]


end YauGap.Rotation
