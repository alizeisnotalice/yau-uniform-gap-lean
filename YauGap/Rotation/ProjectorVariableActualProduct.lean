module

public import YauGap.Rotation.ProjectorVariableActualFinite
public import YauGap.Hodge.ProductTest

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem projectorVariable_product_jet_pointwise {b:V→ℝ} {Y:V→V}
    (hb:ContDiff ℝ ∞ b) (hY:ContDiff ℝ ∞ Y)
    {q:V} (hq:‖q‖=1) {r B:ℝ} (hr:0<r) (hB:0≤B)
    (hb₀:|b q|≤B) (hb₁:‖roundGradient b q‖≤B/r) :
    ‖oneFormJetRep (fun y=>b y•Y y) q‖^2≤
      2*B^2*‖oneFormJetRep Y q‖^2+2*(B/r)^2*‖radialTangentField Y q‖^2 := by
  rw [oneFormJetRep_norm_sq,oneFormJetRep_norm_sq,radialTangentField_smul]
  change ‖radialExtension b q•radialTangentField Y q‖^2+_≤_
  rw [radialExtension,Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one hq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hD:=covariantEnergy_smul_le_roundGradient hq
    (hb.differentiable (by simp) q) (hY.contDiffAt.of_le (by simp))
  have hBsq : b q^2≤B^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb₀ 2
  have hGsq := pow_le_pow_left₀ (norm_nonneg _) hb₁ 2
  calc
    _≤b q^2*‖radialTangentField Y q‖^2+
        2*(b q^2*covariantEnergy Y q+‖roundGradient b q‖^2*‖radialTangentField Y q‖^2):=
      add_le_add_right hD _
    _≤B^2*‖radialTangentField Y q‖^2+2*(B^2*covariantEnergy Y q+(B/r)^2*‖radialTangentField Y q‖^2):=by
      exact add_le_add (mul_le_mul_of_nonneg_right hBsq (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right hBsq (tensorNormSquared_nonneg _))
          (mul_le_mul_of_nonneg_right hGsq (sq_nonneg _))) (by norm_num))
    _≤_:=by nlinarith only [mul_nonneg (sq_nonneg B) (sq_nonneg ‖radialTangentField Y q‖)]

theorem projectorVariable_radialValue_memLp {Y:V→V} (hY:ContDiff ℝ ∞ Y) :
    MemLp (radialTangentField Y) 2 (sphereVolume n) := by
  let L:=WithLp.fstL 2 ℝ V (CovariantTensor n)
  exact L.comp_memLp' (memLp_oneFormJetRep hY)

/-- Actual product budget from local coefficient derivatives and test
scale; no assumption on norm of a product is needed. -/
theorem projectorVariable_product_jet_budget {b:V→ℝ} {Y:V→V}
    (hb:ContDiff ℝ ∞ b) (hY:ContDiff ℝ ∞ Y) {r B K:ℝ}
    (hr:0<r) (hB:0≤B) (hK:0≤K)
    (hb₀:∀q∈unitSphere n,|b q|≤B) (hb₁:∀q∈unitSphere n,‖roundGradient b q‖≤B/r)
    (hY₀:(∫ q,‖radialTangentField Y q‖^2∂sphereVolume n)≤K*r^2)
    (hY₁:‖oneFormJetL2 Y hY‖^2≤K) :
    ‖oneFormJetL2 (fun y=>b y•Y y) (hb.smul hY)‖^2≤4*B^2*K := by
  let Z:V→V:=fun q=>b q•Y q
  have hZ:ContDiff ℝ ∞ Z:=hb.smul hY
  change ‖oneFormJetL2 Z hZ‖^2≤_
  rw [projectorVariable_jet_norm_sq]
  have hI:Integrable (fun q=>‖oneFormJetRep Y q‖^2) (sphereVolume n):=
    (memLp_oneFormJetRep hY).integrable_norm_pow (by decide)
  have hV:Integrable (fun q=>‖radialTangentField Y q‖^2) (sphereVolume n):=
    (projectorVariable_radialValue_memLp hY).integrable_norm_pow (by decide)
  have hSph:∀ᵐ q∂sphereVolume n,q∈unitSphere n:=
    ae_restrict_mem (μ:=(μHE[n+1]:Measure V)) (isCompact_unitSphere n).measurableSet
  calc
    _≤∫ q,2*B^2*‖oneFormJetRep Y q‖^2+2*(B/r)^2*‖radialTangentField Y q‖^2∂sphereVolume n:=by
      apply integral_mono_ae ((memLp_oneFormJetRep hZ).integrable_norm_pow (by decide))
        ((hI.const_mul _).add (hV.const_mul _))
      filter_upwards [hSph] with q hq
      exact projectorVariable_product_jet_pointwise hb hY (show ‖q‖=1 from hq) hr hB (hb₀ q hq) (hb₁ q hq)
    _=2*B^2*‖oneFormJetL2 Y hY‖^2+2*(B/r)^2*∫ q,‖radialTangentField Y q‖^2∂sphereVolume n:=by
      rw [integral_add (hI.const_mul _) (hV.const_mul _),integral_const_mul,integral_const_mul,
        ←projectorVariable_jet_norm_sq Y hY]
    _≤2*B^2*K+2*(B/r)^2*(K*r^2):=
      add_le_add (mul_le_mul_of_nonneg_left hY₁ (by positivity))
        (mul_le_mul_of_nonneg_left hY₀ (by positivity))
    _=_:=by field_simp [hr.ne']; ring

theorem projectorVariable_product_support {b:V→ℝ} {Y:V→V} :
    tsupport (fun q=>b q•Y q)⊆tsupport Y := by
  apply closure_mono
  intro q hq
  by_contra hy
  have hzero:Y q=0:=notMem_support.mp hy
  exact (mem_support.mp hq) (by simp [hzero])

/-- Exact manuscript uninserted variable-coefficient estimate, for arbitrary
finite supported families and actual smooth test norms. -/
theorem selected_projectorVariable_uninserted {M:ℕ→Set V} {hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM) (hn:0<n)
    {ι:Type*} (I:ℕ→Finset ι) (Y:ℕ→ι→V→V) (b:ℕ→ι→V→ℝ)
    (hY:∀i j,ContDiff ℝ ∞ (Y i j)) (hb:∀i j,ContDiff ℝ ∞ (b i j))
    (S:ℕ→ι→Set V) (r:ℕ→ι→ℝ) (N:ℕ)
    (hS:∀i j,j∈I i→tsupport (Y i j)⊆S i j)
    (hN:∀i q,q∈unitSphere n→((I i).filter fun j=>q∈S i j).card≤N)
    {K B:ℝ} (hK:0≤K) (hB:0≤B) (hr:∀i j,j∈I i→0<r i j)
    (hb₀:∀i j,j∈I i→∀q∈unitSphere n,|b i j q|≤B)
    (hb₁:∀i j,j∈I i→∀q∈unitSphere n,‖roundGradient (b i j) q‖≤B/r i j)
    (hY₀:∀i j,j∈I i→(∫ q,‖radialTangentField (Y i j) q‖^2∂sphereVolume n)≤K*(r i j)^2)
    (hY₁:∀i j,j∈I i→‖oneFormJetL2 (Y i j) (hY i j)‖^2≤K) :
    let Q:=P.filtered hn
    Tendsto (fun i=>(∑ j∈I i,(∫ q,b i j q*⟪surfaceGradient (Q.M i) (Q.f i) q,
      radialTangentField (Y i j) q⟫_ℝ ∂Q.area i)^2)/P.σ i) atTop (𝓝 0) := by
  let Q:=P.filtered hn
  let Z (i:ℕ) (j:ι) (q:V):=b i j q•Y i j q
  have hZ (i:ℕ) (j:ι):ContDiff ℝ ∞ (Z i j):=(hb i j).smul (hY i j)
  have hZS i j (hj:j∈I i):tsupport (Z i j)⊆S i j:=projectorVariable_product_support.trans (hS i j hj)
  have hZB i j (hj:j∈I i):‖oneFormJetL2 (Z i j) (hZ i j)‖^2≤4*B^2*K:=
    projectorVariable_product_jet_budget (hb i j) (hY i j) (hr i j hj) hB hK
      (hb₀ i j hj) (hb₁ i j hj) (hY₀ i j hj) (hY₁ i j hj)
  have h:=selected_projectorVariable_finite_dual P hn I Z hZ S N hZS hN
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
