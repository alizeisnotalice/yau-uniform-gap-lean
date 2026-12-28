module
public import YauGap.Rotation.ProjectorVariableActualLipSelect
public import YauGap.Rotation.ProjectorVariableAbstractData
public import YauGap.Rotation.ProjectorVariableActualLipPair
public import YauGap.Rotation.ProjectorVariableActualSpatialGeometry

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem abstract_projectorVariable_lip_select (Q:ProjectorVariableAbstractData n) {ι:Type*}
    (I:ℕ→Finset ι) (r:ℕ→ι→ℝ) (Y:ℕ→ι→V→V) (hY:∀i k,ContDiff ℝ ∞ (Y i k))
    (A:ℕ→ι→Set V) (u:ℕ→ι→V→ℝ) (p:ℕ→V→ℝ)
    {d B L K:ℝ} (hd:0<d) (hB:0≤B) (hL:0≤L) (hK:0≤K)
    (hr:∀i k,k∈I i→0<r i k)
    (hA:∀i k,k∈I i→A i k⊆unitSphere n)
    (hu:∀i k,k∈I i→LipschitzOnWith ((L/r i k).toNNReal) (u i k) (unitSphere n))
    (hU:∀i k,k∈I i→∀q∈unitSphere n,|u i k q|≤B)
    (hSupp:∀i k,k∈I i→∀q∈unitSphere n,q∉A i k→u i k q=0)
    (hp:∀i,Measurable (p i)) (hpb:∀i q,|p i q|≤1)
    (hVal:∀i k,k∈I i→(∫q,‖radialTangentField (Y i k) q‖^2∂sphereVolume n)≤K*(r i k)^2)
    (hJet:∀i k,k∈I i→(∫q,‖oneFormJetRep (Y i k) q‖^2∂sphereVolume n)≤K):
    ∃K₁:ℝ,0≤K₁∧∃Z:ℕ→ι→V→V,(∀i k,ContDiff ℝ ∞ (Z i k)) ∧
      (∀i k,k∈I i→tsupport (Z i k)⊆cthickening (2*d*r i k) (A i k)) ∧
      (∀i k,k∈I i→(∫q,‖radialTangentField (Z i k) q‖^2∂sphereVolume n)≤K₁*(r i k)^2) ∧
      (∀i k,k∈I i→(∫q,‖oneFormJetRep (Z i k) q‖^2∂sphereVolume n)≤K₁) ∧
      (∀i,(∑k∈I i,
        ((∫q,p i q*⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Z i k) q⟫_ℝ∂Q.area i)-
         (∫q,p i q*u i k q*⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Y i k) q⟫_ℝ∂Q.area i))^2)/Q.σ i≤1/((i:ℝ)+1)):=by
  let C:=L+B/d+1
  have hC:0<C:=by dsimp[C];positivity
  let D:=max B (2*C)
  have hD:0≤D:=hB.trans (le_max_left _ _)
  let Lk i k:ℝ≥0:=(C/r i k).toNNReal
  have hLk i k (hk:k∈I i):(Lk i k:ℝ)=C/r i k:=Real.coe_toNNReal _ (div_nonneg hC.le (hr i k hk).le)
  have hApprox i k (hk:k∈I i):∃g:ℕ→V→ℝ,(∀j,ContDiff ℝ ∞ (g j))∧
      (∀j q,|g j q|≤B)∧(∀j,∀q∈unitSphere n,‖roundGradient (g j) q‖≤2*(Lk i k:ℝ))∧
      (∀j,tsupport (g j)⊆cthickening (2*(d*r i k)) (A i k))∧
      ∀j,∀q∈unitSphere n,|g j q-u i k q|≤(Lk i k:ℝ)*(d*r i k/((j:ℝ)+1)):=by
    refine projectorVariable_lip_smooth_approx (u i k) (A i k) (hA i k hk) (mul_pos hd (hr i k hk)) hB (Lk i k) ?_ ?_
      (hU i k hk) (hSupp i k hk)
    · rw [hLk i k hk]
      have hEq:C/r i k*(d*r i k)=C*d:=by field_simp [(hr i k hk).ne'] <;> ring
      rw [hEq]
      have hEq' : C*d=L*d+B+d:=by dsimp [C];field_simp [hd.ne'] <;> ring
      rw [hEq'];linarith only [mul_nonneg hL hd.le,hd.le]
    · apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      refine ((hu i k hk).dist_le_mul x hx y hy).trans ?_
      rw [hLk i k hk,Real.coe_toNNReal _ (div_nonneg hL (hr i k hk).le)]
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      apply div_le_div_of_nonneg_right _ (hr i k hk).le
      dsimp [C];linarith only [div_nonneg hB hd.le]
  choose g hgSmooth hgAbs hgGrad hgSupp hgErr using hApprox
  let b i k j:=if hk:k∈I i then g i k hk j else 0
  have hb i k j:ContDiff ℝ ∞ (b i k j):=by
    by_cases hk:k∈I i
    · rw [show b i k j=g i k hk j from dif_pos hk];exact hgSmooth i k hk j
    · simpa only [b,dif_neg hk,Pi.zero_def] using (contDiff_const : ContDiff ℝ ∞ (fun _:V=>(0:ℝ)))
  have hAbs i k (hk:k∈I i) j q:|b i k j q|≤B:=by rw [show b i k j=g i k hk j from dif_pos hk];exact hgAbs i k hk j q
  have hDer i k (hk:k∈I i) j q (hq:q∈unitSphere n):‖roundGradient (b i k j) q‖≤D/r i k:=by
    rw [show b i k j=g i k hk j from dif_pos hk]
    refine (hgGrad i k hk j q hq).trans ?_
    rw [hLk i k hk,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (hr i k hk).le
  have hSuppB i k (hk:k∈I i) j:tsupport (b i k j)⊆cthickening (2*d*r i k) (A i k):=by
    rw [show b i k j=g i k hk j from dif_pos hk,show 2*d*r i k=2*(d*r i k) by ring]
    exact hgSupp i k hk j
  let a i k:=∫q,p i q*u i k q*⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Y i k) q⟫_ℝ∂Q.area i
  let z i j k:=∫q,p i q*b i k j q*⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Y i k) q⟫_ℝ∂Q.area i
  have hT i k (hk:k∈I i):Tendsto (fun j=>z i j k) atTop (𝓝 (a i k)):=by
    let μ:=Q.area i
    letI:IsFiniteMeasure μ:=Q.area_finite i
    have hDmem:MemLp (surfaceGradient (Q.M i) (Q.f i)) 2 μ:=
      (memLp_surfaceGradient (Q.hM i) ((Q.hf i).of_le (by simp))).smul_measure ENNReal.ofReal_ne_top
    have hCont:=projectorVariable_radial_continuousOn_sphere (hY i k)
    have hYmeas:=hCont.aestronglyMeasurable (μ:=μ) (isCompact_unitSphere n).measurableSet
    rw [Measure.restrict_eq_self_of_ae_mem (Q.area_ae_sphere i)] at hYmeas
    have hYmem:MemLp (radialTangentField (Y i k)) 2 μ:=
      (memLp_two_iff_integrable_sq_norm hYmeas).2 (projectorVariable_integrable_sphere_supported hCont (Q.area_ae_sphere i))
    apply projectorVariable_lip_pair_limit hDmem hYmem (hp i) (hpb i) (b i k) (fun j=>(hb i k j).continuous.measurable) hB (hAbs i k hk)
    filter_upwards [Q.area_ae_sphere i] with q hq
    have hErr j:|b i k j q-u i k q|≤(Lk i k:ℝ)*(d*r i k/((j:ℝ)+1)):=by
      rw [show b i k j=g i k hk j from dif_pos hk]
      exact hgErr i k hk j q hq
    have hLim:Tendsto (fun j:ℕ=>(Lk i k:ℝ)*(d*r i k/((j:ℝ)+1))) atTop (𝓝 0):=by
      simpa only [div_eq_mul_inv,one_mul,mul_zero] using
        (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (d*r i k)).const_mul (Lk i k:ℝ))
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq]
    exact squeeze_zero (fun _=>abs_nonneg _) hErr hLim
  obtain ⟨j,hj⟩:=projectorVariable_finite_pair_approx I Q.σ Q.hσ a z hT
  let Z i k (q:V):=b i k (j i) q•Y i k q
  have hZ i k:ContDiff ℝ ∞ (Z i k):=(hb i k (j i)).smul (hY i k)
  refine ⟨4*D^2*K,by positivity,Z,hZ,?_,?_,?_,?_⟩
  · intro i k hk
    have h:tsupport (Z i k)⊆tsupport (b i k (j i)):=by
      apply closure_mono
      intro q hq
      by_contra h
      exact (mem_support.mp hq) (by simp [Z,notMem_support.mp h])
    exact h.trans (hSuppB i k hk (j i))
  · intro i k hk
    exact (projectorVariable_actual_product_budgets (hb i k (j i)) (hY i k) (hr i k hk) hD hK
      (fun q _=>(hAbs i k hk (j i) q).trans (le_max_left _ _)) (hDer i k hk (j i)) (hVal i k hk) (hJet i k hk)).1
  · intro i k hk
    exact (projectorVariable_actual_product_budgets (hb i k (j i)) (hY i k) (hr i k hk) hD hK
      (fun q _=>(hAbs i k hk (j i) q).trans (le_max_left _ _)) (hDer i k hk (j i)) (hVal i k hk) (hJet i k hk)).2
  · intro i
    have hEq k: (∫q,p i q*⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Z i k) q⟫_ℝ∂Q.area i)=z i (j i) k:=by
      apply integral_congr_ae
      filter_upwards [Q.area_ae_sphere i] with q hq
      rw [show Z i k=(fun q=>b i k (j i) q•Y i k q) from rfl,radialTangentField_smul]
      change p i q*⟪surfaceGradient (Q.M i) (Q.f i) q,radialExtension (b i k (j i)) q•radialTangentField (Y i k) q⟫_ℝ=_
      rw [radialExtension,Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one hq,real_inner_smul_right]
      ring
    simpa only [hEq,a] using hj i


end YauGap.Rotation
