module

public import YauGap.Sampling.ActualSpatialCutoffSlow
public import YauGap.Rotation.ContactCutoffTrace

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Rotation
variable {n:ℕ} {M:Set (E (n+2))}

def actualSpatialClampedLog (l d:ℝ):ℝ:=Real.log (max l d)

theorem actualSpatial_clampedLog_lipschitz {l:ℝ} (hl:0<l) :
    LipschitzWith (⟨l⁻¹,inv_nonneg.mpr hl.le⟩:ℝ≥0) (actualSpatialClampedLog l) := by
  have H (x y:ℝ) (hx:l≤x) (hxy:x≤y) :
      |Real.log y-Real.log x|≤l⁻¹*|y-x| := by
    have hx0:=hl.trans_le hx
    have hy0:=hx0.trans_le hxy
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx0 hxy)),abs_of_nonneg (sub_nonneg.mpr hxy),←Real.log_div hy0.ne' hx0.ne']
    calc
      _≤y/x-1:=Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
      _=(y-x)*x⁻¹:=by field_simp [hx0.ne']
      _≤(y-x)*l⁻¹:=mul_le_mul_of_nonneg_left (inv_anti₀ hl hx) (sub_nonneg.mpr hxy)
      _=l⁻¹*(y-x):=mul_comm _ _
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change dist (Real.log (max l a)) (Real.log (max l b))≤ l⁻¹*dist a b
  rw [Real.dist_eq,Real.dist_eq]
  have hM : |max l a-max l b|≤|a-b|:=by
    have he := ((LipschitzWith.id : LipschitzWith 1 (id:ℝ→ℝ)).max_const l).dist_le_mul a b
    simpa only [id_eq,max_comm,Real.dist_eq,NNReal.coe_one,one_mul] using he
  rcases le_total (max l a) (max l b) with h|h
  · rw [abs_sub_comm (Real.log (max l a))]
    have h₁:=H (max l a) (max l b) (le_max_left _ _) h
    rw [abs_sub_comm (max l b)] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left hM (by positivity))
  · exact (H (max l b) (max l a) (le_max_left _ _) h).trans
      (mul_le_mul_of_nonneg_left hM (by positivity))

theorem actualSpatial_gate_uniform_lipschitz :
    ∃ C:ℝ,0<C∧∀{a b:ℝ},a<b→
      LipschitzWith (Real.toNNReal (C/(b-a))) (actualSpatialGate a b) := by
  obtain ⟨D,hD,hST⟩:=YauGap.Limit.smoothTransition_global_derivative
  refine ⟨D,hD,?_⟩
  intro a b hab
  apply lipschitzWith_of_nnNorm_deriv_le ((actualSpatialGate_smooth a b).differentiable (by simp))
  intro s
  have HD := (((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp) _).hasDerivAt.comp s
      (((hasDerivAt_const s b).sub (hasDerivAt_id s)).div_const (b-a)))
  have hD' : deriv (actualSpatialGate a b) s = _ := HD.deriv
  apply NNReal.coe_le_coe.mp
  rw [coe_nnNorm,Real.coe_toNNReal _ (div_nonneg hD.le (sub_nonneg.mpr hab.le)),hD']
  rw [Real.norm_eq_abs,abs_mul,abs_div]
  simp only [zero_sub, abs_neg, abs_one,abs_of_pos (sub_pos.mpr hab)]
  exact (mul_le_mul_of_nonneg_right (hST _) (by positivity)).trans_eq (by ring)

theorem actualSpatial_logGradient_ae (hM:Hypersurface M)
    (D:E (n+2)→ℝ) {C:ℝ≥0} (hD:LipschitzWith C D) {l:ℝ} (hl:0<l) :
    let t:=fun x=>actualSpatialLog (max l (D x))
    (∃ L:ℝ≥0,LipschitzWith L t) ∧
    ∀ᵐ x∂surfaceMeasure M,x∈M→l<D x→
      intrinsicTraceGradient M t x=(Real.log 2)⁻¹•intrinsicTraceGradient M (fun y=>Real.log (D y)) x := by
  let t:=fun x=>actualSpatialLog (max l (D x))
  let u:=actualSpatialClampedLog l∘D
  have hu:= (actualSpatial_clampedLog_lipschitz hl).comp hD
  let L:ℝ≥0:=⟨(Real.log 2)⁻¹,by positivity⟩
  have hv:LipschitzWith L (fun a:ℝ=>a/Real.log 2):=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq]
    change |x/Real.log 2-y/Real.log 2|≤(Real.log 2)⁻¹*|x-y|
    rw [←sub_div,abs_div,abs_of_pos (Real.log_pos (by norm_num : (1:ℝ)<2)),div_eq_mul_inv,mul_comm]
  refine ⟨⟨_,hv.comp hu⟩,?_⟩
  have ha:=actualSpatial_intrinsic_comp_ae hM hu (g:=fun a=>a/Real.log 2) (by fun_prop)
  filter_upwards [ha] with x hx hxM hxD
  change intrinsicTraceGradient M t x = _ 
  change intrinsicTraceGradient M t x = deriv (fun a:ℝ=>a/Real.log 2) (u x)•intrinsicTraceGradient M u x at hx
  rw [hx,show deriv (fun a:ℝ=>a/Real.log 2) (u x)=(Real.log 2)⁻¹ by simp [deriv_div_const]]
  congr 1
  apply actualSpatial_intrinsic_local_eq hM (U:={x|l<D x}) (isOpen_lt continuous_const hD.continuous)
  · intro y hy
    change Real.log (max l (D y))=Real.log (D y)
    rw [max_eq_right hy.2.le]
  · exact ⟨hxM,hxD⟩

end YauGap.Sampling
