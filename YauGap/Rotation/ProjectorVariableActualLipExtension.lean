module

public import YauGap.Rotation.ProjectorVariableActualTensorComponents
public import YauGap.Hodge.ActualProductTestMollifier

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal Pointwise
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- A scalar defined on the actual sphere, with compactly separated
active set, has a bounded, genuinely Lipschitz ambient extension
which vanishes beyond its prescribed collar. -/
theorem projectorVariable_lip_extension (f:V→ℝ) (A:Set V) (hA:A⊆unitSphere n)
    {δ B:ℝ} (hδ:0<δ) (hB:0≤B) (K:ℝ≥0) (hK:B≤(K:ℝ)*δ)
    (hLip:LipschitzOnWith K f (unitSphere n))
    (hf:∀q∈unitSphere n,|f q|≤B)
    (hSupp:∀q∈unitSphere n,q∉A→f q=0):
    ∃g:V→ℝ,LipschitzWith K g ∧ EqOn g f (unitSphere n) ∧
      (∀q,|g q|≤B) ∧ tsupport g⊆cthickening δ A ∧ HasCompactSupport g := by
  let S:=cthickening δ A
  let F:V→ℝ:=fun q=>if q∈unitSphere n then f q else 0
  have hZ q (hq:q∉S):F q=0:=by
    by_cases h:q∈unitSphere n
    · simp only [F,ite_eq_left h]
      exact hSupp q h (fun ha=>hq (self_subset_cthickening (δ:=δ) A ha))
    · simp only [F,ite_eq_right h]
  have hCross x (hx:x∈unitSphere n) y (hy:y∉S):dist (F x) (F y)≤(K:ℝ)*dist x y:=by
    rw [hZ y hy,show F x=f x from if_pos hx,Real.dist_eq,sub_zero]
    by_cases ha:x∈A
    · have hd:δ<dist x y:=lt_of_not_ge (fun hd=>hy (mem_cthickening_of_dist_le y x δ A ha (by rwa [dist_comm])))
      exact (hf x hx).trans (hK.trans (mul_le_mul_of_nonneg_left hd.le K.coe_nonneg))
    · rw [hSupp x hx ha,abs_zero];positivity
  have hFLip:LipschitzOnWith K F (unitSphere n ∪ Sᶜ):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · simpa only [F,if_pos hx,if_pos hy] using hLip.dist_le_mul x hx y hy
    · exact hCross x hx y hy
    · rw [dist_comm (F x),dist_comm x y];exact hCross y hy x hx
    · rw [hZ x hx,hZ y hy,dist_self];positivity
  obtain ⟨u,hu,huEq⟩:=hFLip.extend_real
  let g:V→ℝ:=fun q=>max (-B) (min B (u q))
  have hg:LipschitzWith K g:= (hu.const_min B).const_max (-B)
  have hgb q:|g q|≤B:=abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hgEq:EqOn g f (unitSphere n):=by
    intro q hq
    have h:=huEq (Or.inl hq : q∈unitSphere n∪Sᶜ)
    have he:u q=f q:=h.symm.trans (if_pos hq)
    have hb:=abs_le.mp (hf q hq)
    simp [g,he,min_eq_right hb.2,max_eq_right hb.1]
  have hgZ q (hq:q∉S):g q=0:=by
    have h:=huEq (Or.inr hq : q∈unitSphere n∪Sᶜ)
    have he:u q=0:=h.symm.trans (hZ q hq)
    simp [g,he,min_eq_right hB,max_eq_right (neg_nonpos.mpr hB)]
  have hSup:tsupport g⊆S:=closure_minimal (fun q hq=>by
    by_contra hn;exact (mem_support.mp hq) (hgZ q hn)) isClosed_cthickening
  have hC:IsCompact S:=(isCompact_unitSphere n).cthickening.of_isClosed_subset isClosed_cthickening
    (cthickening_subset_of_subset δ hA)
  exact ⟨g,hg,hgEq,hgb,hSup,hC.of_isClosed_subset (isClosed_tsupport _) hSup⟩

/-- True ambient smooth approximation of the Lipschitz coefficient:
uniform pointwise error even on the hypersurface, the same compact
collar (with the indicated extra radius), and a quantitative derivative
bound independent of the approximation index. -/
theorem projectorVariable_lip_smooth_approx (f:V→ℝ) (A:Set V) (hA:A⊆unitSphere n)
    {δ B:ℝ} (hδ:0<δ) (hB:0≤B) (K:ℝ≥0) (hK:B≤(K:ℝ)*δ)
    (hLip:LipschitzOnWith K f (unitSphere n))
    (hf:∀q∈unitSphere n,|f q|≤B)
    (hSupp:∀q∈unitSphere n,q∉A→f q=0):
    ∃g:ℕ→V→ℝ,(∀j,ContDiff ℝ ∞ (g j)) ∧ (∀j q,|g j q|≤B) ∧
      (∀j,∀q∈unitSphere n,‖roundGradient (g j) q‖≤2*(K:ℝ)) ∧
      (∀j,tsupport (g j)⊆cthickening (2*δ) A) ∧
      ∀j,∀q∈unitSphere n,|g j q-f q|≤(K:ℝ)*(δ/((j:ℝ)+1)) := by
  obtain ⟨u,hu,he,hAb,hS,hc⟩:=projectorVariable_lip_extension f A hA hδ hB K hK hLip hf hSupp
  let g j:=contactCutoffMollify volume δ hδ j u
  refine ⟨g,fun j=>contactCutoffMollify_smooth hδ j hu.continuous,fun j q=>?_,fun j q hq=>?_,fun j=>?_,fun j q hq=>?_⟩
  · exact contactCutoffMollify_abs_le (μ:=volume) hδ j (fun x=>by rw [Real.norm_eq_abs];exact hAb x) q
  · have h:=actualProduct_mollify_gradient_bound hδ j hu q
    rw [gradient,LinearIsometryEquiv.norm_map] at h
    exact (projectorVariable_roundGradient_norm hq).trans (mul_le_mul_of_nonneg_left h (by norm_num))
  · intro q hq
    have h:=contactCutoffMollify_support (μ:=volume) hδ j hc hq
    obtain ⟨x,hx,y,hy,rfl⟩:=h
    have hxy:dist (x+y) y≤δ:=by rw [dist_eq_norm,add_sub_cancel_right,←dist_zero_right];exact mem_closedBall.mp hx
    rw [two_mul]
    exact cthickening_cthickening_subset hδ.le hδ.le A
      (mem_cthickening_of_dist_le (x+y) y δ (cthickening δ A) (hS hy) hxy)
  · rw [←he hq]
    exact actualProduct_mollify_uniform hδ j hu q

end YauGap.Rotation
