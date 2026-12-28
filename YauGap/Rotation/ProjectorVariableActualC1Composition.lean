module

public import YauGap.Rotation.ProjectorVariableActualC1Finite
public import YauGap.Rotation.ProjectorVariableActualPiecewise
public import YauGap.Normal.Monotone

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Normal YauGap.Separation YauGap.Regularity

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem projectorVariable_C1_product_raw {a:V → ℝ} {W:V → V}
    (ha:ContDiff ℝ ∞ a) (hW:ContDiff ℝ 1 W) {q:V} (hq:‖q‖=1) :
    ‖oneFormJetRep (fun y=>a y•W y) q‖^2≤
      2*a q^2*‖oneFormJetRep W q‖^2+
      2*‖roundGradient a q‖^2*‖radialTangentField W q‖^2 := by
  rw [oneFormJetRep_norm_sq,oneFormJetRep_norm_sq,radialTangentField_smul]
  change ‖radialExtension a q•radialTangentField W q‖^2+_≤_
  rw [radialExtension,Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one hq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hD:=covariantEnergy_smul_le_roundGradient hq
    (ha.differentiable (by simp) q) hW.contDiffAt
  have h:=add_le_add_right hD (a q^2*‖radialTangentField W q‖^2)
  nlinarith only [h,mul_nonneg (sq_nonneg (a q)) (sq_nonneg ‖radialTangentField W q‖)]

/-- The actual scalar Sobolev chain is stable in the full round jet norm
for a smooth profile with bounded first derivative and Lipschitz derivative.
The fixed chamber gradient bound is only used in the approximation limit
for this fixed surface, never as a uniform bound along the physical sequence. -/
theorem projectorVariable_composition_slot_comparison {a b:V → ℝ} (ha:ContDiff ℝ ∞ a) (hb:ContDiff ℝ ∞ b)
    {g:ℝ → ℝ} (hg:ContDiff ℝ ∞ g) {L L':ℝ≥0} (hL:LipschitzWith L g)
    (hL':LipschitzWith L' (deriv g)) (hDer:∀t,‖deriv g t‖≤(L:ℝ))
    {q:V} {H:ℝ} (hH:0≤H) (hBound:‖roundGradient b q‖≤H) :
    g (a q)^2≤2*g (b q)^2+2*(L:ℝ)^2*‖roundJet a q-roundJet b q‖^2 ∧
    ‖roundGradient (g∘a) q‖^2≤2*‖roundGradient (g∘b) q‖^2+
      2*((L:ℝ)+(L':ℝ)*H)^2*‖roundJet a q-roundJet b q‖^2 := by
  let E:=‖roundJet a q-roundJet b q‖
  have hF:‖a q-b q‖≤E:=WithLp.norm_fst_le (p:=2) ℝ (roundJet a q-roundJet b q)
  have hG:‖roundGradient a q-roundGradient b q‖≤E:=WithLp.norm_snd_le (p:=2) ℝ (roundJet a q-roundJet b q)
  have hgV:‖g (a q)-g (b q)‖≤(L:ℝ)*E:=by
    have h:‖g (a q)-g (b q)‖≤(L:ℝ)*‖a q-b q‖:=by simpa only [dist_eq_norm] using hL.dist_le_mul (a q) (b q)
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left hF (NNReal.coe_nonneg _)
  have hgD:‖deriv g (a q)-deriv g (b q)‖≤(L':ℝ)*E:=by
    have h:‖deriv g (a q)-deriv g (b q)‖≤(L':ℝ)*‖a q-b q‖:=by simpa only [dist_eq_norm] using hL'.dist_le_mul (a q) (b q)
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left hF (NNReal.coe_nonneg _)
  have hgGrad:‖roundGradient (g∘a) q-roundGradient (g∘b) q‖≤((L:ℝ)+(L':ℝ)*H)*E:=by
    rw [roundGradient_comp (hg.differentiable (by simp)) (ha.differentiable (by simp)),
      roundGradient_comp (hg.differentiable (by simp)) (hb.differentiable (by simp))]
    rw [show deriv g (a q)•roundGradient a q-deriv g (b q)•roundGradient b q=
      deriv g (a q)•(roundGradient a q-roundGradient b q)+
        (deriv g (a q)-deriv g (b q))•roundGradient b q from by rw [smul_sub,sub_smul];abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul]
    exact (add_le_add (mul_le_mul (hDer _) hG (norm_nonneg _) (NNReal.coe_nonneg _))
      (mul_le_mul hgD hBound (norm_nonneg _) (by positivity))).trans_eq (by ring)
  constructor
  · have h:=norm_le_norm_sub_add (g (a q)) (g (b q))
    have h':=pow_le_pow_left₀ (norm_nonneg _) (h.trans (add_le_add_left hgV _)) 2
    rw [Real.norm_eq_abs, sq_abs,Real.norm_eq_abs (g (b q))] at h'
    change _≤2*g (b q)^2+2*(L:ℝ)^2*E^2
    nlinarith only [h',sq_nonneg (|g (b q)|-(L:ℝ)*E),sq_abs (g (b q))]
  · have h:=norm_le_norm_sub_add (roundGradient (g∘a) q) (roundGradient (g∘b) q)
    have h':=pow_le_pow_left₀ (norm_nonneg _) (h.trans (add_le_add_left hgGrad _)) 2
    change _≤2*‖roundGradient (g∘b) q‖^2+2*((L:ℝ)+(L':ℝ)*H)^2*E^2
    nlinarith only [h',sq_nonneg (‖roundGradient (g∘b) q‖-((L:ℝ)+(L':ℝ)*H)*E)]

end YauGap.Rotation
