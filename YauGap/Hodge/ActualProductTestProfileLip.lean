module
public import YauGap.Hodge.ActualProductTestLiteral
public import YauGap.Limit.RescaledChartLipschitz

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The actual glued continuous chamber field is Lipschitz on the fixed
sphere. This uses the true one-sided round gradients and the real
glued-segment theorem, not an assumption about the crossing count. -/
theorem actualProduct_chamber_sphere_lip {M:Set V}{c:Round n→Bool}
    {hM:Hypersurface M}{hc:GlobalSides (wall M) c}{f:V→ℝ}{hf:ContDiff ℝ ∞ f}
    (A:ActualChamberExtension hM hc f hf):
    ∃K:ℝ≥0,LipschitzOnWith K A.value (unitSphere n):=by
  have hC (s:Bool):Continuous (roundGradient (A.chambers s)):=by
    rw[continuous_iff_continuousAt]
    intro x
    exact (contDiffAt_sphereProjectedGradient_of_contDiffAt (A.smooth s).contDiffAt).continuousAt
  choose C hC' using fun s=>(isCompact_unitSphere n).exists_bound_of_continuousOn (hC s).continuousOn
  obtain ⟨B,hB⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn A.continuousOn_value
  let L:ℝ≥0:=⟨max 0 (max (C false) (C true)),le_max_left _ _⟩
  let W:ℝ≥0:=⟨max B 0,le_max_right _ _⟩
  have hL(s:Bool)(x:V)(hx:x∈unitSphere n):‖roundGradient (A.chambers s) x‖≤L:=by
    refine (hC' s x hx).trans ?_
    cases s
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨2*L+2*W, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  by_cases hh:dist x y<1
  · have hxy:=A.lipschitzOn_cap hx (R:=1) zero_lt_one le_rfl L
      (fun s z hz hzB=>hL s z (by
        rw[hc.region_closure hM] at hz
        rcases hz with hz|hz
        · have hh:z∈region M c false∪region M c true:=by cases s;exact Or.inl hz;exact Or.inr hz
          rw[region_union] at hh
          exact mem_sphere_zero_iff_norm.mp hh.1
        · exact hM.2.2.1 z hz))
    have hxB:x∈ball x 1∩unitSphere n:=⟨mem_ball_self zero_lt_one,hx⟩
    have hyB:y∈ball x 1∩unitSphere n:=⟨by rw[mem_ball,dist_comm];exact hh,hy⟩
    exact (hxy.dist_le_mul x hxB y hyB).trans (mul_le_mul_of_nonneg_right (by push_cast;linarith [W.coe_nonneg]) dist_nonneg)
  · have hb:dist (A.value x) (A.value y)≤2*(W:ℝ):=by
      rw[dist_eq_norm]
      have h1:‖A.value x‖≤(W:ℝ):=(hB x hx).trans (le_max_left _ _)
      have h2:‖A.value y‖≤(W:ℝ):=(hB y hy).trans (le_max_left _ _)
      exact (norm_sub_le _ _).trans (by linarith)
    refine hb.trans ?_
    push_cast
    exact (le_mul_of_one_le_right (by positivity:0≤2*(W:ℝ)) (le_of_not_gt hh)).trans
      (mul_le_mul_of_nonneg_right (by linarith [L.coe_nonneg] :2*(W:ℝ)≤2*(L:ℝ)+2*W) dist_nonneg)

theorem actualProduct_smooth_closedBall_lip {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f:F→ℝ}(hf:ContDiff ℝ 1 f)(R:ℝ):
    ∃K:ℝ≥0,LipschitzOnWith K f (closedBall 0 R):=by
  obtain ⟨C,hC⟩:=(isCompact_closedBall (0:F) R).exists_bound_of_continuousOn (hf.continuous_fderiv (by simp)).continuousOn
  let K:ℝ≥0:=⟨max C 0,le_max_right _ _⟩
  refine ⟨K,Convex.lipschitzOnWith_of_nnNorm_fderiv_le (fun x _=>hf.differentiable_one x) ?_ (convex_closedBall _ _)⟩
  intro x hx
  exact_mod_cast ((hC x hx).trans (le_max_left _ _))

theorem actualProduct_smooth_sphere_lip {f:V→ℝ}(hf:ContDiff ℝ 1 f):
    ∃K:ℝ≥0,LipschitzOnWith K f (unitSphere n):=by
  obtain ⟨K,hK⟩:=actualProduct_smooth_closedBall_lip hf 1
  exact ⟨K,hK.mono (fun x hx=>by rw[mem_closedBall,dist_zero_right];exact hx.le)⟩

/-- Fixed compact product of actual Lipschitz scalar functions. -/
theorem actualProduct_mul_sphere_lip {f g:V→ℝ}{Kf Kg:ℝ≥0}
    (hf:LipschitzOnWith Kf f (unitSphere n))(hg:LipschitzOnWith Kg g (unitSphere n)):
    ∃K:ℝ≥0,LipschitzOnWith K (fun x=>f x*g x) (unitSphere n):=by
  obtain ⟨B,hB⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨C,hC⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hg.continuousOn
  let A:ℝ≥0:=⟨max B 0,le_max_right _ _⟩
  let D:ℝ≥0:=⟨max C 0,le_max_right _ _⟩
  refine ⟨A*Kg+D*Kf,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw[Real.dist_eq,show f x*g x-f y*g y=f x*(g x-g y)+(f x-f y)*g y by ring]
  apply (abs_add_le _ _).trans
  rw[abs_mul,abs_mul]
  have h1:|f x|≤(A:ℝ):=by rw[←Real.norm_eq_abs];exact (hB x hx).trans (le_max_left _ _)
  have h2:|g y|≤(D:ℝ):=by rw[←Real.norm_eq_abs];exact (hC y hy).trans (le_max_left _ _)
  have hdf:|f x-f y|≤(Kf:ℝ)*dist x y:=by rw[←Real.dist_eq];exact hf.dist_le_mul x hx y hy
  have hdg:|g x-g y|≤(Kg:ℝ)*dist x y:=by rw[←Real.dist_eq];exact hg.dist_le_mul x hx y hy
  exact (add_le_add (mul_le_mul h1 hdg (abs_nonneg _) A.coe_nonneg)
    (mul_le_mul hdf h2 (abs_nonneg _) (by positivity))).trans_eq (by push_cast;ring)

theorem actualProduct_profile_sphere_lip {f:V→ℝ}{φ:ℝ→ℝ}{K:ℝ≥0}
    (hf:LipschitzOnWith K f (unitSphere n))(hφ:ContDiff ℝ 1 φ):
    ∃A:ℝ≥0,LipschitzOnWith A (φ∘f) (unitSphere n):=by
  obtain ⟨B,hB⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨A,hA⟩:=actualProduct_smooth_closedBall_lip hφ (max B 0)
  exact ⟨A*K,hA.comp hf (fun x hx=>by rw[mem_closedBall,dist_zero_right];exact (hB x hx).trans (le_max_left _ _))⟩

/-- Both literal profile factors in §6.2 admit fixed-sphere Lipschitz
constants, with no claim of uniform smoothness in the moving sequence. -/
theorem actualProduct_profile_cutoff_factors {M:Set V}{c:Round n→Bool}
    {hM:Hypersurface M}{hc:GlobalSides (wall M) c}{f w:V→ℝ}
    {hf:ContDiff ℝ ∞ f}{hw:ContDiff ℝ ∞ w}
    (A:ActualChamberExtension hM hc w hw)
    (χ:V→ℝ){K:ℝ≥0}(hχ:LipschitzOnWith K χ (unitSphere n))
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ):
    (∃L:ℝ≥0,LipschitzOnWith L (fun x=>χ x*φ (f x)) (unitSphere n))∧
    ∃L:ℝ≥0,LipschitzOnWith L (fun x=>χ x*deriv φ (A.value x)) (unitSphere n):=by
  obtain ⟨L,hL⟩:=actualProduct_smooth_sphere_lip (hf.of_le (by simp))
  obtain ⟨J,hJ⟩:=actualProduct_profile_sphere_lip hL (hφ.of_le (by simp))
  obtain ⟨W,hW⟩:=actualProduct_chamber_sphere_lip A
  obtain ⟨D,hD⟩:=actualProduct_profile_sphere_lip hW ((hφ.of_le (by simp : ((1:ℕ∞ω)+1)≤(∞:ℕ∞ω))).deriv')
  exact ⟨actualProduct_mul_sphere_lip hχ hJ,actualProduct_mul_sphere_lip hχ hD⟩

end YauGap.Hodge
