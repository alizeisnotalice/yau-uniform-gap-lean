module
public import YauGap.Limit.RootPoissonTorsionZonal
public import YauGap.Extension.Classical
public import YauGap.Geometry.ReillyVariational

@[expose] public noncomputable section
open Filter Set Function Metric
open scoped Topology ContDiff InnerProductSpace
open YauGap.Geometry YauGap.Hodge YauGap.Separation
namespace YauGap.Limit

variable {n:ℕ}{M:Set (LocalAmbient n)}{c:Round n→Bool}

theorem rootTorsionChamber_exists (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(s:Bool):
    ∃ F:LocalAmbient n→ℝ, ContDiff ℝ ∞ F ∧
      ∀ q∈closure (region M c s), Laplacian.laplacian (radialExtension F) q=1:=by
  obtain ⟨p,hp⟩: (region M c (!s)).Nonempty := (hc.region_connected hM (!s)).nonempty
  have hp1:‖p‖=1:=by
    simpa only [mem_sphere,dist_zero_right] using (region_subset M c (!s) hp).1
  have hpNot:p∉closure (region M c s):=by
    rw [hc.region_closure hM s]
    intro hp'
    rcases hp' with h | h
    · cases s
      · exact (Set.disjoint_left.mp (region_disjoint M c) h hp)
      · exact (Set.disjoint_left.mp (region_disjoint M c) hp h)
    · exact (region_subset M c (!s) hp).2 h
  let K:=closure (region M c s)
  have hKS:K⊆sphere 0 1:=closure_minimal ((region_subset M c s).trans sdiff_subset) isClosed_sphere
  have hK:IsCompact K := (isCompact_sphere _ _).of_isClosed_subset isClosed_closure hKS
  have hne:K.Nonempty:=(hc.region_connected hM s).nonempty.closure
  let v:=fun q:LocalAmbient n=>(1+⟪p,q⟫_ℝ)/2
  have hv:Continuous v:=(continuous_const.add (innerSL ℝ p).continuous).div_const _
  obtain ⟨q,hq,hmax⟩:=hK.exists_isMaxOn hne hv.continuousOn
  have hq1:‖q‖=1:=by simpa only [mem_sphere,dist_zero_right] using hKS hq
  have hneq:p≠q:=fun h=>hpNot (h.symm ▸ hq)
  have hn:0<‖p-q‖^2:=sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hneq))
  rw [norm_sub_sq_real,hp1,hq1] at hn
  have hlt:v q<1:=by dsimp [v]; nlinarith
  let a:=(1+v q)/2
  have ha:a<1:=by dsimp[a];linarith
  refine ⟨rootTorsionZonal a p,rootTorsionZonal_smooth ha p,?_⟩
  intro x hx
  have hx1:‖x‖=1:=by simpa only [mem_sphere,dist_zero_right] using hKS hx
  have hle:v x≤v q:=hmax hx
  exact rootTorsionZonal_laplacian ha hp1 hx1 (show v x<a by dsimp[a];linarith)

theorem rootTorsionChamber_zero_boundary (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(s:Bool):
    ∃ F:LocalAmbient n→ℝ, ContDiff ℝ ∞ F ∧
      (∀ q∈region M c s, Laplacian.laplacian (radialExtension F) q=1) ∧
      EqOn (radialExtension F) (fun _=>0) M:=by
  obtain ⟨A,hA,hL⟩:=rootTorsionChamber_exists hM hc s
  choose B hB hRep using Extension.smooth_harmonicSideJet hM hc hA
  obtain ⟨hS,hRad,hHar,hTr⟩:=radial_sides_of_ae_valueSlot hM hc hA hB hRep
  let F:=A-B s
  have hF:ContDiff ℝ ∞ F:=hA.sub (hB s)
  have hEq:radialExtension F=radialExtension A-radialExtension (B s):=rfl
  refine ⟨F,hF,?_,?_⟩
  · intro q hq
    have hq1:‖q‖=1:=by simpa only [mem_sphere,dist_zero_right] using (region_subset M c s hq).1
    have hq0:q≠0:=by intro h; simp [h] at hq1
    rw [hEq]
    change Laplacian.laplacian (radialExtension A - (radialExtension ∘ B) s) q=1
    rw [((contDiffAt_radialExtension hq0 hA.contDiffAt).of_le (show (2:ℕ∞ω)≤∞ by simp)).laplacian_sub
      ((hS s q (subset_closure hq)).of_le (by simp)),
      hL q (subset_closure hq)]
    change (1:ℝ)-Laplacian.laplacian ((radialExtension ∘ B) s) q=1
    rw [hHar s q hq,sub_zero]
  · intro q hq
    rw [hEq,Pi.sub_apply,radialExtension_eq_on_unit A (hM.2.2.1 q hq)]
    change A q-(radialExtension ∘ B) s q=0
    rw [hTr s hq,sub_self]

end YauGap.Limit
