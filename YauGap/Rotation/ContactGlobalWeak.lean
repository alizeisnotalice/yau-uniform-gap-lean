module
public import YauGap.Rotation.ContactGlobalChart

/-! Global weak inequality on the original rotated hypersurface. Finite
nonnegative smooth bump multipliers split the genuine Lipschitz test.
Almost-everywhere additivity of the intrinsic traces cancels every
partition derivative, so no chart-dependent constant appears. -/
@[expose] public noncomputable section
open Set Filter Function MeasureTheory YauGap Geometry Metric Matrix
open scoped Topology ContDiff BigOperators NNReal Matrix InnerProductSpace
namespace YauGap.Rotation
variable {n d:ℕ}

theorem lipschitz_bounded_product {f g:E d→ℝ} {Kf Kg Bf Bg:ℝ≥0}
    (hf:LipschitzWith Kf f) (hg:LipschitzWith Kg g)
    (hbf:∀ x,‖f x‖≤(Bf:ℝ)) (hbg:∀ x,‖g x‖≤(Bg:ℝ)) :
    LipschitzWith (Bf*Kg+Bg*Kf) (fun x=>f x*g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,show f x*g x-f y*g y=f x*(g x-g y)+(f x-f y)*g y by ring]
  have h₁:‖g x-g y‖≤(Kg:ℝ)*dist x y:=by rw [dist_eq_norm];exact hg.norm_sub_le _ _
  have h₂:‖f x-f y‖≤(Kf:ℝ)*dist x y:=by rw [dist_eq_norm];exact hf.norm_sub_le _ _
  calc
    _≤‖f x*(g x-g y)‖+‖(f x-f y)*g y‖:=norm_add_le _ _
    _≤(Bf:ℝ)*((Kg:ℝ)*dist x y)+((Kf:ℝ)*dist x y)*(Bg:ℝ):=by
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul (hbf x) h₁ (norm_nonneg _) (by positivity))
        (mul_le_mul h₂ (hbg y) (norm_nonneg _) (by positivity))
    _=_:=by push_cast;ring

variable {M M':Set (E (n+2))} {v:E (n+2)→ℝ} {L:ℝ} {R:Set (E (n+2))}

theorem contactGlobalWeak (hM:Hypersurface M) (hM':Hypersurface M') (hn:0<n)
    (hv:ContinuousOn v M) (hBounds:∀ y∈M,0≤v y∧v y≤1)
    (hne:(Contacts.competitors M v).Nonempty) {C₃:ℝ} (hL:0<L) (hC:0≤C₃)
    (hSmooth:∀ (V:Set (E n)) (Y:E n→E (n+2)),Patch M V Y→
      ∀ b∈V,0<v (Y b)→ContDiffAt ℝ ∞ (v∘Y) b)
    (hLap:∀ (V:Set (E n)) (Y:E n→E (n+2)),Patch M V Y→
      ∀ b∈V,0<v (Y b)→ -C₃≤localLaplacian Y (v∘Y) b)
    (hR:IsOpen R)
    (hD:∀ a∈M'∩R,0<Contacts.distance M v L a)
    (hContacts:∀ x∈M'∩R,∃ y∈M,1/4<v y ∧
          Contacts.distance M v L x=Contacts.cost v L x y ∧ dist x y≤1)
    {ψ:E (n+2)→ℝ} {Kψ:ℝ≥0} (hψ:LipschitzWith Kψ ψ) (hc:HasCompactSupport ψ)
    (hSR:M'∩tsupport ψ⊆R) (hψ0:∀ x,0≤ψ x) :
    let U:=weightedLogDistance M v L
    Integrable (contactSurfaceFlux M' U ψ) (surfaceMeasure M') ∧
    Integrable (contactSurfaceRHS M' U ψ L C₃) (surfaceMeasure M') ∧
    -(∫ x,contactSurfaceFlux M' U ψ x ∂surfaceMeasure M')≤
        ∫ x,contactSurfaceRHS M' U ψ L C₃ x ∂surfaceMeasure M' := by
  let U:=weightedLogDistance M v L
  let F (g:E (n+2)→ℝ):=contactSurfaceFlux M' U g
  let G (g:E (n+2)→ℝ):=contactSurfaceRHS M' U g L C₃
  let μ:=surfaceMeasure M'
  -- Restrict every recursive test to a support contained in the original
  -- support, so its admissibility region is never enlarged.
  let P (g:E (n+2)→ℝ):Prop:=tsupport g⊆tsupport ψ→
    Integrable (F g) μ ∧ Integrable (G g) μ ∧ -(∫ x,F g x ∂μ)≤∫ x,G g x ∂μ
  -- The localization decomposition must retain the original test support.
  -- Include this constraint by proving the finite-cover induction directly.
  have hchoices (x:M'):∃ b:ContDiffBump x.1, ∀ f,HasCompactSupport f→(∀ x,0≤f x)→
      (∃ C:ℝ≥0,LipschitzWith C f)→tsupport f⊆tsupport b→P f:=by
    obtain ⟨O,X,hX,hx⟩:=hM'.2.2.2.1 x.1 x.2
    obtain ⟨V,hV,he⟩:=hX.2.2.2.2
    rw [he] at hx
    obtain ⟨r,hr,hro⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hx.2)
    let b:ContDiffBump x.1:=⟨r/2,r,half_pos hr,half_lt_self hr⟩
    refine ⟨b,?_⟩
    rintro f hf hf0 ⟨K,hLf⟩ hs hS
    have hsub:tsupport f⊆V:=hs.trans (by rw [b.tsupport_eq];exact hro)
    have hMsub:M'∩tsupport f⊆X '' O:=by rw [he];exact inter_subset_inter_right _ hsub
    exact contactGlobal_singleChart hM hM' hn hv hBounds hne hL hC hSmooth hLap hX hR hD hContacts hLf hMsub
      (fun x hx=>hSR ⟨hx.1,hS hx.2⟩) hf0
  classical
  choose b hb using hchoices
  let W (x:M'):Set (E (n+2)):=ball x.1 (b x).rIn
  obtain ⟨s,hs⟩:=hM'.1.elim_finite_subcover W (fun _=>isOpen_ball)
    (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (b ⟨x,hx⟩).rIn_pos⟩)
  have hRun:∀ t:Finset M',∀ u,HasCompactSupport u→(∀ x,0≤u x)→
      (∃ K:ℝ≥0,LipschitzWith K u)→tsupport u⊆tsupport ψ→
       M'∩tsupport u⊆⋃ i∈t,W i→P u := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro u huc hu0 hlu hS hcover _
      have h0:∀ᵐ x ∂μ,x∉tsupport u:=by
        filter_upwards [ae_restrict_mem (μ:=μHE[n]) hM'.1.measurableSet] with x hx ht
        have H:=hcover ⟨hx,ht⟩
        simpa using H
      have hF: F u=ᵐ[μ]fun _=>0:=by
        filter_upwards [h0] with x hx
        simp [F,contactSurfaceFlux,intrinsicTraceGradient_off_support hM' hx]
      have hG:G u=ᵐ[μ]fun _=>0:=by
        filter_upwards [h0] with x hx
        have hz:u x=0:=notMem_support.mp fun h=>hx (subset_tsupport _ h)
        simp [G,contactSurfaceRHS,hz]
      refine ⟨(integrable_zero _ _ _).congr hF.symm,(integrable_zero _ _ _).congr hG.symm,?_⟩
      rw [integral_congr_ae hF,integral_congr_ae hG]
      simp
    | @insert i t _ ih =>
      intro u huc hu0 hlu hS hcover _
      obtain ⟨K,hLu⟩:=hlu
      rw [Finset.set_biUnion_insert] at hcover
      let p (x:E (n+2)):ℝ:=b i x*u x
      let q (x:E (n+2)):ℝ:=(1-b i x)*u x
      have hpC:HasCompactSupport p:=huc.mul_left
      have hqC:HasCompactSupport q:=huc.mul_left
      have hp0:∀ x,0≤p x:=fun x=>mul_nonneg ((b i).nonneg) (hu0 x)
      have hq0:∀ x,0≤q x:=fun x=>mul_nonneg (sub_nonneg.mpr ((b i).le_one)) (hu0 x)
      obtain ⟨Kb,hKb⟩:=ContDiff.lipschitzWith_of_hasCompactSupport (b i).hasCompactSupport (b i).contDiff (by simp : (∞:ℕ∞ω)≠0)
      obtain ⟨B,hB⟩:=huc.exists_bound_of_continuous hLu.continuous
      let Bu:ℝ≥0:=⟨max 0 B,le_max_left _ _⟩
      have hBu (x:E (n+2)):‖u x‖≤(Bu:ℝ):=(hB x).trans (le_max_right _ _)
      have hbB (x:E (n+2)):‖b i x‖≤(1:ℝ≥0):=by
        rw [Real.norm_of_nonneg ((b i).nonneg)]
        exact (b i).le_one
      have hbB' (x:E (n+2)):‖1-b i x‖≤(1:ℝ≥0):=by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr ((b i).le_one))]
        exact sub_le_self _ ((b i).nonneg)
      have hKb':LipschitzWith Kb (fun x=>1-b i x):=by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        rw [dist_eq_norm,show 1-b i x-(1-b i y)=-(b i x-b i y) by ring,norm_neg,←dist_eq_norm]
        exact hKb.dist_le_mul _ _
      let Kp:=1*K+Bu*Kb
      let Kq:=1*K+Bu*Kb
      have hLp:LipschitzWith Kp p:=lipschitz_bounded_product hKb hLu hbB hBu
      have hLq:LipschitzWith Kq q:=lipschitz_bounded_product hKb' hLu hbB' hBu
      have hpS:tsupport p⊆tsupport ψ:=tsupport_mul_subset_right.trans hS
      have hqS:tsupport q⊆tsupport ψ:=tsupport_mul_subset_right.trans hS
      have hpRec:=hb i p hpC hp0 ⟨Kp,hLp⟩ tsupport_mul_subset_left hpS
      have hqP:P q:=by
        apply ih q hqC hq0 ⟨Kq,hLq⟩ hqS
        rintro x ⟨hx,hxq⟩
        have hxu:x∈tsupport u:=tsupport_mul_subset_right (f:=fun z=>1-b i z) (g:=u) hxq
        rcases hcover ⟨hx,hxu⟩ with hW|hother
        · exfalso
          refine (show x∉tsupport q from ?_) hxq
          apply notMem_tsupport_iff_eventuallyEq.mpr
          filter_upwards [(b i).eventuallyEq_one_of_mem_ball hW] with z hz
          simp [q,hz]
        · exact hother
      have hqRec:=hqP hqS
      have he:(fun x=>p x+q x)=u:=by funext x;dsimp [p,q];ring
      have heF:F u=ᵐ[μ]fun x=>F p x+F q x:=by
        filter_upwards [intrinsicTraceGradient_add_ae hM' hLp hLq] with x hx
        unfold F contactSurfaceFlux
        rw [←he,hx,inner_add_right]
      have heG:G u=fun x=>G p x+G q x:=by
        funext x
        unfold G contactSurfaceRHS
        rw [←he]
        change (p x+q x)*_ = _
        ring
      refine ⟨(hpRec.1.add hqRec.1).congr heF.symm,?_,?_⟩
      · rw [heG];exact hpRec.2.1.add hqRec.2.1
      · rw [integral_congr_ae heF,heG,integral_add hpRec.1 hqRec.1,integral_add hpRec.2.1 hqRec.2.1]
        linarith only [hpRec.2.2,hqRec.2.2]
  exact hRun s ψ hc hψ0 ⟨Kψ,hψ⟩ Subset.rfl (inter_subset_left.trans hs) Subset.rfl

end YauGap.Rotation
