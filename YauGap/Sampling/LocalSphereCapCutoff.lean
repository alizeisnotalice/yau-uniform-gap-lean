module

public import YauGap.Sampling.LocalSphereCapBoundaryFactor
public import YauGap.Rotation.CapBoundaryShellProfile
public import YauGap.Sampling.LocalSphereAnnulusScale

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Rotation
open Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ}

noncomputable def localSphereCapCutoff (t R : ℝ) (p y : E (n+2)) : ℝ :=
  Real.smoothTransition (localSphereCapDistance p R y/t)

noncomputable def localSphereCapCutoffD (t : ℝ) (s : ℝ) : ℝ :=
  deriv (fun u:ℝ=>Real.smoothTransition (u/t)) s

noncomputable def localSphereCapCutoffDD (t : ℝ) (s : ℝ) : ℝ :=
  deriv (deriv (fun u:ℝ=>Real.smoothTransition (u/t))) s

theorem localSphereCapCutoff_contDiff (t R : ℝ) (p : E (n+2)) :
    ContDiff ℝ ∞ (localSphereCapCutoff t R p) :=
  Real.smoothTransition.contDiff.comp (((innerSL ℝ p).contDiff.sub contDiff_const).div_const t)

theorem localSphereCapCutoffD_continuous (t : ℝ) : Continuous (localSphereCapCutoffD t) :=
  ((contDiff_infty_iff_deriv.mp (Real.smoothTransition.contDiff.comp (contDiff_id.div_const t))).2).continuous

theorem localSphereCapCutoffDD_continuous (t : ℝ) : Continuous (localSphereCapCutoffDD t) :=
  ((contDiff_infty_iff_deriv.mp ((contDiff_infty_iff_deriv.mp
    (Real.smoothTransition.contDiff.comp (contDiff_id.div_const t))).2)).2).continuous

theorem localSphereCapCutoff_range (t R : ℝ) (p y : E (n+2)) :
    0≤localSphereCapCutoff t R p y ∧ localSphereCapCutoff t R p y≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem localSphereCapCutoff_zero {t : ℝ} (ht : 0<t) (R : ℝ) (p y : E (n+2))
    (hs : localSphereCapDistance p R y≤0) : localSphereCapCutoff t R p y=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs ht.le)

theorem localSphereCapCutoff_one {t : ℝ} (ht : 0<t) (R : ℝ) (p y : E (n+2))
    (hs : t≤localSphereCapDistance p R y) : localSphereCapCutoff t R p y=1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ ht).2 (by simpa using hs))

theorem localSphereCapCutoff_support {t R : ℝ} (ht : 0<t) (hR : 0<R)
    (p : E (n+2)) (hp : ‖p‖=1) :
    tsupport (localSphereCapCutoff t R p)∩unitSphere n⊆closedBall p R := by
  intro y hy
  have hDist : 0≤localSphereCapDistance p R y := by
    by_contra! hbad
    have hN : ∀ᶠ z in 𝓝 y,localSphereCapDistance p R z<0 :=
      (isOpen_lt ((innerSL ℝ p).continuous.sub continuous_const) continuous_const).mem_nhds hbad
    have hz : localSphereCapCutoff t R p=ᶠ[𝓝 y] fun _=>0 :=
      hN.mono (fun z hz=>localSphereCapCutoff_zero ht R p z hz.le)
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hy.1
  have he:=localChordCoordinate_eq p y hp hy.2
  rw [localChordCoordinate,volumeSquaredChord,←dist_eq_norm] at he
  unfold localSphereCapDistance localSphereCapLevel at hDist
  exact mem_closedBall.mpr (by nlinarith [dist_nonneg (x:=y) (y:=p)])

theorem localSphereCapCutoffD_zero {t : ℝ} (ht : 0<t) (s : ℝ)
    (h : s∉Icc 0 t) : localSphereCapCutoffD t s=0 := by
  unfold localSphereCapCutoffD
  rw [capTransition_deriv_scaled ht,capTransitionProfile1_zero]
  · simp
  · intro hh
    apply h
    exact ⟨(by have hh' := (le_div_iff₀ ht).1 hh.1;simpa using hh'),
      (div_le_iff₀ ht).1 hh.2 |>.trans_eq (one_mul _)⟩

theorem localSphereCapCutoffDD_zero {t : ℝ} (ht : 0<t) (s : ℝ)
    (h : s∉Icc 0 t) : localSphereCapCutoffDD t s=0 := by
  have hs : s≠0 := fun he=>h (by rw [he];exact ⟨le_rfl,ht.le⟩)
  have hProfile : capTransitionProfile2 (s/t)=0 := by
    apply capTransitionProfile2_zero
    intro hh
    apply h
    exact ⟨(by have hh' := (le_div_iff₀ ht).1 hh.1;simpa using hh'),(div_le_iff₀ ht).1 hh.2 |>.trans_eq (one_mul _)⟩
  have he:=capTransition_second_scaled ht s
  rw [hProfile] at he
  change -s*localSphereCapCutoffDD t s=_ at he
  simp at he
  exact he.resolve_left hs

theorem localSphereCapCutoffD_uniform_product :
    ∃ C>0,∀ {t : ℝ},0<t→∀ s : ℝ, |s*localSphereCapCutoffD t s|≤C := by
  obtain ⟨B,hB⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (f:=capTransitionProfile1) capTransitionProfile1_continuous.continuousOn
  refine ⟨max B 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro t ht s
  by_cases hs:s∈Icc 0 t
  · have hst : s/t∈Icc (0:ℝ) 1 := ⟨div_nonneg hs.1 ht.le,(div_le_one ht).2 hs.2⟩
    unfold localSphereCapCutoffD
    rw [capTransition_deriv_scaled ht,show s*(capTransitionProfile1 (s/t)/t)=(s/t)*capTransitionProfile1 (s/t) by ring,abs_mul,abs_of_nonneg hst.1]
    have h:=hB (s/t) hst
    rw [Real.norm_eq_abs] at h
    exact (mul_le_of_le_one_left (abs_nonneg _) hst.2).trans (h.trans (le_max_left _ _))
  · rw [localSphereCapCutoffD_zero ht s hs,mul_zero,abs_zero]
    exact zero_le_one.trans (le_max_right _ _)

theorem localSphereCapCutoff_roundGradient (t R : ℝ) (p y : E (n+2)) :
    roundGradient (localSphereCapCutoff t R p) y=
      localSphereCapCutoffD t (localSphereCapDistance p R y) • roundProjection y p := by
  let f:=fun s:ℝ=>Real.smoothTransition (s/t)
  let τ:=localSphereCapLevel R
  let g:=fun u=>f (u-τ)
  have hf : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp (contDiff_id.div_const t)
  have hd : Differentiable ℝ g := (hf.comp (contDiff_id.sub contDiff_const)).differentiable (by simp)
  change roundGradient (fun y=>g ⟪p,y⟫_ℝ) y=_
  rw [roundGradient_zonal hd p]
  have h := ((hf.differentiable (by simp) (⟪p,y⟫_ℝ-τ)).hasDerivAt.comp ⟪p,y⟫_ℝ ((hasDerivAt_id _).sub_const τ)).deriv
  change deriv g ⟪p,y⟫_ℝ=deriv f (⟪p,y⟫_ℝ-τ)*1 at h
  change deriv g ⟪p,y⟫_ℝ • roundProjection y p=_
  rw [h,mul_one]
  rfl

theorem localSphereCapCutoff_roundLaplacian (t R : ℝ) (p y : E (n+2)) (hp : ‖p‖=1) (hy : ‖y‖=1) :
    roundLaplacian (localSphereCapCutoff t R p) y=
      (1-⟪p,y⟫_ℝ^2)*localSphereCapCutoffDD t (localSphereCapDistance p R y)-
        ((n:ℝ)+1)*⟪p,y⟫_ℝ*localSphereCapCutoffD t (localSphereCapDistance p R y) := by
  let f:=fun s:ℝ=>Real.smoothTransition (s/t)
  let τ:=localSphereCapLevel R
  let g:=fun u=>f (u-τ)
  have hf : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp (contDiff_id.div_const t)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.sub contDiff_const)
  have hfd : Differentiable ℝ (deriv f) := ((contDiff_infty_iff_deriv.mp hf).2).differentiable (by simp)
  have h1 : deriv g=fun u=>deriv f (u-τ) := by
    funext u
    have h := ((hf.differentiable (by simp) (u-τ)).hasDerivAt.comp u ((hasDerivAt_id _).sub_const τ)).deriv
    change deriv g u=deriv f (u-τ)*1 at h
    simpa using h
  have h2 (u : ℝ) : deriv (deriv g) u=deriv (deriv f) (u-τ) := by
    rw [h1]
    have h := ((hfd (u-τ)).hasDerivAt.comp u ((hasDerivAt_id _).sub_const τ)).deriv
    change _=deriv (deriv f) (u-τ)*1 at h
    simpa only [Function.comp_def,id_eq,mul_one] using h
  change roundLaplacian (fun y=>g ⟪p,y⟫_ℝ) y=_
  rw [roundLaplacian_zonal (hg.of_le (by simp)) hy,hp,one_pow,h2,h1]
  rfl

end YauGap.Sampling
