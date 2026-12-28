module

public import YauGap.Sampling.LocalSphereRadialLaplacian

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Hodge
open Filter Set
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ}

noncomputable def localConformalExponent (n : ℕ) : ℝ := ((n:ℝ)-1)/2
noncomputable def localConformalMass (n : ℕ) : ℝ :=
  localConformalExponent n*(localConformalExponent n+1)

/-- A genuinely globally smooth positive scalar which equals t+ε
on a neighborhood of the actual nonnegative chord range. -/
noncomputable def localConformalRegularArg (ε t : ℝ) : ℝ :=
  ε/2+(t+ε/2)*Real.smoothTransition ((t+ε/2)/(ε/4))

theorem localConformalRegularArg_pos {ε : ℝ} (hε : 0<ε) (t : ℝ) :
    0<localConformalRegularArg ε t := by
  unfold localConformalRegularArg
  by_cases h : t+ε/2≤0
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h (by positivity)),mul_zero,add_zero]
    positivity
  · exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (le_of_not_ge h) (Real.smoothTransition.nonneg _))

theorem localConformalRegularArg_contDiff (ε : ℝ) :
    ContDiff ℝ ∞ (localConformalRegularArg ε) := by
  apply contDiff_const.add
  exact (contDiff_id.add contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _))

theorem localConformalRegularArg_eq {ε t : ℝ} (hε : 0<ε) (ht : -ε/4<t) :
    localConformalRegularArg ε t=t+ε := by
  unfold localConformalRegularArg
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity : 0<ε/4)).2 (by linarith)),mul_one]
  ring

noncomputable def localConformalRegularProfile (n : ℕ) (ε t : ℝ) : ℝ :=
  (localConformalRegularArg ε t)^(-localConformalExponent n)

theorem localConformalRegularProfile_contDiff (n : ℕ) {ε : ℝ} (hε : 0<ε) :
    ContDiff ℝ ∞ (localConformalRegularProfile n ε) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  exact (Real.contDiffAt_rpow_const_of_ne (localConformalRegularArg_pos hε t).ne').comp t
    (localConformalRegularArg_contDiff ε).contDiffAt

theorem localConformalRegularProfile_derivs (n : ℕ) {ε q : ℝ}
    (hε : 0<ε) (hq : 0≤q) :
    let a:=localConformalExponent n
    let f:=localConformalRegularProfile n ε
    f q=(q+ε)^(-a) ∧
    deriv f q=(-a)*(q+ε)^(-a-1) ∧
    deriv (deriv f) q=a*(a+1)*(q+ε)^(-a-2) := by
  let a:=localConformalExponent n
  let f:=localConformalRegularProfile n ε
  have hf (t : ℝ) (ht : -ε/4<t) : f t=(t+ε)^(-a) := by
    unfold f localConformalRegularProfile
    rw [localConformalRegularArg_eq hε ht]
  have hd (t : ℝ) (ht : -ε/4<t) : deriv f t=(-a)*(t+ε)^(-a-1) := by
    have hE : f=ᶠ[𝓝 t] (fun u=>(u+ε)^(-a)) :=
      Filter.Eventually.mono (show ∀ᶠ u in 𝓝 t,u∈Ioi (-ε/4) from Ioi_mem_nhds ht) (fun u hu=>hf u hu)
    rw [hE.deriv_eq]
    have hD : HasDerivAt (fun u:ℝ=>u+ε) 1 t := (hasDerivAt_id t).add_const ε
    have h := (Real.hasDerivAt_rpow_const (x:=t+ε) (p:=-a)
      (Or.inl (show 0<t+ε by linarith).ne')).comp t hD
    simpa only [Function.comp_def, mul_one] using h.deriv
  have hq' : -ε/4<q := by linarith
  refine ⟨hf q hq',hd q hq',?_⟩
  have hE : deriv f=ᶠ[𝓝 q] (fun t=>(-a)*(t+ε)^(-a-1)) :=
    Filter.Eventually.mono (show ∀ᶠ t in 𝓝 q,t∈Ioi (-ε/4) from Ioi_mem_nhds hq') (fun t ht=>hd t ht)
  rw [hE.deriv_eq]
  have hD : HasDerivAt (fun u:ℝ=>u+ε) 1 q := (hasDerivAt_id q).add_const ε
  have h := ((Real.hasDerivAt_rpow_const (x:=q+ε) (p:=-a-1)
    (Or.inl (show 0<q+ε by linarith).ne')).comp q hD).const_mul (-a)
  change HasDerivAt (fun t=>(-a)*(t+ε)^(-a-1)) _ q at h
  rw [h.deriv]
  rw [show -a-1-1 = -a-2 by ring]
  ring

noncomputable def localConformalRegularGreen (n : ℕ) (ε : ℝ) (p y : E (n+2)) : ℝ :=
  localConformalRegularProfile n ε (localChordCoordinate p y)

theorem localConformalRegularGreen_contDiff (n : ℕ) {ε : ℝ} (hε : 0<ε) (p : E (n+2)) :
    ContDiff ℝ ∞ (localConformalRegularGreen n ε p) :=
  (localConformalRegularProfile_contDiff n hε).comp (contDiff_localChordCoordinate p)

/-- Actual smooth spherical fundamental-solution approximation:
L=−Δ_S+(n²−1)/4 sends the regularized chord power to a positive
approximate point mass, with its exact algebraic density. -/
theorem localConformalRegularGreen_laplacian (n : ℕ) {ε : ℝ} (hε : 0<ε)
    (p y : E (n+2)) (hp : ‖p‖=1) (hy : ‖y‖=1) :
    let q:=localChordCoordinate p y
    let a:=localConformalExponent n
    (-roundLaplacian (localConformalRegularGreen n ε p) y+
      localConformalMass n*localConformalRegularGreen n ε p y) =
      a*(a+1)*ε*(4+ε)*(q+ε)^(-a-2) := by
  let q:=localChordCoordinate p y
  let a:=localConformalExponent n
  have hq : 0≤q := by rw [show q=volumeSquaredChord p y from localChordCoordinate_eq p y hp hy];exact sq_nonneg _
  have hqε : 0<q+ε := by positivity
  obtain ⟨h0,h1,h2⟩:=localConformalRegularProfile_derivs n hε hq
  unfold localConformalRegularGreen
  rw [roundLaplacian_localChord p y hp hy _ (localConformalRegularProfile_contDiff n hε)]
  change -(q*(4-q)*deriv (deriv (localConformalRegularProfile n ε)) q+
    ((n:ℝ)+1)*(2-q)*deriv (localConformalRegularProfile n ε) q)+
    (a*(a+1))*localConformalRegularProfile n ε q=_
  rw [h0,h1,h2]
  have hPow₁ : (q+ε)^(-a-1)=(q+ε)^(-a-2)*(q+ε) := by
    rw [show -a-1=-a-2+1 by ring,Real.rpow_add hqε,Real.rpow_one]
  have hPow₂ : (q+ε)^(-a)=(q+ε)^(-a-2)*(q+ε)^2 := by
    calc
      _=(q+ε)^(-a-2+2) := by congr 1;ring
      _=_ := by rw [Real.rpow_add hqε,Real.rpow_two]
  change -(q*(4-q)*(a*(a+1)*(q+ε)^(-a-2))+
    ((n:ℝ)+1)*(2-q)*((-a)*(q+ε)^(-a-1)))+(a*(a+1))*(q+ε)^(-a)=_
  rw [hPow₁,hPow₂,show (n:ℝ)+1=2*(a+1) by dsimp [a,localConformalExponent];ring]
  ring

end YauGap.Sampling
