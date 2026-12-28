module

public import YauGap.Hodge.Zonal
public import YauGap.Sampling.VolumeMinimalChord
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge
open Filter Set MeasureTheory
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ}

/-- A global smooth extension of the exact squared chord on the unit sphere.
Its ambient behavior off the sphere is immaterial. -/
noncomputable def localChordCoordinate (p x : E (n+2)) : ℝ := 2-2*⟪p,x⟫_ℝ

theorem contDiff_localChordCoordinate (p : E (n+2)) : ContDiff ℝ ∞ (localChordCoordinate p) :=
  contDiff_const.sub (contDiff_const.mul (innerSL ℝ p).contDiff)

theorem localChordCoordinate_eq (p x : E (n+2)) (hp : ‖p‖=1) (hx : ‖x‖=1) :
    localChordCoordinate p x=volumeSquaredChord p x := by
  unfold localChordCoordinate volumeSquaredChord
  rw [norm_sub_sq_real,hp,hx,real_inner_comm]
  ring

/-- Exact zonal round Laplacian in squared chord coordinates, at every
point of the sphere including both poles. -/
theorem roundLaplacian_localChord (p x : E (n+2)) (hp : ‖p‖=1) (hx : ‖x‖=1)
    (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) :
    roundLaplacian (fun y=>f (localChordCoordinate p y)) x=
      (localChordCoordinate p x*(4-localChordCoordinate p x))*deriv (deriv f) (localChordCoordinate p x)+
        ((n:ℝ)+1)*(2-localChordCoordinate p x)*deriv f (localChordCoordinate p x) := by
  let g : ℝ→ℝ := fun t=>f (2-2*t)
  have hA : ContDiff ℝ ∞ (fun t : ℝ=>2-2*t) :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  have hg : ContDiff ℝ 2 g := (hf.comp hA).of_le (by simp)
  have hD (t : ℝ) : HasDerivAt (fun s:ℝ=>2-2*s) (-2) t := by
    simpa using ((hasDerivAt_id t).const_mul 2).const_sub 2
  have h1 : deriv g=fun t=>deriv f (2-2*t)*(-2) := by
    funext t
    exact ((hf.differentiable (by simp) _).hasDerivAt.comp t (hD t)).deriv
  have h2 (t : ℝ) : deriv (deriv g) t=deriv (deriv f) (2-2*t)*4 := by
    rw [h1]
    have hfd : Differentiable ℝ (deriv f) :=
      ((contDiff_infty_iff_deriv.mp hf).2).differentiable (by simp)
    have hh := ((hfd _).hasDerivAt.comp t (hD t)).mul_const (-2)
    change HasDerivAt (fun t=>deriv f (2-2*t)*(-2)) _ t at hh
    rw [hh.deriv]
    ring
  change roundLaplacian (fun y=>g ⟪p,y⟫_ℝ) x=_
  rw [roundLaplacian_zonal hg hx,hp,h2,h1]
  unfold localChordCoordinate
  ring

/-- Radial Jacobian in squared-chord coordinate, up to the dimensional
surface-area normalization. -/
noncomputable def localChordWeight (n : ℕ) (q : ℝ) : ℝ :=
  (q*(4-q))^(((n:ℝ)-1)/2)

noncomputable def localChordFluxWeight (n : ℕ) (q : ℝ) : ℝ :=
  (q*(4-q))^(((n:ℝ)+1)/2)

theorem localChordFluxWeight_pos (n : ℕ) {q : ℝ} (hq : q∈Ioo 0 4) :
    0<localChordFluxWeight n q :=
  Real.rpow_pos_of_pos (mul_pos hq.1 (sub_pos.mpr hq.2)) _

theorem localChordWeight_pos (n : ℕ) {q : ℝ} (hq : q∈Ioo 0 4) :
    0<localChordWeight n q :=
  Real.rpow_pos_of_pos (mul_pos hq.1 (sub_pos.mpr hq.2)) _

theorem localChordFluxWeight_factor (n : ℕ) {q : ℝ} (hq : q∈Ioo 0 4) :
    localChordFluxWeight n q=(q*(4-q))*localChordWeight n q := by
  unfold localChordFluxWeight localChordWeight
  rw [show ((n:ℝ)+1)/2=1+((n:ℝ)-1)/2 by ring,
      Real.rpow_add (mul_pos hq.1 (sub_pos.mpr hq.2)),Real.rpow_one]

theorem localChordFluxWeight_hasDerivAt (n : ℕ) {q : ℝ} (hq : q∈Ioo 0 4) :
    HasDerivAt (localChordFluxWeight n)
      (((n:ℝ)+1)*(2-q)*localChordWeight n q) q := by
  have hP : HasDerivAt (fun x:ℝ=>x*(4-x)) ((4-q)-q) q := by
    simpa [sub_eq_add_neg] using (hasDerivAt_id q).fun_mul ((hasDerivAt_id q).const_sub 4)
  have hq0 := mul_pos hq.1 (sub_pos.mpr hq.2)
  have h := (Real.hasDerivAt_rpow_const (x:=q*(4-q)) (p:=((n:ℝ)+1)/2)
    (Or.inl hq0.ne')).comp q hP
  change HasDerivAt (localChordFluxWeight n) _ q at h
  convert h using 1
  unfold localChordWeight
  rw [show ((n:ℝ)+1)/2-1=((n:ℝ)-1)/2 by ring]
  ring

/-- Exact divergence-form radial equation used to manufacture compact
smooth radial Green tests, no weak derivative identity hidden in it. -/
theorem localChord_radial_flux_identity (n : ℕ) {q : ℝ} (hq : q∈Ioo 0 4)
    (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) :
    deriv (fun t=>localChordFluxWeight n t * deriv f t) q =
      localChordWeight n q * (q*(4-q)*deriv (deriv f) q+
        ((n:ℝ)+1)*(2-q)*deriv f q) := by
  have hfd : Differentiable ℝ (deriv f) := ((contDiff_infty_iff_deriv.mp hf).2).differentiable (by simp)
  rw [((localChordFluxWeight_hasDerivAt n hq).fun_mul (hfd q).hasDerivAt).deriv,
    localChordFluxWeight_factor n hq]
  ring

end YauGap.Sampling
