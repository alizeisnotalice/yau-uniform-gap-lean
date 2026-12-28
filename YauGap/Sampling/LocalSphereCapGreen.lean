module

public import YauGap.Sampling.LocalSphereReflectedPole
public import YauGap.Sampling.LocalConformalPotentialLimit
public import YauGap.Sampling.LocalGreenThreeG
public import YauGap.Sampling.LocalGreenPoisson

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge
open Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ}

noncomputable def localSphereCapLevel (R : ℝ) : ℝ:=1-R^2/2

theorem localSphereCapLevel_range {R : ℝ} (hR : 0<R) (hR1 : R≤1) :
    0<localSphereCapLevel R ∧ localSphereCapLevel R<1 := by
  unfold localSphereCapLevel
  constructor <;> nlinarith [sq_pos_of_pos hR,mul_nonneg hR.le (sub_nonneg.mpr hR1)]

theorem localSphereCapLevel_mem (p y : E (n+2)) (hp : ‖p‖=1) (hy : ‖y‖=1)
    {R : ℝ} (hR : 0<R) :
    y∈ball p R↔localSphereCapLevel R<⟪p,y⟫_ℝ := by
  have h := localChordCoordinate_eq p y hp hy
  rw [localChordCoordinate,volumeSquaredChord,←dist_eq_norm] at h
  rw [mem_ball]
  unfold localSphereCapLevel
  constructor <;> intro h' <;> nlinarith [dist_nonneg (x:=y) (y:=p)]

noncomputable def localSphereCapGreen (n : ℕ) (R : ℝ) (p x y : E (n+2)) : ℝ :=
  let τ:=localSphereCapLevel R
  localConformalGreen n x y-
    (localSphereReflectionFactor p x τ)^(localConformalExponent n)*
      localConformalGreen n (localSphereReflection p x τ) y

/-- The reflected pole is genuinely outside the spherical cap. -/
theorem localSphereReflection_outside (p x : E (n+2)) (hp : ‖p‖=1) (hx : ‖x‖=1)
    {τ : ℝ} (hτ : 0<τ) (hτ1 : τ<1) (ht : τ<⟪p,x⟫_ℝ) :
    ⟪p,localSphereReflection p x τ⟫_ℝ<τ := by
  let t:=⟪p,x⟫_ℝ
  let D:=1+τ^2-2*τ*t
  have ht1 : t≤1 := by simpa only [t,hp,hx,mul_one] using real_inner_le_norm p x
  have hD : 0<D := by dsimp [D];nlinarith [sq_pos_of_pos (sub_pos.mpr hτ1),mul_nonneg hτ.le (sub_nonneg.mpr ht1)]
  rw [localSphereReflection,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hp,one_pow,mul_one]
  change (1-τ^2)/D*t+(1-(1-τ^2)/D)/τ<τ
  have hEq : τ-((1-τ^2)/D*t+(1-(1-τ^2)/D)/τ)=(1-τ^2)*(t-τ)/D := by
    field_simp [hτ.ne',hD.ne']
    dsimp [D]
    ring
  have hT : 0<1-τ^2 := by nlinarith [mul_pos (sub_pos.mpr hτ1) (show 0<1+τ by positivity)]
  have hPos : 0<(1-τ^2)*(t-τ)/D := div_pos (mul_pos hT (sub_pos.mpr ht)) hD
  linarith only [hEq,hPos]

/-- Exact actual spherical Dirichlet Green difference on a chord cap.
The Euclidean distance product receives just the bounded curvature
factor 1/(1−R²/4); it is not a substituted flat kernel. -/
theorem localSphereCapGreen_formula (n : ℕ) (p x y : E (n+2)) (hp : ‖p‖=1)
    (hx : ‖x‖=1) (hy : ‖y‖=1) {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hxB : x∈ball p R) (hyB : y∈closedBall p R) (hxy : y≠x) :
    localSphereCapGreen n R p x y=dist y x^(-((n:ℝ)-1))-
      (dist y x^2+(R^2-dist x p^2)*(R^2-dist y p^2)/(R^2*(1-R^2/4)))^(-localConformalExponent n) := by
  let τ:=localSphereCapLevel R
  let α:=localSphereReflectionFactor p x τ
  let w:=localSphereReflection p x τ
  have ⟨hτ,hτ1⟩:=localSphereCapLevel_range hR hR1
  have hxτ : τ<⟪p,x⟫_ℝ := (localSphereCapLevel_mem p x hp hx hR).1 hxB
  have hyτ : τ≤⟪p,y⟫_ℝ := by
    have h:=localChordCoordinate_eq p y hp hy
    rw [localChordCoordinate,volumeSquaredChord,←dist_eq_norm] at h
    have hDist := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hyB) 2
    dsimp [τ,localSphereCapLevel];linarith
  have hw : ‖w‖=1 := localSphereReflection_norm p x hp hx hτ hτ1
  have hwOut := localSphereReflection_outside p x hp hx hτ hτ1 hxτ
  have hyw : y≠w := by
    intro he;rw [he] at hyτ;exact hwOut.not_ge hyτ
  have hα : 0<α := zero_lt_one.trans (localSphereReflectionFactor_gt_one p x hp hx hτ hτ1 hxτ)
  have hChord := localSphereReflection_chord p x y hp hx hτ hτ1 hxτ
  have hq : 0<localChordCoordinate w y := by
    rw [localChordCoordinate_eq w y hw hy,volumeSquaredChord,←dist_eq_norm]
    exact sq_pos_of_pos (dist_pos.mpr hyw)
  have hB : 1-R^2/4>0 := by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hR1)]
  have he : localChordCoordinate w y/α =
      dist y x^2+(R^2-dist x p^2)*(R^2-dist y p^2)/(R^2*(1-R^2/4)) := by
    have hpx := localChordCoordinate_eq p x hp hx
    have hpy := localChordCoordinate_eq p y hp hy
    rw [localChordCoordinate,volumeSquaredChord,←dist_eq_norm] at hpx hpy
    rw [localChordCoordinate_eq x y hx hy,volumeSquaredChord,←dist_eq_norm] at hChord
    change localChordCoordinate w y/α = _ at hChord
    rw [hChord]
    have hD : 0<1-τ^2 := by nlinarith [mul_pos (sub_pos.mpr hτ1) (show 0<1+τ by positivity)]
    have heq : 1-τ^2=R^2*(1-R^2/4) := by dsimp [τ,localSphereCapLevel];ring
    rw [heq]
    have h1 : 2*(⟪p,x⟫_ℝ-τ)=R^2-dist x p^2 := by dsimp [τ,localSphereCapLevel];linarith
    have h2 : 2*(⟪p,y⟫_ℝ-τ)=R^2-dist y p^2 := by dsimp [τ,localSphereCapLevel];linarith
    rw [←h1,←h2];ring
  unfold localSphereCapGreen
  change localConformalGreen n x y-α^localConformalExponent n*localConformalGreen n w y=_
  rw [localConformalGreen_eq_chord n w y hw hy hyw,←he]
  congr 1
  rw [Real.div_rpow hq.le hα.le,Real.rpow_neg hα.le]
  field_simp [Real.rpow_ne_zero _ hα.ne']

end YauGap.Sampling
