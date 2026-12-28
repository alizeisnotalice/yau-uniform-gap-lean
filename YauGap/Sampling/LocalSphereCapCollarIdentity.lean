module

public import YauGap.Sampling.LocalSphereCapBoundaryFactor
public import YauGap.Sampling.LocalSphereCapCutoff

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge
open Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ}

/-- Uniform positive chord from the pole to any point in the outer
half-level collar. The collar width depends on this actual pole;
nothing needs uniformity in the pole for the representation itself. -/
theorem localSphereCapCollar_separated (p x y : E (n+2)) (hp : ‖p‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (R : ℝ) (hxS : 0<localSphereCapDistance p R x)
    (hNear : localSphereCapDistance p R y≤localSphereCapDistance p R x/2) :
    (localSphereCapDistance p R x/2)^2≤localChordCoordinate x y := by
  have hInner : localSphereCapDistance p R x/2≤⟪p,x-y⟫_ℝ := by
    rw [inner_sub_right]
    unfold localSphereCapDistance at *
    linarith
  have hDist : localSphereCapDistance p R x/2≤dist y x := by
    refine hInner.trans ?_
    rw [dist_comm y x,dist_eq_norm]
    simpa only [hp,one_mul] using real_inner_le_norm p (x-y)
  rw [localChordCoordinate_eq x y hx hy,volumeSquaredChord,←dist_eq_norm]
  exact pow_le_pow_left₀ (by positivity) hDist 2

/-- Exact equality G=s·H on the outer collar of the actual cap,
including the boundary s=0. H is the same positive divided-difference
extension whose boundary value is the explicit Poisson weight. -/
theorem localSphereCapCollarIdentity (n : ℕ) (p x y : E (n+2)) (hp : ‖p‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    {R : ℝ} (hR : 0<R) (hR1 : R≤1) (hxB : x∈ball p R)
    (hLower : 0≤localSphereCapDistance p R y) (hUpper : localSphereCapDistance p R y≤localSphereCapDistance p R x/2) :
    localSphereCapGreen n R p x y=
      localSphereCapDistance p R y*localSphereCapCollarFactor n R
        ((localSphereCapDistance p R x/2)^2) p x y := by
  let τ:=localSphereCapLevel R
  let s:=localSphereCapDistance p R y
  let sx:=localSphereCapDistance p R x
  let e:=(sx/2)^2
  let β:=localSphereCapPoleFactor p x R
  let w:=localSphereReflection p x τ
  let α:=localSphereReflectionFactor p x τ
  let q:=localChordCoordinate x y
  have ⟨hτ,hτ1⟩:=localSphereCapLevel_range hR hR1
  have ht := (localSphereCapLevel_mem p x hp hx hR).1 hxB
  have hsx : 0<sx := sub_pos.mpr ht
  have he : 0<e := by dsimp [e];positivity
  have hq0 : e≤q := localSphereCapCollar_separated p x y hp hx hy R hsx hUpper
  have hq : 0<q := he.trans_le hq0
  have hxy : y≠x := by
    intro heq
    rw [heq] at hUpper
    change sx≤sx/2 at hUpper
    linarith
  have hw : ‖w‖=1 := localSphereReflection_norm p x hp hx hτ hτ1
  have hwOut := localSphereReflection_outside p x hp hx hτ hτ1 ht
  have hyw : y≠w := by
    intro heq
    rw [heq] at hLower
    exact hwOut.not_ge (sub_nonneg.mp hLower)
  have hα : 0<α := zero_lt_one.trans (localSphereReflectionFactor_gt_one p x hp hx hτ hτ1 ht)
  have hβ : 0<β := localSphereCapPoleFactor_pos p x hp hx hR hR1 hxB
  have hwq : 0<localChordCoordinate w y := by
    rw [localChordCoordinate_eq w y hw hy,volumeSquaredChord,←dist_eq_norm]
    exact sq_pos_of_pos (dist_pos.mpr hyw)
  have hChord : localChordCoordinate w y/α=q+β*s := by
    have h:=localSphereReflection_chord p x y hp hx hτ hτ1 ht
    change localChordCoordinate w y/α=q+4*(⟪p,x⟫_ℝ-τ)*(⟪p,y⟫_ℝ-τ)/(1-τ^2) at h
    rw [h]
    dsimp [β,s,localSphereCapPoleFactor,localSphereCapDistance]
    change _=q+(4*(⟪p,x⟫_ℝ-τ)/(1-τ^2))*(⟪p,y⟫_ℝ-τ)
    ring
  unfold localSphereCapGreen
  change localConformalGreen n x y-α^localConformalExponent n*localConformalGreen n w y=_
  rw [localConformalGreen_eq_chord n x y hx hy hxy,localConformalGreen_eq_chord n w y hw hy hyw]
  change q^(-localConformalExponent n)-α^localConformalExponent n*(localChordCoordinate w y)^(-localConformalExponent n)=_
  have hEq : α^localConformalExponent n*(localChordCoordinate w y)^(-localConformalExponent n)=
      (q+β*s)^(-localConformalExponent n) := by
    rw [←hChord,Real.div_rpow hwq.le hα.le,Real.rpow_neg hα.le]
    field_simp [Real.rpow_ne_zero _ hα.ne']
  rw [hEq]
  exact localSphereCap_divided_difference hq hβ.le hLower hq0

end YauGap.Sampling
