module

public import YauGap.Rotation.ProjectedGradientDistanceRademacher
public import YauGap.Rotation.ContactDistanceLocal
public import YauGap.Hodge.TraceGradient

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric YauGap Geometry Sampling Hodge Harmonic
open scoped ContDiff Topology ENNReal NNReal InnerProductSpace
namespace YauGap.Rotation

variable {n:ℕ} {M:Set (E (n+2))} {v:E (n+2)→ℝ} {L:ℝ}
local notation "V" => E (n+2)

/-- Global Lipschitz clipping of the actual weighted log-distance.
On the strict positive-distance neighborhood this is exactly the
unclipped function, including its tangential derivative. -/
def clippedWeightedLogDistance (M:Set V) (v:V→ℝ) (L d:ℝ) (x:V) :=
  Real.log (max d (Contacts.distance M v L x))

theorem weightedDistance_lipschitz (hM:Hypersurface M) (hv:ContinuousOn v M)
    (hne:(Contacts.competitors M v).Nonempty) (hL:0≤L) :
    LipschitzWith ⟨Real.exp L,Real.exp_nonneg _⟩ (Contacts.distance M v L) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  exact Contacts.distance_lipschitz hM.1 hv hne hL x y

theorem clippedWeightedLogDistance_lipschitz (hM:Hypersurface M) (hv:ContinuousOn v M)
    (hne:(Contacts.competitors M v).Nonempty) (hL:0≤L) {d:ℝ} (hd:0<d) :
    LipschitzWith ⟨Real.exp L/d,by positivity⟩ (clippedWeightedLogDistance M v L d) := by
  have hLip:= (weightedDistance_lipschitz hM hv hne hL).max_const d
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let a:=max d (Contacts.distance M v L x)
  let b:=max d (Contacts.distance M v L y)
  have hA : d≤a:=le_max_left _ _
  have hB : d≤b:=le_max_left _ _
  have h := hLip.dist_le_mul x y
  have h : dist a b≤Real.exp L*dist x y := by
    change dist (max (Contacts.distance M v L x) d) (max (Contacts.distance M v L y) d)≤Real.exp L*dist x y at h
    dsimp [a,b];rw [max_comm d,max_comm d];exact h
  change dist (Real.log a) (Real.log b)≤Real.exp L/d*dist x y
  rw [Real.dist_eq,abs_le]
  have h1:=log_sub_bound_of_pos hd hA hB
  have h2:=log_sub_bound_of_pos hd hB hA
  rw [abs_sub_comm] at h2
  rw [Real.dist_eq] at h
  have hb : |a-b|/d≤Real.exp L/d*dist x y:=by
    apply (div_le_iff₀ hd).mpr
    convert h using 1
    field_simp
  exact ⟨by linarith [h2.trans hb],h1.trans hb⟩

theorem clippedWeightedLogDistance_eventuallyEq (hM:Hypersurface M) (hv:ContinuousOn v M)
    (hne:(Contacts.competitors M v).Nonempty) (hL:0≤L) {d:ℝ} {x:V}
    (hx:d<Contacts.distance M v L x) :
    clippedWeightedLogDistance M v L d=ᶠ[𝓝 x] weightedLogDistance M v L := by
  have hCont : ContinuousAt (Contacts.distance M v L) x := (weightedDistance_lipschitz hM hv hne hL).continuous.continuousAt
  filter_upwards [hCont.eventually (lt_mem_nhds hx)] with y hy
  exact congrArg Real.log (max_eq_right hy.le)

theorem intrinsicTraceGradient_eventuallyEq (hM:Hypersurface M) {f g:V→ℝ}
    {x:V} (hx:x∈M) (he:f=ᶠ[𝓝 x] g) :
    intrinsicTraceGradient M f x=intrinsicTraceGradient M g x := by
  obtain ⟨O,X,hX,u,hu,rfl⟩:=hM.2.2.2.1 x hx
  have hC := (hX.2.1.contDiffAt (hX.1.mem_nhds hu)).continuousAt
  have hEq : (f∘X)=ᶠ[𝓝 u] (g∘X) := hC.tendsto.eventually he
  rw [intrinsicTraceGradient_eq_chart hX hu,intrinsicTraceGradient_eq_chart hX hu]
  unfold chartGradAlong chartGradCoeffs
  rw [hEq.fderiv_eq]

/-- At true differentiability points of the radial extension the
intrinsic chart derivative equals the actual projected radial gradient,
without differentiability of the original scalar normal to the sphere. -/
theorem intrinsicTraceGradient_radial_eq (hM:Hypersurface M) {ψ:V→ℝ}
    {x:V} (hx:x∈M) (hd:DifferentiableAt ℝ (radialExtension ψ) x) :
    intrinsicTraceGradient M ψ x=surfaceTangent M x (gradient (radialExtension ψ) x) := by
  have he : EqOn (radialExtension ψ) ψ M := fun y hy=>radialExtension_eq_on_unit ψ (hM.2.2.1 y hy)
  rw [←intrinsicTraceGradient_congr_on hM he]
  obtain ⟨U,X,hX,u,hu,rfl⟩:=hM.2.2.2.1 x hx
  rw [intrinsicTraceGradient_eq_chart hX hu, surfaceTangent_eq_chart hX hu]
  apply Eq.symm
  unfold tangent
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨chartGradCoeffs X (radialExtension ψ∘X) u,rfl⟩
  · intro z hz
    obtain ⟨w,rfl⟩:=hz
    change ⟪gradient (radialExtension ψ) (X u)-chartGradAlong X (radialExtension ψ∘X) u,
      fderiv ℝ X u w⟫_ℝ=0
    rw [inner_sub_left,chartGradAlong_inner_tangent hX hu,inner_gradient_left]
    rw [fderiv_comp u hd ((hX.2.1.contDiffAt (hX.1.mem_nhds hu)).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,sub_self]

end YauGap.Rotation
