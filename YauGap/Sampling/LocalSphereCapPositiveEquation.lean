module
public import YauGap.Sampling.LocalSphereCapPositiveRepresentation
public import YauGap.Sampling.LocalSphereCapKernelThreeG
public import YauGap.Absorption

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation
open Metric Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff Topology

variable {n : ℕ}

theorem localSphereCapGreen_mul_integrable (n : ℕ) (μ : Measure (E (n+2))) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ,y∈unitSphere n) (hInt : ∀ x,Integrable (localConformalGreen n x) μ)
    (R : ℝ) (p x : E (n+2)) (f : E (n+2)→ℝ) (hf : ContinuousOn f (unitSphere n)) :
    Integrable (fun y=>localSphereCapGreen n R p x y*f y) μ := by
  let τ:=localSphereCapLevel R
  let w:=localSphereReflection p x τ
  let A:=(localSphereReflectionFactor p x τ)^localConformalExponent n
  have hI : Integrable (localSphereCapGreen n R p x) μ := (hInt x).sub ((hInt w).const_mul A)
  obtain ⟨C,hC⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hf
  exact hI.mul_bdd (local_integrable_continuousOn_sphere μ hμ f hf).1 (hμ.mono hC)

theorem localSphereCapPoisson_mul_integrable (n : ℕ) (hn : 2≤n)
    (p : sphere (0:E (n+2)) 1) [Nontrivial (localCapTangent (n:=n) p)]
    {R : ℝ} (hR : 0<R) (hR1 : R≤1) (x : E (n+2)) (hx : x∈localSphereCapSet p.val R)
    (Z : E (n+2)→ℝ) (hZ : ContinuousOn Z (unitSphere n)) :
    Integrable (fun y=>localSphereCapPoisson n R p.val x y*Z y) (localSphereCapBoundaryMeasure n R p) := by
  let κ:=localSphereCapBoundaryMeasure n R p
  let : IsFiniteMeasure κ:=localSphereCapBoundaryMeasure_finite n R p
  have hp := mem_sphere_zero_iff_norm.mp p.property
  have ⟨hτ,hτ1⟩:=localSphereCapLevel_range hR hR1
  have hOn := localSphereCapBoundaryMeasure_support n R p rfl ⟨by linarith,hτ1.le⟩
  let sx:=localSphereCapDistance p.val R x
  have hsx : 0<sx:=sub_pos.mpr ((localSphereCapLevel_mem p.val x hp hx.2 hR).1 hx.1)
  let e:=(sx/2)^2
  have he : 0<e:=by dsimp [e];positivity
  let H:=localSphereCapCollarFactor n R e p.val x
  have hH:=localSphereCapCollarFactor_continuous n R he p.val x
  have hI := local_integrable_continuousOn_sphere κ (hOn.mono fun y hy=>hy.1)
    (fun y=>(1-(localSphereCapLevel R)^2)*H y*Z y)
    ((continuousOn_const.mul hH.continuousOn).mul hZ)
  refine hI.congr ?_
  filter_upwards [hOn] with y hy
  have hq : e≤localChordCoordinate x y := localSphereCapCollar_separated p.val x y hp hx.2 hy.1 R hsx
    (by rw [hy.2];positivity)
  have hF:=localSphereCapCollarFactor_on_boundary n R he p.val x y hy.2 hq
  change (1-(localSphereCapLevel R)^2)*H y*Z y=_
  rw [show H y=localSphereCapBoundaryWeight n R p.val x y from hF]
  rfl

/-- Literal positive majorant equation, in extended nonnegative integrals,
derived from the proven exact spherical cap representation, not assumed. -/
theorem localSphereCap_positive_equation (n : ℕ) (hn : 2≤n)
    {M : Set (E (n+2))} {c : Round n→Bool}
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    (B : Bool→E (n+2)→ℝ) (hB : ∀s,ContDiff ℝ ∞ (B s)) (hTrace : EqOn (B false) (B true) M)
    (W : E (n+2)→ℝ) (hW : ContinuousOn W (unitSphere n))
    (hZ : ContinuousOn (glueSphereRegions M c B) (unitSphere n))
    (hW0 : ∀ y∈unitSphere n,0≤W y) (hZ0 : ∀ y∈unitSphere n,0≤glueSphereRegions M c B y)
    (μ : Measure (E (n+2))) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ,y∈unitSphere n)
    (hAtom : ∀ z,μ {z}=0) (hInt : ∀ z,Integrable (localConformalGreen n z) μ)
    (hνAtom : ∀ z : E (n+2),sphereVolume n {z}=0)
    (U : Set (E (n+2)))
    (hEq : localPositiveSourceDistribution μ U (glueSphereRegions M c B) (fun y=>W y-glueSphereRegions M c B y))
    {R : ℝ} (hR : 0<R) (hR1 : R≤1) (p : sphere (0:E (n+2)) 1)
    [Nontrivial (localCapTangent (n:=n) p)] (hU : closedBall p.val R∩unitSphere n⊆U)
    (x : E (n+2)) (hx : x∈localSphereCapSet p.val R) :
    let D:=localSphereCapSet p.val R
    let μD:=μ.restrict D
    let νD:=(sphereVolume n).restrict D
    let κ:=localSphereCapBoundaryMeasure n R p
    let G:=localSphereCapKernel n R p.val
    let P:=localSphereCapPoissonKernel n R p.val
    let u:=fun y=>ENNReal.ofReal (glueSphereRegions M c B y)
    let w:=fun y=>ENNReal.ofReal (W y)
    let S:=fun y=>ENNReal.ofReal (localConformalNormalizer n y)
    let a:=ENNReal.ofReal (localConformalMass n)
    S x*u x+localKernelAction μD G u x=localPositiveHarnackMajorant μD νD κ G P a u w x ∧
      localPositiveHarnackMajorant μD νD κ G P a u w x≠⊤ := by
  dsimp only
  let Z:=glueSphereRegions M c B
  let D:=localSphereCapSet p.val R
  let ν:=sphereVolume n
  let μD:=μ.restrict D
  let νD:=ν.restrict D
  let κ:=localSphereCapBoundaryMeasure n R p
  let : IsFiniteMeasure ν:=finite_sphereVolume n
  let : IsFiniteMeasure κ:=localSphereCapBoundaryMeasure_finite n R p
  have hp:=mem_sphere_zero_iff_norm.mp p.property
  have hν : ∀ᵐ y ∂ν,y∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hμD : ∀ᵐ y ∂μD,y∈D:=ae_restrict_mem (measurableSet_localSphereCapSet p.val R)
  have hνD : ∀ᵐ y ∂νD,y∈D:=ae_restrict_mem (measurableSet_localSphereCapSet p.val R)
  have hκ:=localSphereCapBoundaryMeasure_on_boundary n p hR hR1
  let g:=localSphereCapGreen n R p.val x
  have hIW : Integrable (fun y=>g y*W y) μD :=
    (localSphereCapGreen_mul_integrable n μ hμ hInt R p.val x W hW).restrict
  have hIZ : Integrable (fun y=>g y*Z y) μD :=
    (localSphereCapGreen_mul_integrable n μ hμ hInt R p.val x Z hZ).restrict
  have hIV : Integrable (fun y=>g y*Z y) νD :=
    (localSphereCapGreen_mul_integrable n ν hν (localConformal_sphere_integrable n hn) R p.val x Z hZ).restrict
  have hIP := localSphereCapPoisson_mul_integrable n hn p hR hR1 x hx Z hZ
  have hμA : μD {x}=0 := le_antisymm ((Measure.restrict_le_self (s:=D)) {x} |>.trans_eq (hAtom x)) bot_le
  have hνA : νD {x}=0 := le_antisymm ((Measure.restrict_le_self (s:=D)) {x} |>.trans_eq (hνAtom x)) bot_le
  have hReal := localSphereCap_representation n hn hM hc B hB hTrace hZ μ hμ hAtom hInt U
    (fun y=>W y-Z y) (hW.sub hZ) hEq hR hR1 p hU x hx.2 hx.1
  dsimp only at hReal
  rw [localSphereCapSet_restrict μ hμ p.val hp hR,localSphereCapSet_restrict ν hν p.val hp hR] at hReal
  change localConformalNormalizer n x*Z x=(∫ y,g y*(W y-Z y) ∂μD)+
      localConformalMass n*(∫ y,g y*Z y ∂νD)+(∫ y,localSphereCapPoisson n R p.val x y*Z y ∂κ) at hReal
  simp_rw [mul_sub] at hReal
  rw [integral_sub hIW hIZ] at hReal
  have hEqReal : localConformalNormalizer n x*Z x+(∫ y,g y*Z y ∂μD)=
      (∫ y,g y*W y ∂μD)+localConformalMass n*(∫ y,g y*Z y ∂νD)+
        (∫ y,localSphereCapPoisson n R p.val x y*Z y ∂κ) := by linarith
  have hIW' := localSphereCapKernel_weighted_integral n hn μD p.val x hp hR hR1 hx hμD hμA W hW0 hIW
  have hIZ' := localSphereCapKernel_weighted_integral n hn μD p.val x hp hR hR1 hx hμD hμA Z hZ0 hIZ
  have hIV' := localSphereCapKernel_weighted_integral n hn νD p.val x hp hR hR1 hx hνD hνA Z hZ0 hIV
  have hIP' := localSphereCapPoisson_weighted_integral n hn κ p.val x hp hR hR1 hx hκ Z hZ0 hIP
  have hGn : ∀ y∈D,y≠x→0≤g y:=fun y hy hne=>localSphereCapGreen_nonneg n hn p.val x y hp hx.2 hy.2 hR hR1 hx.1 hy.1 hne.symm
  have hμOff : ∀ᵐ y ∂μD,y≠x := ae_iff.mpr (by simpa using hμA)
  have hνOff : ∀ᵐ y ∂νD,y≠x := ae_iff.mpr (by simpa using hνA)
  have hWn : 0≤∫ y,g y*W y ∂μD := integral_nonneg_of_ae (by
    filter_upwards [hμD,hμOff] with y hy hne
    exact mul_nonneg (hGn y hy hne) (hW0 y hy.2))
  have hZn : 0≤∫ y,g y*Z y ∂μD := integral_nonneg_of_ae (by
    filter_upwards [hμD,hμOff] with y hy hne
    exact mul_nonneg (hGn y hy hne) (hZ0 y hy.2))
  have hVn : 0≤∫ y,g y*Z y ∂νD := integral_nonneg_of_ae (by
    filter_upwards [hνD,hνOff] with y hy hne
    exact mul_nonneg (hGn y hy hne) (hZ0 y hy.2))
  have hPn : 0≤∫ y,localSphereCapPoisson n R p.val x y*Z y ∂κ := integral_nonneg_of_ae (by
    filter_upwards [hκ] with y hy
    exact mul_nonneg (localSphereCapPoisson_nonneg n hn p.val x y hp hR hR1 hx hy) (hZ0 y hy.2))
  obtain ⟨l,hl,hL⟩:=localConformalNormalizer_lower n hn
  have hSn : 0≤localConformalNormalizer n x := hl.le.trans (hL x hx.2)
  have hAn : 0≤localConformalMass n := by
    unfold localConformalMass localConformalExponent
    have hh:(2:ℝ)≤n:=by exact_mod_cast hn
    exact mul_nonneg (by linarith) (by linarith)
  have he := congrArg ENNReal.ofReal hEqReal
  rw [ENNReal.ofReal_add (mul_nonneg hSn (hZ0 x hx.2)) hZn,
    ENNReal.ofReal_add (add_nonneg hWn (mul_nonneg hAn hVn)) hPn,
    ENNReal.ofReal_add hWn (mul_nonneg hAn hVn),
    ENNReal.ofReal_mul hSn,ENNReal.ofReal_mul hAn,hIW',hIZ',hIV',hIP'] at he
  constructor
  · exact he
  · unfold localPositiveHarnackMajorant
    rw [←hIW',←hIV',←hIP']
    exact (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩,ENNReal.ofReal_lt_top⟩).ne

end YauGap.Sampling
