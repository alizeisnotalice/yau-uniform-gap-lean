module

public import YauGap.Sampling.LocalSphereCapBoundaryLimit
public import YauGap.Sampling.LocalConformalFixedCutoff
public import YauGap.Sampling.LocalConformalNormalizerUniform

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Separation YauGap.Rotation
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ}

noncomputable def localSphereCapPoisson (n : ℕ) (R : ℝ) (p x y : E (n+2)) : ℝ :=
  (1-(localSphereCapLevel R)^2)*localSphereCapBoundaryWeight n R p x y

/-- The actual conformal Dirichlet representation on the sphere cap for
a continuous common-trace chamber profile, obtained as the limit of
globally smooth tests, with its genuine reflected Green kernel and
actual positive boundary measure. Neither representation nor PDE
inversion is an extra hypothesis. -/
theorem localSphereCap_representation (n : ℕ) (hn : 2≤n)
    {M : Set (E (n+2))} {c : Round n→Bool}
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    (B : Bool→E (n+2)→ℝ) (hB : ∀s,ContDiff ℝ ∞ (B s)) (hTrace : EqOn (B false) (B true) M)
    (hZ : ContinuousOn (glueSphereRegions M c B) (unitSphere n))
    (μ : Measure (E (n+2))) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ,y∈unitSphere n)
    (hAtom : ∀ z,μ {z}=0) (hInt : ∀ z,Integrable (localConformalGreen n z) μ)
    (U : Set (E (n+2))) (b : E (n+2)→ℝ) (hb : ContinuousOn b (unitSphere n))
    (hEq : localPositiveSourceDistribution μ U (glueSphereRegions M c B) b)
    {R : ℝ} (hR : 0<R) (hR1 : R≤1) (p : sphere (0 : E (n+2)) 1) [Nontrivial ((ℝ ∙ (p.val : E (n+2)))ᗮ : Submodule ℝ (E (n+2)))]
    (hU : closedBall p.val R∩unitSphere n⊆U)
    (x : E (n+2)) (hx : ‖x‖=1) (hxB : x∈ball p.val R) :
    let Z:=glueSphereRegions M c B
    let G:=localSphereCapGreen n R p.val x
    let D:={y:E (n+2)|0<localSphereCapDistance p.val R y}
    localConformalNormalizer n x*Z x=
      (∫ y in D,G y*b y ∂μ)+ localConformalMass n*(∫ y in D,G y*Z y ∂sphereVolume n)+
      (∫ y,localSphereCapPoisson n R p.val x y*Z y ∂localSphereCapBoundaryMeasure n R p) := by
  let ν:=sphereVolume n
  let : IsFiniteMeasure ν:=finite_sphereVolume n
  let Z:=glueSphereRegions M c B
  let DZ:=glueSphereRegions M c (roundGradient∘B)
  let τ:=localSphereCapLevel R
  let w:=localSphereReflection p.val x τ
  let α:=localSphereReflectionFactor p.val x τ
  let A:=α^localConformalExponent n
  let G:=localConformalDifference n A x w
  let D:={y:E (n+2)|0<localSphereCapDistance p.val R y}
  have hGCap : G=localSphereCapGreen n R p.val x := rfl
  have hp : ‖p.val‖=1:=mem_sphere_zero_iff_norm.mp p.property
  have ⟨hτ,hτ1⟩:=localSphereCapLevel_range hR hR1
  have hxτ : τ<⟪p.val,x⟫_ℝ := (localSphereCapLevel_mem p.val x hp hx hR).1 hxB
  have hw : ‖w‖=1 := localSphereReflection_norm p.val x hp hx hτ hτ1
  have hwOut := localSphereReflection_outside p.val x hp hx hτ hτ1 hxτ
  let sx:=localSphereCapDistance p.val R x
  have hsx : 0<sx := sub_pos.mpr hxτ
  let e:=(sx/2)^2
  let H:=localSphereCapCollarFactor n R e p.val x
  have he : 0<e := by dsimp [e];positivity
  let t:=fun j=>sx/2*localConformalRegularScale j
  have ht (j : ℕ) : 0<t j := mul_pos (by positivity) (localConformalRegularScale_pos j)
  have hScale (j : ℕ) : localConformalRegularScale j≤1 := by
    unfold localConformalRegularScale
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  have hte (j : ℕ) : t j≤sx/2 := by dsimp [t];exact mul_le_of_le_one_right (by positivity) (hScale j)
  have ht0 : Tendsto t atTop (𝓝 0) := by
    simpa only [mul_zero] using localConformalRegularScale_tendsto.const_mul (sx/2)
  let χ:=fun j=>localSphereCapCutoff (t j) R p.val
  have hχ (j : ℕ) := localSphereCapCutoff_contDiff (t j) R p.val
  have hχSup (j : ℕ) : tsupport (χ j)∩unitSphere n⊆U := by
    intro y hy
    exact hU ⟨localSphereCapCutoff_support (ht j) hR p.val hp hy,hy.2⟩
  have hχx (j : ℕ) : χ j x=1 := localSphereCapCutoff_one (ht j) R p.val x
    ((hte j).trans (by dsimp [sx];linarith))
  have hχw (j : ℕ) : χ j w=0 := localSphereCapCutoff_zero (ht j) R p.val w (sub_nonpos.mpr hwOut.le)
  have hOn : ∀ᵐ y ∂ν,y∈unitSphere n := ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hGm : Measurable G := (measurable_localConformalGreen n x).sub
    (measurable_const.mul (measurable_localConformalGreen n w))
  have hGIμ : Integrable G μ := (hInt x).sub ((hInt w).const_mul A)
  have hGI : Integrable G ν := (localConformal_sphere_integrable n hn x).sub
    ((localConformal_sphere_integrable n hn w).const_mul A)
  have hId (y : E (n+2)) (hy : y∈unitSphere n) (hyS : localSphereCapDistance p.val R y∈Icc 0 (sx/2)) :
      G y=localSphereCapDistance p.val R y*H y := by
    rw [hGCap]
    exact localSphereCapCollarIdentity n p.val x y hp hx hy hR hR1 hxB hyS.1 hyS.2
  let a:=fun y=>localConformalMass n*Z y
  let d:=fun y=>((n:ℝ)+1)*⟪p.val,y⟫_ℝ*Z y-2*⟪DZ y,roundProjection y p.val⟫_ℝ
  let f:=fun y=>Z y*(1-⟪p.val,y⟫_ℝ^2)
  have ha : ContinuousOn a (unitSphere n) := continuousOn_const.mul hZ
  have hf : ContinuousOn f (unitSphere n) :=
    hZ.mul (continuousOn_const.sub (((innerSL ℝ p.val).continuous.pow 2).continuousOn))
  let L:=fun s y=>((n:ℝ)+1)*⟪p.val,y⟫_ℝ*B s y-
    2*⟪roundGradient (B s) y,roundProjection y p.val⟫_ℝ
  have hL (s : Bool) : Continuous (L s) := by
    have hB' : Continuous (roundGradient (B s)) := continuous_iff_continuousAt.mpr
      (fun y=>(contDiffAt_sphereProjectedGradient_of_contDiffAt (hB s).contDiffAt).continuousAt)
    have hProj : Continuous (fun y:E (n+2)=>roundProjection y p.val) := by
      unfold roundProjection
      exact continuous_const.sub (((innerSL ℝ p.val).continuous.comp continuous_id).smul continuous_id)
    exact ((continuous_const.mul (innerSL ℝ p.val).continuous).mul (hB s).continuous).sub
      (continuous_const.mul (hB'.inner hProj))
  have hD : d=glueSphereRegions M c L := by
    funext y
    classical
    by_cases hy:y∈region M c false <;> simp [d,L,Z,DZ,glueSphereRegions,hy]
  have hdI : Integrable d ν := by rw [hD];exact local_glued_sphere_integrable hM hc L hL
  obtain ⟨Cd,hCd⟩:=local_glued_sphere_bound (M:=M) (c:=c) L hL
  have hLim := localSphereCapBoundaryLimit n hn hR hR1 p t ht hte ht0 G H a d f
    hGm hGI (localSphereCapCollarFactor_continuous n R he p.val x) ha hdI.1 hf Cd
    (fun y hy=>by rw [hD];exact hCd y hy) hId
  obtain ⟨Cb,hCb⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hb
  have hbI : Integrable (fun y=>G y*b y) μ := hGIμ.mul_bdd
    (local_integrable_continuousOn_sphere μ hμ b hb).1 (hμ.mono hCb)
  have hLimB := localSphereCapCutoff_integral_tendsto μ p.val R t ht ht0 (fun y=>G y*b y) hbI
  have hEqj (j : ℕ) :
      (∫ y,χ j y*(G y*b y) ∂μ)+
      (∫ y,G y*(χ j y*a y+localSphereCapCutoffD (t j) (localSphereCapDistance p.val R y)*d y-
        localSphereCapCutoffDD (t j) (localSphereCapDistance p.val R y)*f y) ∂ν)=
      localConformalNormalizer n x*Z x := by
    have h := localConformal_fixed_cutoff n hn hM hc B hB hTrace hZ μ hμ U b hb hEq x w hx hw
      (hAtom x) (hAtom w) (hInt x) (hInt w) A (χ j) (hχ j) (hχSup j) (hχx j) (hχw j)
    change localConformalNormalizer n x*Z x=
      (∫ y,G y*(χ j y*b y) ∂μ)+
        (∫ y,G y*(localConformalMass n*Z y*χ j y-Z y*roundLaplacian (χ j) y-
          2*⟪DZ y,roundGradient (χ j) y⟫_ℝ) ∂ν) at h
    rw [h]
    congr 1
    · apply integral_congr_ae;exact ae_of_all _ fun y=>by ring
    · apply integral_congr_ae
      filter_upwards [hOn] with y hy
      have hLap := localSphereCapCutoff_roundLaplacian (t j) R p.val y hp hy
      have hGrad := localSphereCapCutoff_roundGradient (t j) R p.val y
      change _=G y*(localConformalMass n*Z y*χ j y-
        Z y*roundLaplacian (localSphereCapCutoff (t j) R p.val) y-
        2*⟪DZ y,roundGradient (localSphereCapCutoff (t j) R p.val) y⟫_ℝ)
      rw [hLap,hGrad,real_inner_smul_right]
      dsimp [a,d,f,χ]
      ring
  have hRes := tendsto_nhds_unique ((hLimB.add hLim).congr hEqj) tendsto_const_nhds
  have hBdy : (∫ y,H y*f y ∂localSphereCapBoundaryMeasure n R p)=
      ∫ y,localSphereCapPoisson n R p.val x y*Z y ∂localSphereCapBoundaryMeasure n R p := by
    apply integral_congr_ae
    filter_upwards [localSphereCapBoundaryMeasure_support n R p rfl ⟨by linarith,hτ1.le⟩] with y hy
    have hq : e≤localChordCoordinate x y := localSphereCapCollar_separated p.val x y hp hx hy.1 R hsx
      (by rw [hy.2];positivity)
    have hF := localSphereCapCollarFactor_on_boundary n R he p.val x y hy.2 hq
    change H y*(Z y*(1-⟪p.val,y⟫_ℝ^2))=_
    have ht' : ⟪p.val,y⟫_ℝ=τ := sub_eq_zero.mp hy.2
    rw [show H y=localSphereCapBoundaryWeight n R p.val x y from hF,ht',localSphereCapPoisson]
    ring
  have hV : (∫ y in D,G y*a y ∂ν)=localConformalMass n*(∫ y in D,G y*Z y ∂ν) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by dsimp [a];ring
  change localConformalNormalizer n x*Z x=(∫ y in D,G y*b y ∂μ)+
    localConformalMass n*(∫ y in D,G y*Z y ∂ν)+(∫ y,localSphereCapPoisson n R p.val x y*Z y ∂localSphereCapBoundaryMeasure n R p)
  change (∫ y in D,G y*b y ∂μ)+((∫ y in D,G y*a y ∂ν)+(∫ y,H y*f y ∂localSphereCapBoundaryMeasure n R p))=
    localConformalNormalizer n x*Z x at hRes
  rw [hV,hBdy] at hRes
  linarith

end YauGap.Sampling
