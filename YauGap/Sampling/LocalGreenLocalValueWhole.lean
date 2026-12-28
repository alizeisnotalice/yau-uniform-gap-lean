module

public import YauGap.Sampling.LocalGreenLocalValueSurfaceVolume
public import YauGap.Sampling.LocalGreenLocalValueLipschitzGradient
public import YauGap.Sampling.RootLocalGreenRemainderPhysical
public import YauGap.Sampling.LocalPositiveCapGrowth

/-! # Entire actual signed cap: primary and regular decomposition -/

@[expose] public noncomputable section
open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Separation
variable {n : ℕ}

/-- Local physical data, not estimates of the unknown derivatives. -/
structure LocalChordCapData (M:Set (E (n+2))) (c:Round n→Bool)
    (a:ℝ≥0∞) (p:sphere (0:E (n+2)) 1) (R K B:ℝ)
    (F:Bool→E (n+2)→ℝ) (b:E (n+2)→ℝ) (U:Set (E (n+2))) : Prop where
  hypersurface : Hypersurface M
  sides : GlobalSides (wall M) c
  finiteScale : a≠⊤
  radiusPos : 0<R
  radiusSmall : R≤1/8
  growthNonneg : 0≤K
  boundNonneg : 0≤B
  smooth : ∀ s,ContDiff ℝ ∞ (F s)
  trace : EqOn (F false) (F true) M
  valueContinuous : ContinuousOn (glueSphereRegions M c F) (unitSphere n)
  chargeContinuous : ContinuousOn b (unitSphere n)
  distribution : localPositiveSourceDistribution (a•surfaceMeasure M) U (glueSphereRegions M c F) b
  capInside : closedBall p.val R∩unitSphere n⊆U
  growth : ∀w∈localSphereCapSet p.val (R/4),∀ r : ℝ, 0 < r → r ≤ 2*R →
    (a•surfaceMeasure M).real (closedBall w r)≤K*r^n
  chargeBound : ∀y∈localSphereCapSet p.val R,|b y|≤B
  valueBound : ∀y∈localSphereCapSet p.val R,|glueSphereRegions M c F y|≤B
  rimBound : ∀y∈localSphereCapBoundarySet p.val R,|glueSphereRegions M c F y|≤B

variable {M:Set (E (n+2))} {c:Round n→Bool} {a:ℝ≥0∞}
variable {p:sphere (0:E (n+2)) 1} [Nontrivial (localCapTangent (n:=n) p)]
variable {R K B:ℝ} {F:Bool→E (n+2)→ℝ} {b:E (n+2)→ℝ} {U:Set (E (n+2))}

def localChordSphereCharge (f:E (n+2)→ℝ) : E (n+2)→ℝ :=
  (unitSphere n).indicator f

theorem localChordSphereCharge_measurable {f:E (n+2)→ℝ} (hf:ContinuousOn f (unitSphere n)) :
    Measurable (localChordSphereCharge f) := by
  classical
  exact hf.measurable_piecewise continuousOn_const (isCompact_unitSphere n).measurableSet

theorem localChordSphereCharge_eq {f:E (n+2)→ℝ} {y:E (n+2)} (hy:y∈unitSphere n) :
    localChordSphereCharge f y=f y:=indicator_of_mem hy _

theorem localChord_capPotential_conformal (η:Measure (E (n+2))) (p x:E (n+2)) (R:ℝ)
    (f:E (n+2)→ℝ) :
    localChordPotential n η (localSphereCapSet p R) (localChordSphereCharge f) x =
      ∫ y in localSphereCapSet p R,localConformalGreen n x y*f y∂η := by
  unfold localChordPotential
  apply setIntegral_congr_fun (measurableSet_localSphereCapSet p R)
  intro y hy
  change localChordSphereCharge f y*localChordValue n x y=localConformalGreen n x y*f y
  rw [localChordSphereCharge_eq hy.2,localChordValue_eq_conformal,mul_comm]

theorem LocalChordCapData.capMass (D:LocalChordCapData M c a p R K B F b U) :
    (a•surfaceMeasure M) (ball p.val R)≤ENNReal.ofReal (K*R^n) := by
  let η:=a•surfaceMeasure M
  letI : IsFiniteMeasure η:=localCancellation_finite_measure D.hypersurface D.finiteScale
  have hP : p.val∈localSphereCapSet p.val (R/4):=⟨mem_ball_self (by linarith [D.radiusPos]),mem_sphere_zero_iff_norm.mp p.property⟩
  rw [←ENNReal.ofReal_toReal (measure_lt_top η _).ne]
  apply ENNReal.ofReal_le_ofReal
  exact (measureReal_mono ball_subset_closedBall (measure_lt_top η _).ne).trans
    (D.growth _ hP R D.radiusPos (by linarith [D.radiusPos]))

theorem LocalChordCapData.representation (hn:2≤n) (D:LocalChordCapData M c a p R K B F b U)
    (x:E (n+2)) (hx:x∈localSphereCapSet p.val (R/4)) :
    let η:=a•surfaceMeasure M
    let Z:=glueSphereRegions M c F
    let S:=localSphereCapSet p.val R
    localConformalNormalizer n p.val*Z x=
      localChordPotential n η S (localChordSphereCharge b) x+
      localConformalMass n*localChordPotential n (sphereVolume n) S (localChordSphereCharge Z) x+
      rootCapRegularTerms n R p η b Z x := by
  let η:=a•surfaceMeasure M
  letI : IsFiniteMeasure η:=localCancellation_finite_measure D.hypersurface D.finiteScale
  have hAtom (y:E (n+2)) : η {y}=0:=by
    dsimp [η];rw [Measure.smul_apply,Absorption.surfaceMeasure_singleton (by omega:0<n),smul_zero]
  have h:=rootCap_regular_representation n hn D.hypersurface D.sides F D.smooth D.trace
    D.valueContinuous η (actualSurface_supported_sphere D.hypersurface a) hAtom
    (actualSurface_conformal_integrable D.hypersurface hn a D.finiteScale) U b D.chargeContinuous D.distribution
    D.radiusPos (by linarith [D.radiusSmall]) p D.capInside x hx
  dsimp only at h ⊢
  rw [localChord_capPotential_conformal,localChord_capPotential_conformal]
  exact h

/-- Volume primary plus the reflected and Poisson terms, Lipschitz in
the actual cap. The surface primary is intentionally excluded. -/
theorem localChord_capRemainder_lip (hn:2≤n) :
    ∃ C:ℝ,0<C ∧ ∀ {M:Set (E (n+2))} {c:Round n→Bool} {a:ℝ≥0∞}
      {p:sphere (0:E (n+2)) 1} [Nontrivial (localCapTangent (n:=n) p)]
      {R K B:ℝ} {F:Bool→E (n+2)→ℝ} {b:E (n+2)→ℝ} {U:Set (E (n+2))},
      LocalChordCapData M c a p R K B F b U→
      ∀x z:E (n+2),x∈localSphereCapSet p.val (R/4)→z∈localSphereCapSet p.val (R/4)→
      let η:=a•surfaceMeasure M
      let Z:=glueSphereRegions M c F
      let Q:=fun w=>localConformalNormalizer n p.val*Z w-
        localChordPotential n η (localSphereCapSet p.val R) (localChordSphereCharge b) w
      |Q x-Q z|≤C*B*(dist x z/R)*(1+K*R) := by
  obtain ⟨Cν,hCν,Hν⟩:=localChordVolume_cap_lipschitz hn
  obtain ⟨CQ,hCQ,HQ⟩:=rootCapRegularTerms_diff n hn
  let m:=localConformalMass n
  have hm:0<m:=by
    unfold m localConformalMass localConformalExponent
    have hn':(2:ℝ)≤n:=by exact_mod_cast hn
    exact mul_pos (by linarith) (by linarith)
  let C:=m*Cν+CQ
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro M c a p hT R K B F b U D x z hx hz
  dsimp only
  let η:=a•surfaceMeasure M
  letI : IsFiniteMeasure η:=localCancellation_finite_measure D.hypersurface D.finiteScale
  let Z:=glueSphereRegions M c F
  let S:=localSphereCapSet p.val R
  have hAtom (y:E (n+2)) : η {y}=0:=by
    dsimp [η];rw [Measure.smul_apply,Absorption.surfaceMeasure_singleton (by omega:0<n),smul_zero]
  have hR:=D.radiusPos
  have hR1:=D.radiusSmall
  have hK:=D.growthNonneg
  have hB:=D.boundNonneg
  have hν:=Hν p.val x z hx.2 hz.2 hR (by linarith) hx.1 hz.1 hB
    (localChordSphereCharge Z) (localChordSphereCharge_measurable D.valueContinuous)
    (fun y hy=>by rw [localChordSphereCharge_eq hy.2];exact D.valueBound y hy)
  have hQ:=HQ D.hypersurface D.sides p η (actualSurface_supported_sphere D.hypersurface a) hAtom
    (actualSurface_conformal_integrable D.hypersurface hn a D.finiteScale) b Z
    D.chargeContinuous D.valueContinuous hR hR1 hK hB D.capMass D.chargeBound D.valueBound D.rimBound x z hx hz
  have hxE:=D.representation hn x hx
  have hzE:=D.representation hn z hz
  dsimp only at hxE hzE
  let V:=localChordPotential n (sphereVolume n) S (localChordSphereCharge Z)
  let Q:=rootCapRegularTerms n R p η b Z
  have he :
      (localConformalNormalizer n p.val*Z x-localChordPotential n η S (localChordSphereCharge b) x)-
      (localConformalNormalizer n p.val*Z z-localChordPotential n η S (localChordSphereCharge b) z)=
      m*(V x-V z)+(Q x-Q z):=by dsimp [V,Q,m,S,η,Z];rw [hxE,hzE];ring
  change |(_ : ℝ)-_|≤_
  rw [he]
  have hR2:R≤1/R:=by
    apply (le_div_iff₀ hR).2
    nlinarith [mul_nonneg hR.le (show 0≤1-R by linarith)]
  calc
    _≤|m*(V x-V z)| + |Q x-Q z|:=abs_add_le _ _
    _≤m*(Cν*B*R*dist x z)+CQ*B*(dist x z/R)*(1+K*R):=by
      rw [abs_mul,abs_of_nonneg hm.le];exact add_le_add (mul_le_mul_of_nonneg_left hν hm.le) hQ
    _≤m*Cν*B*(dist x z/R)*(1+K*R)+CQ*B*(dist x z/R)*(1+K*R):=by
      apply add_le_add _ le_rfl
      calc
        _=m*Cν*B*dist x z*R:=by ring
        _≤m*Cν*B*dist x z*(1/R):=mul_le_mul_of_nonneg_left hR2 (by positivity)
        _=m*Cν*B*(dist x z/R):=by ring
        _≤_:=le_mul_of_one_le_right (by positivity) (by nlinarith [mul_nonneg hK hR.le])
    _=_:=by dsimp [C];ring

end YauGap.Sampling
