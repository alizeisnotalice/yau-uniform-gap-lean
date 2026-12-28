module

public import YauGap.Sampling.RootLocalGreenRemainderBounds

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Rotation YauGap.Separation
open Metric Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace ContDiff Topology

variable {n : ℕ}

noncomputable def rootCapRegularTerms (n : ℕ) (R : ℝ) (p : sphere (0:E (n+2)) 1)
    [Nontrivial (localCapTangent (n:=n) p)]
    (μ : Measure (E (n+2))) (b Z : E (n+2)→ℝ) (x : E (n+2)) : ℝ :=
  let D:=localSphereCapSet p.val R
  let Q:=fun y=>rootCapCorrectionSquare R p.val x y^(-localConformalExponent n)
  (∫ y,localSphereCapPoisson n R p.val x y*Z y ∂localSphereCapBoundaryMeasure n R p)-
    ((∫ y in D,Q y*b y ∂μ)+localConformalMass n*(∫ y in D,Q y*Z y ∂sphereVolume n))

theorem rootCap_regular_representation (n : ℕ) (hn : 2≤n)
    {M : Set (E (n+2))} {c : Round n→Bool}
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    (B : Bool→E (n+2)→ℝ) (hB : ∀s,ContDiff ℝ ∞ (B s)) (hTrace : EqOn (B false) (B true) M)
    (hZ : ContinuousOn (glueSphereRegions M c B) (unitSphere n))
    (μ : Measure (E (n+2))) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ,y∈unitSphere n)
    (hAtom : ∀ z,μ {z}=0) (hInt : ∀ z,Integrable (localConformalGreen n z) μ)
    (U : Set (E (n+2))) (b : E (n+2)→ℝ) (hb : ContinuousOn b (unitSphere n))
    (hEq : localPositiveSourceDistribution μ U (glueSphereRegions M c B) b)
    {R : ℝ} (hR : 0<R) (hR1 : R≤1) (p : sphere (0 : E (n+2)) 1) [Nontrivial (localCapTangent (n:=n) p)]
    (hU : closedBall p.val R∩unitSphere n⊆U)
    (x : E (n+2)) (hx : x∈localSphereCapSet p.val (R/4)) :
    let Z:=glueSphereRegions M c B
    let D:=localSphereCapSet p.val R
    localConformalNormalizer n p.val*Z x=
      (∫ y in D,localConformalGreen n x y*b y ∂μ)+localConformalMass n*
        (∫ y in D,localConformalGreen n x y*Z y ∂sphereVolume n)+
      rootCapRegularTerms n R p μ b Z x := by
  have h:=rootCap_signed_representation_split n hn hM hc B hB hTrace hZ μ hμ hAtom hInt U b hb hEq hR hR1 p hU x hx.2 hx.1
  dsimp only [rootCapRegularTerms] at h ⊢
  linarith

theorem rootCap_rpow_cancel (n : ℕ) {R : ℝ} (hR : 0<R) :
    R^(-((n:ℝ)-1)-1)*R^n=1 ∧ R^(-((n:ℝ)-1)-1)*R^(n+1)=R := by
  constructor
  · rw [←Real.rpow_natCast,←Real.rpow_add hR,show -((n:ℝ)-1)-1+(n:ℝ)=0 by ring,Real.rpow_zero]
  · rw [←Real.rpow_natCast,←Real.rpow_add hR]
    push_cast
    rw [show -((n:ℝ)-1)-1+((n:ℝ)+1)=1 by ring,Real.rpow_one]

/-- The regular terms of the literal signed cap representation have
a uniform Lipschitz bound with the original local density factor.
No derivative of the unknown solution is used in this estimate. -/
theorem rootCapRegularTerms_diff (n : ℕ) (hn : 2≤n) :
    ∃ C>0,∀ {M : Set (E (n+2))} {c : Round n→Bool}
      (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
      (p : sphere (0:E (n+2)) 1) [Nontrivial (localCapTangent (n:=n) p)]
      (μ : Measure (E (n+2))) [IsFiniteMeasure μ]
      (hμ : ∀ᵐ y ∂μ,y∈unitSphere n) (hAtom : ∀ z,μ {z}=0)
      (hInt : ∀ x,Integrable (localConformalGreen n x) μ)
      (b Z : E (n+2)→ℝ) (hb : ContinuousOn b (unitSphere n)) (hZ : ContinuousOn Z (unitSphere n))
      {R K B : ℝ},0<R→R≤1/8→0≤K→0≤B→
      μ (ball p.val R)≤ENNReal.ofReal (K*R^n)→
      (∀ y∈localSphereCapSet p.val R,|b y|≤B)→
      (∀ y∈localSphereCapSet p.val R,|Z y|≤B)→
      (∀ y∈localSphereCapBoundarySet p.val R,|Z y|≤B)→
      ∀ x z:E (n+2),x∈localSphereCapSet p.val (R/4)→z∈localSphereCapSet p.val (R/4)→
      |rootCapRegularTerms n R p μ b Z x-rootCapRegularTerms n R p μ b Z z|≤
        C*B*(dist x z/R)*(1+K*R) := by
  obtain ⟨V,hV,hGrowth⟩:=localConformal_sphere_growth n
  obtain ⟨L,hL,hNorm⟩:=localConformalNormalizer_upper n hn
  let a:=(n:ℝ)-1
  let A:=2*a*16^(a/2+1)
  let P:=4*(a+2)*3^(a+2)+1
  let m:=localConformalMass n
  have ha : 0<a:=by dsimp [a];exact sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have hA : 0<A:=by dsimp [A];positivity
  have hP : 0<P:=by dsimp [P];positivity
  have hm : 0<m:=by unfold m localConformalMass localConformalExponent;change 0<(a/2)*(a/2+1);positivity
  let C:=A+m*A*V+P*L
  have hC : 0<C:=by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro M c hM hc p hT μ hμfin hμ hAtom hInt b Z hb hZ R K B hR hR1 hK hB hμGrowth hbB hZB hZrim x z hx hz
  let ν:=sphereVolume n
  let : IsFiniteMeasure ν:=finite_sphereVolume n
  let D:=localSphereCapSet p.val R
  let d:=dist x z
  let κ:=localSphereCapBoundaryMeasure n R p
  let Qx:=fun y=>rootCapCorrectionSquare R p.val x y^(-localConformalExponent n)
  let Qz:=fun y=>rootCapCorrectionSquare R p.val z y^(-localConformalExponent n)
  have hR' : R≤1:=by linarith
  have hp:=mem_sphere_zero_iff_norm.mp p.property
  have hν : ∀ᵐ y ∂ν,y∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hνAtom (y:E (n+2)) : ν {y}=0:=by simpa [ν,sphereVolume] using Absorption.sphereMeasure_singleton y
  have hμD : μ.real D≤K*R^n := by
    have h:=ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono (show D⊆ball p.val R from inter_subset_left)).trans hμGrowth)
    simpa only [measureReal_def,ENNReal.toReal_ofReal (by positivity : 0≤K*R^n)] using h
  have hνD : ν.real D≤V*R^(n+1) := by
    have h:=ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono (show D⊆ball p.val R from inter_subset_left)).trans (hGrowth p.val R hR (by linarith)))
    simpa only [measureReal_def,ENNReal.toReal_ofReal (by positivity : 0≤V*R^(n+1))] using h
  have hQμ:=rootCapCorrection_integral_diff n hn μ hμ hAtom hInt p.val x z hp hx.2 hz.2 hR hR' hB hx.1 hz.1 b hb hbB
  have hQν:=rootCapCorrection_integral_diff n hn ν hν hνAtom (localConformal_sphere_integrable n hn)
    p.val x z hp hx.2 hz.2 hR hR' hB hx.1 hz.1 Z hZ hZB
  have hPdiff:=rootCapPoisson_integral_diff n hn p hR hR' hB x z hx hz Z hZ hZrim
  have hz' : z∈localSphereCapSet p.val R:=⟨ball_subset_ball (by linarith) hz.1,hz.2⟩
  have hPmass:=rootCapPoisson_mass_le n hn hM hc hR hR' p z hz'
  have hPN : (∫ y,localSphereCapPoisson n R p.val z y ∂κ)≤L:=hPmass.trans (hNorm z)
  have hPow:=rootCap_rpow_cancel n hR
  have hd : 0≤d:=dist_nonneg
  have hRinv : R≤1/R:=by
    apply (le_div_iff₀ hR).2
    nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hR')]
  have hμ' : |(∫ y in D,Qx y*b y ∂μ)-(∫ y in D,Qz y*b y ∂μ)|≤A*B*d*K := by
    calc
      _≤A*R^(-a-1)*B*d*μ.real D:=hQμ
      _≤A*R^(-a-1)*B*d*(K*R^n):=mul_le_mul_of_nonneg_left hμD (by positivity)
      _=A*B*d*K*(R^(-a-1)*R^n):=by ring
      _=_:=by rw [show R^(-a-1)*R^n=1 from hPow.1,mul_one]
  have hν' : |(∫ y in D,Qx y*Z y ∂ν)-(∫ y in D,Qz y*Z y ∂ν)|≤A*B*d*V/R := by
    calc
      _≤A*R^(-a-1)*B*d*ν.real D:=hQν
      _≤A*R^(-a-1)*B*d*(V*R^(n+1)):=mul_le_mul_of_nonneg_left hνD (by positivity)
      _=A*B*d*V*(R^(-a-1)*R^(n+1)):=by ring
      _=A*B*d*V*R:=by rw [show R^(-a-1)*R^(n+1)=R from hPow.2]
      _≤A*B*d*V*(1/R):=mul_le_mul_of_nonneg_left hRinv (by positivity)
      _=_:=by ring
  have hP' : |(∫ y,localSphereCapPoisson n R p.val x y*Z y ∂κ)-(∫ y,localSphereCapPoisson n R p.val z y*Z y ∂κ)|≤P*(d/R)*B*L:=
    hPdiff.trans (mul_le_mul_of_nonneg_left hPN (by positivity))
  let Iμ:=fun x=>∫ y in D,rootCapCorrectionSquare R p.val x y^(-localConformalExponent n)*b y ∂μ
  let Iν:=fun x=>∫ y in D,rootCapCorrectionSquare R p.val x y^(-localConformalExponent n)*Z y ∂ν
  let Iκ:=fun x=>∫ y,localSphereCapPoisson n R p.val x y*Z y ∂κ
  have hEq : rootCapRegularTerms n R p μ b Z x-rootCapRegularTerms n R p μ b Z z=
      (Iκ x-Iκ z)-((Iμ x-Iμ z)+m*(Iν x-Iν z)) := by
    unfold rootCapRegularTerms Iμ Iν Iκ;dsimp [κ,D,ν,m];ring
  rw [hEq]
  calc
    _≤|Iκ x-Iκ z|+|((Iμ x-Iμ z)+m*(Iν x-Iν z))|:=abs_sub _ _
    _≤|Iκ x-Iκ z|+(|Iμ x-Iμ z|+|m*(Iν x-Iν z)|):=add_le_add_right (abs_add_le _ _) _
    _≤P*(d/R)*B*L+(A*B*d*K+m*(A*B*d*V/R)):=by
      rw [abs_mul,abs_of_nonneg hm.le]
      exact add_le_add hP' (add_le_add hμ' (mul_le_mul_of_nonneg_left hν' hm.le))
    _=B*(d/R)*(P*L+m*A*V+A*(K*R)):=by field_simp [hR.ne'] <;> ring
    _≤B*(d/R)*(C*(1+K*R)):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [C]
      nlinarith [mul_nonneg (by positivity : 0≤m*A*V+P*L) (mul_nonneg hK hR.le),hA.le]
    _=_:=by ring

end YauGap.Sampling
