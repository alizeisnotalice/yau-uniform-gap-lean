module
public import YauGap.Sampling.LocalSphereCapPositiveEquation
public import YauGap.Sampling.LocalPositiveCapGrowth

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation
open Filter Set MeasureTheory Metric
open scoped ENNReal InnerProductSpace ContDiff Topology

variable {n : ℕ}

noncomputable def localCapMajorant (n : ℕ) (R : ℝ) (p : sphere (0:E (n+2)) 1)
    (μ : Measure (E (n+2))) (u w : E (n+2)→ℝ≥0∞) : E (n+2)→ℝ≥0∞ :=
  localPositiveHarnackMajorant (μ.restrict (localSphereCapSet p.val R))
    ((sphereVolume n).restrict (localSphereCapSet p.val R)) (localSphereCapBoundaryMeasure n R p)
    (localSphereCapKernel n R p.val) (localSphereCapPoissonKernel n R p.val)
    (ENNReal.ofReal (localConformalMass n)) u w

/-- Under actual small upper growth on the cap-restricted charge measure,
the exact local PDE gives positive majorant comparability. No abstract
solvability or Green assumptions enter this theorem. -/
theorem localSphereCap_absorb (n : ℕ) (hn : 2≤n) :
    ∃ ε l L : ℝ,0<ε∧0<l∧0<L∧
      ∀ {M : Set (E (n+2))} {c : Round n→Bool}
      (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
      (B : Bool→E (n+2)→ℝ) (hB : ∀s,ContDiff ℝ ∞ (B s)) (hTrace : EqOn (B false) (B true) M)
      (W : E (n+2)→ℝ) (hW : ContinuousOn W (unitSphere n)) (hWm : Measurable W)
      (hZ : ContinuousOn (glueSphereRegions M c B) (unitSphere n)) (hZm : Measurable (glueSphereRegions M c B))
      (hW0 : ∀ y∈unitSphere n,0≤W y) (hZ0 : ∀ y∈unitSphere n,0≤glueSphereRegions M c B y)
      (μ : Measure (E (n+2))) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ,y∈unitSphere n)
      (hAtom : ∀ z,μ {z}=0) (hInt : ∀ z,Integrable (localConformalGreen n z) μ)
      (U : Set (E (n+2)))
      (hEq : localPositiveSourceDistribution μ U (glueSphereRegions M c B)
        (fun y=>W y-glueSphereRegions M c B y))
      {R : ℝ} (hR : 0<R) (hR1 : R≤1) (p : sphere (0:E (n+2)) 1)
      [Nontrivial (localCapTangent (n:=n) p)] (hU : closedBall p.val R∩unitSphere n⊆U)
      (K : ℝ) (hK : 0≤K) (hSmall : K*R≤ε)
      (hGrowth : ∀ z,∀ s,0<s→s≤2*R→(μ.restrict (localSphereCapSet p.val R)) (ball z s)≤ENNReal.ofReal (K*s^n)),
      ∀ x∈localSphereCapSet p.val R,
        let Z:=glueSphereRegions M c B
        let u:=fun y=>ENNReal.ofReal (Z y)
        let w:=fun y=>ENNReal.ofReal (W y)
        (1/2:ℝ≥0∞)*localCapMajorant n R p μ u w x≤ENNReal.ofReal L*u x ∧
          u x≤(ENNReal.ofReal l)⁻¹*localCapMajorant n R p μ u w x := by
  obtain ⟨l,hl,hLow⟩:=localConformalNormalizer_lower n hn
  obtain ⟨L,hL,hUp⟩:=localConformalNormalizer_upper n hn
  let C:=localCapThreeConstant n
  have hC : 0<C:=localCapThreeConstant_pos n hn
  let ε:=l/(8*C*2^n)
  refine ⟨ε,l,L,by dsimp [ε];positivity,hl,hL,?_⟩
  intro M c hM hc B hB hTrace W hW hWm hZ hZm hW0 hZ0 μ _ hμ hAtom hInt U hEq R hR hR1 p _ hU K hK hSmall hGrowth x hx
  let D:=localSphereCapSet p.val R
  let μD:=μ.restrict D
  let ν:=(sphereVolume n).restrict D
  let κ:=localSphereCapBoundaryMeasure n R p
  let : IsFiniteMeasure (sphereVolume n):=finite_sphereVolume n
  let : IsFiniteMeasure κ:=localSphereCapBoundaryMeasure_finite n R p
  let G:=localSphereCapKernel n R p.val
  let P:=localSphereCapPoissonKernel n R p.val
  let S:=fun y=>ENNReal.ofReal (localConformalNormalizer n y)
  let a:=ENNReal.ofReal (localConformalMass n)
  let u:=fun y=>ENNReal.ofReal (glueSphereRegions M c B y)
  let w:=fun y=>ENNReal.ofReal (W y)
  let J : E (n+2)→E (n+2)→ℝ≥0∞:=localInversePower ((n:ℝ)-1) R
  let b:=ENNReal.ofReal (K*2^n*2*R)
  have hp:=mem_sphere_zero_iff_norm.mp p.property
  have hμD : ∀ᵐ y ∂μD,y∈D:=ae_restrict_mem (measurableSet_localSphereCapSet p.val R)
  have hνD : ∀ᵐ y ∂ν,y∈D:=ae_restrict_mem (measurableSet_localSphereCapSet p.val R)
  have hκ:=localSphereCapBoundaryMeasure_on_boundary n p hR hR1
  have hμA (z : E (n+2)) : μD {z}=0 :=
    (Measure.restrict_le_self {z}).trans_eq (hAtom z) |>.antisymm bot_le
  have hνA' (z : E (n+2)) : sphereVolume n {z}=0 := by
    simpa [sphereVolume] using Absorption.sphereMeasure_singleton z
  have hνA (z : E (n+2)) : ν {z}=0 :=
    (Measure.restrict_le_self {z}).trans_eq (hνA' z) |>.antisymm bot_le
  have hE(y : E (n+2)) (hy:y∈D) :=
    localSphereCap_positive_equation n hn hM hc B hB hTrace W hW hZ hW0 hZ0 μ hμ hAtom hInt hνA' U hEq hR hR1 p hU y hy
  have hThreeμ:=localSphereCapKernel_threeG_ae n hn μD μD p.val hp hR hR1 hμD hμD hμA hμA
  have hThreeν:=localSphereCapKernel_threeG_ae n hn μD ν p.val hp hR hR1 hμD hνD hμA hνA
  have hThreeκ:=localSphereCapKernel_poisson_threeG_ae n hn μD κ p.val hp hR hR1 hμD hκ hμA
  have hRow (z : E (n+2)) : (∫⁻ y,J z y ∂μD)≤b :=
    localInversePower_firstOrder_bound μD n (by omega) z hK hR (hGrowth z)
  have hCol (z : E (n+2)) : (∫⁻ y,J y z ∂μD)≤b := by
    simpa only [J,localInversePower_symm ((n:ℝ)-1) R _ z] using hRow z
  have hSmall' : (ENNReal.ofReal l)⁻¹*(ENNReal.ofReal C*(b+b))≤1/2 := by
    have hB : 0≤K*2^n*2*R:=by positivity
    dsimp [b]
    rw [←ENNReal.ofReal_add hB hB,←ENNReal.ofReal_mul hC.le,←ENNReal.ofReal_inv_of_pos hl,
      ←ENNReal.ofReal_mul (inv_nonneg.mpr hl.le)]
    have h' : K*R≤l/(8*C*2^n):=hSmall
    have h'':K*R*(8*C*2^n)≤l:=(le_div_iff₀ (by positivity : 0<8*C*2^n)).mp h'
    have hReal : l⁻¹*(C*(K*2^n*2*R+K*2^n*2*R))≤1/2 := by
      rw [inv_mul_eq_div]
      apply (div_le_iff₀ hl).2
      nlinarith only [h'']
    exact (ENNReal.ofReal_le_ofReal hReal).trans_eq (by
      rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : 0<(2:ℝ))]
      norm_num)
  have hAbs := localPositiveHarnack_absorb μD ν κ G P
    (measurable_localSphereCapKernel n hn R p.val) (measurable_localSphereCapPoissonKernel n hn R p.val)
    J (measurable_localInversePower _ _) a (ENNReal.ofReal C) b u w S hZm.ennreal_ofReal hWm.ennreal_ofReal
    (ENNReal.ofReal l) (ENNReal.ofReal_pos.mpr hl).ne' ENNReal.ofReal_ne_top D hμD
    (fun y hy=>ENNReal.ofReal_le_ofReal (hLow y hy.2)) (fun y hy=>(hE y hy).1) (fun y hy=>(hE y hy).2)
    hThreeμ hThreeν hThreeκ hRow hCol hSmall' x hx
  exact ⟨hAbs.1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hUp x)) _),hAbs.2⟩

end YauGap.Sampling
