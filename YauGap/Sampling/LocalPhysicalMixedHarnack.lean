module
public import YauGap.Sampling.LocalCapMixedHarnack
public import YauGap.Rotation.ExponentialSphericalKernel

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation
open Metric Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff Topology

variable {n : ℕ}

theorem localCapTangent_nontrivial (p : sphere (0:E (n+2)) 1) :
    Nontrivial (localCapTangent (n:=n) p) := by
  obtain ⟨v,hv,hi⟩:=exists_referenceSphericalTangent n (EuclideanSpace.basisFun (Fin (n+2)) ℝ) p
  let w : localCapTangent (n:=n) p:=⟨v,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hi⟩
  refine ⟨⟨w,0,?_⟩⟩
  intro h
  have hv0 : v=0:=congrArg Subtype.val h
  rw [hv0,norm_zero] at hv
  norm_num at hv

/-- Literal local-resolvent mixed Harnack at the true density radius of
the original surface. The input and output are the same pointwise
continuous, glued smooth chamber profiles. Constants are independent
of the surface, its weight, and the physical density radius. -/
theorem localPhysical_mixed_Harnack (n : ℕ) (hn : 2≤n) :
    ∃ τ C : ℝ,0<τ∧τ≤1/16∧1≤C∧
      ∀ {M : Set (E (n+2))} {c : Round n→Bool}
      (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
      (B : Bool→E (n+2)→ℝ) (hB : ∀s,ContDiff ℝ ∞ (B s)) (hTrace : EqOn (B false) (B true) M)
      (W : E (n+2)→ℝ) (hW : ContinuousOn W (unitSphere n)) (hWm : Measurable W)
      (hZ : ContinuousOn (glueSphereRegions M c B) (unitSphere n)) (hZm : Measurable (glueSphereRegions M c B))
      (hW0 : ∀ y∈unitSphere n,0≤W y) (hZ0 : ∀ y∈unitSphere n,0≤glueSphereRegions M c B y)
      (a : ℝ≥0∞) (ha : a≠⊤) {σ d₀ : ℝ} (hσ : 0<σ) (hd₀ : 0<d₀) (hd₁ : d₀≤1)
      (p : sphere (0:E (n+2)) 1) (U : Set (E (n+2)))
      (hEq : localPositiveSourceDistribution (ENNReal.ofReal σ⁻¹ • (a•surfaceMeasure M)) U
        (glueSphereRegions M c B) (fun y=>W y-glueSphereRegions M c B y))
      (hU : closedBall p.val (τ*densityRadius (volumeSphereTraceMeasure M a) n σ d₀ p)∩unitSphere n⊆U),
      let R:=τ*densityRadius (volumeSphereTraceMeasure M a) n σ d₀ p
      let ρ:=ENNReal.ofReal σ⁻¹ • (a•surfaceMeasure M)
      let Z:=glueSphereRegions M c B
      ∀ z∈localSphereCapSet p.val (R/4),
        ENNReal.ofReal ((R^(n+1))⁻¹)*(∫⁻ y in localSphereCapSet p.val (R/4),ENNReal.ofReal (Z y) ∂sphereVolume n)+
        ENNReal.ofReal ((R^(n-1))⁻¹)*(∫⁻ y in localSphereCapSet p.val (R/4),ENNReal.ofReal (W y) ∂ρ)≤
          ENNReal.ofReal C*ENNReal.ofReal (Z z) := by
  obtain ⟨ε,l,L,hε,hl,hL,hAbs⟩:=localSphereCap_absorb n hn
  obtain ⟨C,hC,hMixed⟩:=localCapMixedHarnack_of_majorant n hn l L hl hL
  let D:=2*Real.exp ((n:ℝ)/4)*2^n*2^n*2^n
  have hD : 0<D:=by dsimp [D];positivity
  let τ:=min (1/16:ℝ) (ε/D)
  have hτ : 0<τ:=lt_min (by norm_num) (div_pos hε hD)
  have hτ16 : τ≤1/16:=min_le_left _ _
  refine ⟨τ,C,hτ,hτ16,hC,?_⟩
  intro M c hM hc B hB hTrace W hW hWm hZ hZm hW0 hZ0 a ha σ d₀ hσ hd₀ hd₁ p U hEq hU
  dsimp only
  let d:=densityRadius (volumeSphereTraceMeasure M a) n σ d₀ p
  let R:=τ*d
  let ρ:=ENNReal.ofReal σ⁻¹ • (a•surfaceMeasure M)
  let Z:=glueSphereRegions M c B
  let u:=fun y=>ENNReal.ofReal (Z y)
  let w:=fun y=>ENNReal.ofReal (W y)
  let K:=D/d
  have hd : 0<d := by
    obtain ⟨⟨b,hb,hb'⟩,_⟩:=volumeMinimal_densityRadius_basic hM (by omega : 0<n) a ha hσ hd₀ hd₁
    exact hb.trans_le (hb' p)
  have hd1 : d≤1 := (densityRadius_le_cap _ n σ d₀ p hd₀.le).trans hd₁
  have hR : 0<R:=mul_pos hτ hd
  have hR16 : 16*R≤d := by
    dsimp [R]
    nlinarith [mul_le_mul_of_nonneg_right hτ16 hd.le]
  have hR1 : R≤1/8 := by linarith
  have hSm : K*R≤ε := by
    have h := (le_div_iff₀ hD).mp (min_le_right (1/16:ℝ) (ε/D))
    dsimp [K,R]
    calc
      _=τ*D:=by field_simp [hd.ne'] <;> ring
      _≤ε:=h
  have hK : 0≤K:=div_nonneg hD.le hd.le
  have hGrow := actualSurface_density_cap_growth hM (by omega : 0<n) a ha hσ hd₀ hd₁ p hR hR16
  have hρ : ρ=(ENNReal.ofReal σ⁻¹*a)•surfaceMeasure M := by dsimp [ρ];rw [smul_smul]
  have hρC : ENNReal.ofReal σ⁻¹*a≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha
  let : IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure ρ:=⟨by
    rw [hρ]
    change (ENNReal.ofReal σ⁻¹*a)*surfaceMeasure M univ<⊤
    exact ENNReal.mul_lt_top hρC.lt_top (measure_lt_top _ _)⟩
  have hρOn : ∀ᵐ y ∂ρ,y∈unitSphere n := by rw [hρ];exact actualSurface_supported_sphere hM _
  have hρAtom (z:E (n+2)) : ρ {z}=0 := by
    rw [hρ,Measure.smul_apply,Absorption.surfaceMeasure_singleton (show 0<n by omega),smul_zero]
  have hρInt (z:E (n+2)) : Integrable (localConformalGreen n z) ρ := by
    rw [hρ];exact actualSurface_conformal_integrable hM hn _ hρC z
  let : Nontrivial (localCapTangent (n:=n) p):=localCapTangent_nontrivial p
  have hcmp := hAbs hM hc B hB hTrace W hW hWm hZ hZm hW0 hZ0 ρ hρOn hρAtom hρInt U hEq
    hR (by linarith : R≤1) p hU K hK hSm hGrow
  have hSub : localSphereCapSet p.val (R/4)⊆localSphereCapSet p.val R := fun y hy=>⟨ball_subset_ball (by linarith) hy.1,hy.2⟩
  exact hMixed hR hR1 p ρ hρAtom u w hZm.ennreal_ofReal hWm.ennreal_ofReal
    (fun z hz=>hcmp z (hSub hz))

end YauGap.Sampling
