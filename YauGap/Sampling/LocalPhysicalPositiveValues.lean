module
public import YauGap.Sampling.LocalPositiveNestedValuesAll

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation
open Metric Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology

/-- Original local resolvent value estimates, including two earlier
powers, on the same actual pointwise positive chamber sequence.
The physical cap radius is 4 times the R in the manuscript's proof,
so its δ differs by the fixed dimensional factor 4^(n−1). -/
theorem localPhysical_positive_values_uniform (n : ℕ) (hn : 2≤n) :
    ∃ τ : ℝ,0<τ∧τ≤1/16∧∀ m : ℕ,n+4≤m→∃ A : ℝ,0<A∧
    ∀ {M : Set (E (n+2))} {c : Round n→Bool}
      (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
      (B : ℕ→Bool→E (n+2)→ℝ) (hB : ∀j s,ContDiff ℝ ∞ (B j s)) (hTrace : ∀j,EqOn (B j false) (B j true) M)
      (hZ : ∀ j,ContinuousOn (glueSphereRegions M c (B j)) (unitSphere n))
      (hZm : ∀ j,Measurable (glueSphereRegions M c (B j)))
      (hZ0 : ∀ j y,y∈unitSphere n→0≤glueSphereRegions M c (B j) y)
      (a : ℝ≥0∞) (ha : a≠⊤) {σ d₀ : ℝ} (hσ : 0<σ) (hd₀ : 0<d₀) (hd₁ : d₀≤1)
      (p : sphere (0:E (n+2)) 1) (U : Set (E (n+2)))
      (hEq : ∀j,localPositiveSourceDistribution (ENNReal.ofReal σ⁻¹ • (a•surfaceMeasure M)) U
        (glueSphereRegions M c (B (j+1))) (fun y=>glueSphereRegions M c (B j) y-glueSphereRegions M c (B (j+1)) y))
      (hU : closedBall p.val (τ*densityRadius (volumeSphereTraceMeasure M a) n σ d₀ p)∩unitSphere n⊆U),
      let R:=τ*densityRadius (volumeSphereTraceMeasure M a) n σ d₀ p
      let ρ:=ENNReal.ofReal σ⁻¹ • (a•surfaceMeasure M)
      let δ:=(localNormalizedTrace ρ p.val R univ).toReal
      let Z:=fun j=>glueSphereRegions M c (B j)
      ∀ k,n+1≤k→k≤m→∀ z∈localSphereCapSet p.val (localNestedRadius R (n+1)),
        δ^(m-k)*Z k z≤A*Z m p.val := by
  obtain ⟨τ,C,hτ,hτ16,hC,hH⟩:=localPhysical_mixed_Harnack n hn
  obtain ⟨D,hD,hNest⟩:=localPositive_nested_values_all n hn
  refine ⟨τ,hτ,hτ16,?_⟩
  intro m hm
  let A:=(1+D.toReal)*C^m
  have hC0 : 0<C:=zero_lt_one.trans_le hC
  have hA : 0<A:=by dsimp [A];positivity
  refine ⟨A,hA,?_⟩
  intro M c hM hc B hB hTrace hZ hZm hZ0 a ha σ d₀ hσ hd₀ hd₁ p U hEq hU
  dsimp only
  let d:=densityRadius (volumeSphereTraceMeasure M a) n σ d₀ p
  let R:=τ*d
  let ρ:=ENNReal.ofReal σ⁻¹ • (a•surfaceMeasure M)
  let δ:=localNormalizedTrace ρ p.val R univ
  let Z:=fun j=>glueSphereRegions M c (B j)
  let F:=fun j y=>ENNReal.ofReal (Z j y)
  let C':=ENNReal.ofReal C
  let c':=ENNReal.ofReal σ⁻¹*a
  have hρ : ρ=c'•surfaceMeasure M:=by dsimp [ρ,c'];rw [smul_smul]
  have hc' : c'≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha
  let : IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure ρ:=⟨by
    rw [hρ]
    change c'*surfaceMeasure M univ<⊤
    exact ENNReal.mul_lt_top hc'.lt_top (measure_lt_top _ _)⟩
  have hd : 0<d := by
    obtain ⟨⟨b,hb,hb'⟩,_⟩:=volumeMinimal_densityRadius_basic hM (by omega : 0<n) a ha hσ hd₀ hd₁
    exact hb.trans_le (hb' p)
  have hd1 : d≤1 := (densityRadius_le_cap _ n σ d₀ p hd₀.le).trans hd₁
  have hR : 0<R:=mul_pos hτ hd
  have hR1 : R≤1:=(mul_le_mul_of_nonneg_left hd1 hτ.le).trans (by linarith)
  have hp:=mem_sphere_zero_iff_norm.mp p.property
  have hH' (j:ℕ) (hj:1≤j) (_ : j≤m) (z:E (n+2)) (hz:z∈localSphereCapSet p.val (R/4)) :
      (∫⁻ y,F j y ∂localNormalizedVolume p.val R)+(∫⁻ y,F (j-1) y ∂localNormalizedTrace ρ p.val R)≤C'*F j z := by
    have he : j-1+1=j:=by omega
    have hE:=hEq (j-1)
    rw [he] at hE
    have h:=hH hM hc (B j) (hB j) (hTrace j) (Z (j-1)) (hZ _) (hZm _) (hZ j) (hZm j) (hZ0 _) (hZ0 j)
      a ha hσ hd₀ hd₁ p U hE hU z hz
    simpa only [localNormalizedVolume_integral,localNormalizedTrace_integral,F,C',Z,ρ,R,d] using h
  let J:=C'^m*F m p.val
  have hJ : J≠⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hC' : 1≤C' := by
    change 1≤ENNReal.ofReal C
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hC
  obtain ⟨hIt,hIv⟩:=localPhysical_backward_budget ρ p.val R hp hR m (by omega) C' hC' ENNReal.ofReal_ne_top F
    (fun j=>(hZm j).ennreal_ofReal) hH'
  have hEq' : ∀j,localPositiveSourceDistribution (c'•surfaceMeasure M) U (Z (j+1)) (fun y=>Z j y-Z (j+1) y) := by
    intro j;rw [←hρ];exact hEq j
  have hT : ∀ k,n+1≤k→k≤m→∀ z∈localSphereCapSet p.val (localNestedRadius R (n+1)),
      δ^(m-k)*F k z≤D*J := by
    have h := hNest hM c' hc' p.val hR hR1 m (by omega) Z hZ hZm hZ0 U hU hEq' J hJ
    rw [hρ] at hIt hIv
    have hv := h hIt hIv
    intro k hk hkm z hz
    change (localNormalizedTrace ρ p.val R univ)^(m-k)*ENNReal.ofReal (Z k z)≤D*J
    rw [hρ]
    exact hv k hk hkm z hz
  have hδ : δ≠⊤ := by
    change localNormalizedTrace ρ p.val R univ≠⊤
    rw [localNormalizedTrace,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  intro k hk hkm z hz
  have h := hT k hk hkm z hz
  have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hD hJ) h
  have hPow : 0≤δ.toReal^(m-k):=by positivity
  change δ.toReal^(m-k)*Z k z≤A*Z m p.val
  have hZz:=hZ0 k z hz.2
  have hZp:=hZ0 m p.val hp
  change (δ^(m-k)*ENNReal.ofReal (Z k z)).toReal≤(D*(C'^m*ENNReal.ofReal (Z m p.val))).toReal at hReal
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hZz,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hC0.le,
    ENNReal.toReal_ofReal hZp] at hReal
  refine hReal.trans ?_
  dsimp [A]
  have hDn : 0≤D.toReal:=ENNReal.toReal_nonneg
  nlinarith [mul_nonneg (pow_nonneg hC0.le m) hZp]

/-- The fixed-length specialization of the common-radius theorem. -/
theorem localPhysical_positive_values (n m : ℕ) (hn : 2≤n) (hm : n+4≤m) :
    ∃ τ A : ℝ,0<τ∧τ≤1/16∧0<A∧
    ∀ {M : Set (E (n+2))} {c : Round n→Bool}
      (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
      (B : ℕ→Bool→E (n+2)→ℝ) (hB : ∀j s,ContDiff ℝ ∞ (B j s)) (hTrace : ∀j,EqOn (B j false) (B j true) M)
      (hZ : ∀ j,ContinuousOn (glueSphereRegions M c (B j)) (unitSphere n))
      (hZm : ∀ j,Measurable (glueSphereRegions M c (B j)))
      (hZ0 : ∀ j y,y∈unitSphere n→0≤glueSphereRegions M c (B j) y)
      (a : ℝ≥0∞) (ha : a≠⊤) {σ d₀ : ℝ} (hσ : 0<σ) (hd₀ : 0<d₀) (hd₁ : d₀≤1)
      (p : sphere (0:E (n+2)) 1) (U : Set (E (n+2)))
      (hEq : ∀j,localPositiveSourceDistribution (ENNReal.ofReal σ⁻¹ • (a•surfaceMeasure M)) U
        (glueSphereRegions M c (B (j+1))) (fun y=>glueSphereRegions M c (B j) y-glueSphereRegions M c (B (j+1)) y))
      (hU : closedBall p.val (τ*densityRadius (volumeSphereTraceMeasure M a) n σ d₀ p)∩unitSphere n⊆U),
      let R:=τ*densityRadius (volumeSphereTraceMeasure M a) n σ d₀ p
      let ρ:=ENNReal.ofReal σ⁻¹ • (a•surfaceMeasure M)
      let δ:=(localNormalizedTrace ρ p.val R univ).toReal
      let Z:=fun j=>glueSphereRegions M c (B j)
      ∀ k,n+1≤k→k≤m→∀ z∈localSphereCapSet p.val (localNestedRadius R (n+1)),
        δ^(m-k)*Z k z≤A*Z m p.val := by
  obtain ⟨τ,hτ,hτ16,h⟩:=localPhysical_positive_values_uniform n hn
  obtain ⟨A,hA,hMain⟩:=h m hm
  exact ⟨τ,A,hτ,hτ16,hA,hMain⟩

end YauGap.Sampling
