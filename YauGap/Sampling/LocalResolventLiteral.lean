module
public import YauGap.Sampling.LocalPhysicalGradientClosure

@[expose] public section
namespace YauGap.Sampling
set_option maxHeartbeats 2000000
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation
open Metric Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology

/-- Literal V5 Lemma 4.2, on the proof-valid common-trace actual smooth
positive chamber sequence. One dimensional radius constant works
for every m≥n+4, including finite compensated powers. The coefficient
δ is the original inner open-ball area ratio. Both one-sided gradients,
including their own closure limits, and the improved area bound refer
to this same surface and this same sequence. -/
theorem localResolvent_literal (n : ℕ) (hn : 2≤n) :
    ∃ c₀ c₁ : ℝ,0<c₀∧0<c₁∧c₁≤c₀/2∧
      ∀ m : ℕ,n+4≤m→∃ C>0,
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
      (hU : closedBall p.val (4*c₀*densityRadius (volumeSphereTraceMeasure M a) n σ d₀ p)∩unitSphere n⊆U),
      let d:=densityRadius (volumeSphereTraceMeasure M a) n σ d₀ p
      let R:=c₀*d
      let δ:=localOriginalDensity a M σ p.val R
      let Z:=fun j=>glueSphereRegions M c (B j)
      0≤δ∧δ≤C∧
        (∀ x∈localSphereCapSet p.val (c₁*d),
          Z m x+δ*Z (m-1) x≤C*Z m p.val ∧
          ∀ s,x∈closure (region M c s)→Z m x+d*‖roundGradient (B m s) x‖+δ*Z (m-1) x≤C*Z m p.val)∧
        (∀ y∈localSphereCapSet p.val (c₁*d),∀ t : ℝ, 0 < t → t ≤ c₁*d →
          (a•surfaceMeasure M).real (ball y t)≤C*δ*(σ/d)*t^n) := by
  obtain ⟨τ,hτ,hτ16,hValues⟩:=localPhysical_positive_values_uniform n hn
  let D:=2*Real.exp ((n:ℝ)/4)*2^n*2^n
  have hD : 0≤D:=by dsimp [D];positivity
  obtain ⟨G,hG,hGradient⟩:=localPhysical_gradient_from_values n hn D hD
  let c₀:=τ/4
  let c₁:=τ/(256*2^(n+1))
  have hc₀ : 0<c₀:=by dsimp [c₀];positivity
  have hc₁ : 0<c₁:=by dsimp [c₁];positivity
  have hPow : (1:ℝ)≤2^(n+1):=one_le_pow₀ (by norm_num)
  have hc₁small : c₁≤τ/8 := by
    dsimp [c₁]
    exact div_le_div_of_nonneg_left hτ.le (by norm_num) (by nlinarith)
  have hc₁half : c₁≤c₀/2 := by simpa only [c₀,show τ/4/2=τ/8 by ring] using hc₁small
  refine ⟨c₀,c₁,hc₀,hc₁,hc₁half,?_⟩
  intro m hm
  obtain ⟨A,hA,hValue⟩:=hValues m hm
  let L:=32*2^(n+1)/τ
  have hL : 0<L:=by dsimp [L];positivity
  let P:=(4:ℝ)^(n-1)
  have hP : 0≤P:=by dsimp [P];positivity
  let AreaC:=4*Real.exp ((n:ℝ)/4)*2^n/τ
  have hAreaC : 0≤AreaC:=by dsimp [AreaC];positivity
  let C:=1+P*D+(1+P+L*G)*A+AreaC
  have hC : 0<C:=by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro M c hM hc B hB hTrace hZ hZm hZ0 a ha σ d₀ hσ hd₀ hd₁ p U hEq hU
  dsimp only
  let d:=densityRadius (volumeSphereTraceMeasure M a) n σ d₀ p
  let R:=τ*d
  let ρ:=ENNReal.ofReal σ⁻¹ • (a•surfaceMeasure M)
  let δ:=(localNormalizedTrace ρ p.val R univ).toReal
  let δ₀:=localOriginalDensity a M σ p.val (c₀*d)
  let Z:=fun j=>glueSphereRegions M c (B j)
  let q:=localNestedRadius R (n+1)
  let r:=q/2
  have hd : 0<d := by
    obtain ⟨⟨b,hb,hb'⟩,_⟩:=volumeMinimal_densityRadius_basic hM (by omega : 0<n) a ha hσ hd₀ hd₁
    exact hb.trans_le (hb' p)
  have hd1 : d≤1 := (densityRadius_le_cap _ n σ d₀ p hd₀.le).trans hd₁
  have hR : 0<R:=mul_pos hτ hd
  have hRsmall : 16*R≤d:=by dsimp [R];nlinarith [mul_le_mul_of_nonneg_right hτ16 hd.le]
  have hR1 : R≤1:=by linarith
  have hr : 0<r:=div_pos (localNestedRadius_pos hR (n+1)) (by norm_num)
  have hInner : c₀*d=R/4 := by dsimp [c₀,R];ring
  have hR_eq : 4*c₀*d=R := by dsimp [c₀,R];ring
  have hU' : closedBall p.val R∩unitSphere n⊆U:=by rwa [←hR_eq]
  have hRadius : c₁*d=r/8 := by
    dsimp [c₁,r,q,localNestedRadius,R]
    ring
  have hLr : d=L*r := by
    dsimp [L,r,q,localNestedRadius,R]
    field_simp [hτ.ne'] <;> ring
  have hδ : 0≤δ:=ENNReal.toReal_nonneg
  have hδD : δ≤D := localPhysical_density_normalizer_upper hM (by omega) a ha hσ hd₀ hd₁ p hR hRsmall
  have hδ₀ : δ₀=P*δ := by
    change localOriginalDensity a M σ p.val (c₀*d)=_
    rw [hInner]
    exact localOriginalDensity_eq_cap hM a hσ hR p.val
  have hδNon : 0≤δ₀ := by rw [hδ₀];exact mul_nonneg hP hδ
  have hδBound : δ₀≤C := (hδ₀.le.trans (mul_le_mul_of_nonneg_left hδD hP)).trans (by dsimp [C];nlinarith [mul_nonneg (show 0≤1+P+L*G by positivity) hA.le])
  have hZp : 0≤Z m p.val := hZ0 m p.val (mem_sphere_zero_iff_norm.mp p.property)
  have hVals := hValue hM hc B hB hTrace hZ hZm hZ0 a ha hσ hd₀ hd₁ p U hEq hU'
  have h0 (y:E (n+2)) (hy:y∈localSphereCapSet p.val q) : 0≤Z (m-2) y∧δ^2*Z (m-2) y≤A*Z m p.val := by
    have h:=hVals (m-2) (by omega) (by omega) y hy
    change δ^(m-(m-2))*Z (m-2) y≤_ at h
    rw [show m-(m-2)=2 by omega] at h
    exact ⟨hZ0 _ _ hy.2,h⟩
  have h1 (y:E (n+2)) (hy:y∈localSphereCapSet p.val q) : 0≤Z (m-1) y∧δ*Z (m-1) y≤A*Z m p.val := by
    have h:=hVals (m-1) (by omega) (by omega) y hy
    change δ^(m-(m-1))*Z (m-1) y≤_ at h
    rw [show m-(m-1)=1 by omega,pow_one] at h
    exact ⟨hZ0 _ _ hy.2,h⟩
  have h2 (y:E (n+2)) (hy:y∈localSphereCapSet p.val q) : 0≤Z m y∧Z m y≤A*Z m p.val := by
    have h:=hVals m (by omega) le_rfl y hy
    change δ^(m-m)*Z m y≤_ at h
    rw [Nat.sub_self,pow_zero,one_mul] at h
    exact ⟨hZ0 _ _ hy.2,h⟩
  let a':=ENNReal.ofReal σ⁻¹*a
  have ha' : a'≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha
  have hρ : ρ=a'•surfaceMeasure M:=by dsimp [ρ,a'];rw [smul_smul]
  have hE1:=hEq (m-2)
  have hE2:=hEq (m-1)
  rw [show m-2+1=m-1 by omega] at hE1
  rw [show m-1+1=m by omega] at hE2
  change localPositiveSourceDistribution ρ U (Z (m-1)) (fun y=>Z (m-2) y-Z (m-1) y) at hE1
  change localPositiveSourceDistribution ρ U (Z m) (fun y=>Z (m-1) y-Z m y) at hE2
  rw [hρ] at hE1 hE2
  have hGrad' : ∀ (s:Bool) (x:E (n+2)), x ∈ region M c s → x ∈ localSphereCapSet p.val (r/8) → r * ‖roundGradient (B m s) x‖ ≤ G * (A*Z m p.val) := by
    have h:=hGradient hM hc a' ha' p hR hR1 (B (m-2)) (B (m-1)) (B m)
      (hB _) (hB _) (hB _) (hTrace _) (hTrace _) (hZ _) (hZ _) (hZ _) U hU' hE1 hE2
      (A*Z m p.val) (mul_nonneg hA.le hZp)
    have hδ':(localNormalizedTrace (a'•surfaceMeasure M) p.val R univ).toReal=δ := by rw [←hρ]
    dsimp only at h
    rw [hδ'] at h
    exact h hδD h0 h1 h2
  refine ⟨hδNon,hδBound,?_,?_⟩
  · intro x hx
    have hxR : x∈localSphereCapSet p.val (r/8):=by rwa [←hRadius]
    have hxQ : x∈localSphereCapSet p.val q :=
      ⟨ball_subset_ball (by dsimp [r];linarith [localNestedRadius_pos hR (n+1)]) hxR.1,hxR.2⟩
    have h₁ : δ₀*Z (m-1) x≤P*(A*Z m p.val) := by rw [hδ₀,mul_assoc];exact mul_le_mul_of_nonneg_left (h1 x hxQ).2 hP
    have h₂ := (h2 x hxQ).2
    constructor
    · nlinarith [mul_nonneg (show 0≤C-(1+P)*A by dsimp [C];nlinarith [mul_nonneg (mul_nonneg hL.le hG.le) hA.le]) hZp]
    · intro s hSide
      have hGx := localPhysical_gradient_closure (B m) (hB m) p.val (r/8) r (G*(A*Z m p.val)) s
        (fun y hy hyB=>hGrad' s y hy hyB) x hSide hxR
      have hGd : d*‖roundGradient (B m s) x‖≤L*G*(A*Z m p.val) := by
        rw [hLr,mul_assoc]
        exact (mul_le_mul_of_nonneg_left hGx hL.le).trans_eq (by ring)
      nlinarith [mul_nonneg (show 0≤C-(1+P+L*G)*A by dsimp [C];nlinarith [mul_nonneg hP hD]) hZp]
  · intro y hy t ht htSmall
    have hNear : dist y p.val≤τ*d/8 := (mem_ball.mp hy.1).le.trans (by nlinarith [mul_le_mul_of_nonneg_right hc₁small hd.le])
    have htR : t≤τ*d/8 := htSmall.trans (by nlinarith [mul_le_mul_of_nonneg_right hc₁small hd.le])
    have h := localPhysical_improved_area hM (by omega : 0<n) a ha hσ hτ hd (by dsimp [R] at hR1;linarith)
      p.val y hy.2 hNear ht htR
    rw [←hInner] at h
    have hEc : AreaC≤C := by dsimp [C];nlinarith [mul_nonneg hP hD,mul_nonneg (show 0≤1+P+L*G by positivity) hA.le]
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEc hδNon)
      (div_nonneg hσ.le hd.le)) (pow_nonneg ht.le _))

end YauGap.Sampling
