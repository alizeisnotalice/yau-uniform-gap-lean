module
public import YauGap.Sampling.LocalPhysicalTwoCapGradient
public import YauGap.Sampling.LocalPhysicalDensityCrosswalk

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation
open Metric Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace

/-- Actual final local gradient derived from three adjacent normalized
value budgets. Handles both positive and zero inner area. The bound
is dimension-only (and the declared upper density budget), with the
same physical smooth branches that produced the value estimates. -/
theorem localPhysical_gradient_from_values (n : ℕ) (hn : 2≤n) (D : ℝ) (hD : 0≤D) :
    ∃ C>0,∀ {M : Set (E (n+2))} {c : Round n→Bool}
      (hM : Hypersurface M) (hc : GlobalSides (wall M) c) (a : ℝ≥0∞) (ha : a≠⊤)
      (p : sphere (0:E (n+2)) 1) {R : ℝ} (hR : 0<R) (hR1 : R≤1)
      (B₀ B₁ B₂ : Bool→E (n+2)→ℝ)
      (hB₀ : ∀s,ContDiff ℝ ∞ (B₀ s)) (hB₁ : ∀s,ContDiff ℝ ∞ (B₁ s)) (hB₂ : ∀s,ContDiff ℝ ∞ (B₂ s))
      (hT₁ : EqOn (B₁ false) (B₁ true) M) (hT₂ : EqOn (B₂ false) (B₂ true) M)
      (hZ₀ : ContinuousOn (glueSphereRegions M c B₀) (unitSphere n))
      (hZ₁ : ContinuousOn (glueSphereRegions M c B₁) (unitSphere n))
      (hZ₂ : ContinuousOn (glueSphereRegions M c B₂) (unitSphere n))
      (U : Set (E (n+2))) (hU : closedBall p.val R∩unitSphere n⊆U)
      (hE₁ : localPositiveSourceDistribution (a•surfaceMeasure M) U (glueSphereRegions M c B₁)
        (fun y=>glueSphereRegions M c B₀ y-glueSphereRegions M c B₁ y))
      (hE₂ : localPositiveSourceDistribution (a•surfaceMeasure M) U (glueSphereRegions M c B₂)
        (fun y=>glueSphereRegions M c B₁ y-glueSphereRegions M c B₂ y))
      (V : ℝ) (hV : 0≤V),
      let δ:=(localNormalizedTrace (a•surfaceMeasure M) p.val R univ).toReal
      let q:=localNestedRadius R (n+1)
      let r:=q/2
      let S:=localSphereCapSet p.val q
      δ≤D→
      (∀ y∈S,0≤glueSphereRegions M c B₀ y∧δ^2*glueSphereRegions M c B₀ y≤V)→
      (∀ y∈S,0≤glueSphereRegions M c B₁ y∧δ*glueSphereRegions M c B₁ y≤V)→
      (∀ y∈S,0≤glueSphereRegions M c B₂ y∧glueSphereRegions M c B₂ y≤V)→
      ∀s x,x∈region M c s→x∈localSphereCapSet p.val (r/8)→
        r*‖roundGradient (B₂ s) x‖≤C*V := by
  let H:=Real.exp ((n:ℝ)/4)*16^n
  have hH : 0≤H:=by dsimp [H];positivity
  obtain ⟨C₁,hC₁,hGrad⟩:=localPhysical_two_cap_gradient n hn D H hD hH
  obtain ⟨C₂,hC₂,hGrad0⟩:=localCapWhole_gradient hn
  let C:=max (C₁*(2+D)) C₂
  refine ⟨C,hC₂.trans_le (le_max_right _ _),?_⟩
  intro M c hM hc a ha p R hR hR1 B₀ B₁ B₂ hB₀ hB₁ hB₂ hT₁ hT₂ hZ₀ hZ₁ hZ₂ U hU hE₁ hE₂ V hV
  dsimp only
  intro hδD h0 h1 h2 s x hxSide hx
  let ρ:=a•surfaceMeasure M
  let δ:=(localNormalizedTrace ρ p.val R univ).toReal
  let q:=localNestedRadius R (n+1)
  let r:=q/2
  let S:=localSphereCapSet p.val q
  let Z₀:=glueSphereRegions M c B₀
  let Z₁:=glueSphereRegions M c B₁
  let Z₂:=glueSphereRegions M c B₂
  have hδ : 0≤δ:=ENNReal.toReal_nonneg
  have hq : 0<q:=localNestedRadius_pos hR _
  have hqSmall : q≤R/16:=localNestedRadius_le hR _
  have hr : 0<r:=by dsimp [r];positivity
  have hrSmall : r≤1/8:=by dsimp [r];linarith
  have hCsub : localSphereCapSet p.val r⊆S:=fun y hy=>⟨ball_subset_ball (by dsimp [r];linarith) hy.1,hy.2⟩
  have hRimSub : localSphereCapBoundarySet p.val r⊆S := by
    intro y hy
    exact ⟨mem_ball.mpr (by rw [mem_sphere.mp hy.1];dsimp [r];linarith),hy.2⟩
  have hInside : closedBall p.val r∩unitSphere n⊆U :=
    fun y hy=>hU ⟨closedBall_subset_closedBall (by dsimp [r];linarith) hy.1,hy.2⟩
  let : Nontrivial (localCapTangent (n:=n) p):=localCapTangent_nontrivial p
  have hρ:=actualSurface_supported_sphere hM a
  let : IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure ρ:=⟨by change a*surfaceMeasure M univ<⊤;exact ENNReal.mul_lt_top ha.lt_top (measure_lt_top _ _)⟩
  by_cases hδ0 : δ=0
  · have hMass : ρ (ball p.val (R/4))=0 := by
      have he : δ=ρ.real (ball p.val (R/4))/R^(n-1):=localNormalizedTrace_real_mass ρ hρ p.val hR
      rw [hδ0] at he
      have hReal : ρ.real (ball p.val (R/4))=0 := by
        exact (div_eq_zero_iff.mp he.symm).resolve_right (pow_pos hR _).ne'
      have hν := ENNReal.ofReal_toReal (measure_ne_top ρ (ball p.val (R/4)))
      change ENNReal.ofReal (ρ.real (ball p.val (R/4)))=ρ (ball p.val (R/4)) at hν
      rwa [hReal,ENNReal.ofReal_zero,eq_comm] at hν
    let W:=localSphereCapSet p.val (R/4)
    have hWU : W⊆U:=fun y hy=>hU ⟨mem_closedBall.mpr ((mem_ball.mp hy.1).le.trans (by linarith)),hy.2⟩
    have hWzero : ρ W=0 := (measure_mono (show W⊆ball p.val (R/4) from fun y hy=>hy.1)).trans_eq hMass |>.antisymm bot_le
    have hZero:=localPositiveSourceDistribution_zero_area ρ hρ U W hWU hWzero Z₂ Z₁ hE₂
    have hZero' : localPositiveSourceDistribution ((0:ℝ≥0∞)•surfaceMeasure M) W Z₂ (fun _=>0):=by simpa only [zero_smul] using hZero
    have hE : LocalChordCapData M c 0 p r 0 V B₂ (fun _=>0) W := {
      hypersurface:=hM
      sides:=hc
      finiteScale:=by simp
      radiusPos:=hr
      radiusSmall:=hrSmall
      growthNonneg:=le_rfl
      boundNonneg:=hV
      smooth:=hB₂
      trace:=hT₂
      valueContinuous:=hZ₂
      chargeContinuous:=continuousOn_const
      distribution:=hZero'
      capInside:=fun y hy=>⟨mem_ball.mpr ((mem_closedBall.mp hy.1).trans_lt (by dsimp [r];linarith)),hy.2⟩
      growth:=by simp [MeasureTheory.measureReal_def]
      chargeBound:=fun y hy=>by simpa using hV
      valueBound:=fun y hy=>by rw [abs_of_nonneg (h2 y (hCsub hy)).1];exact (h2 y (hCsub hy)).2
      rimBound:=fun y hy=>by rw [abs_of_nonneg (h2 y (hRimSub hy)).1];exact (h2 y (hRimSub hy)).2 }
    have hG := hGrad0 hE s x hxSide hx (by simpa using hV) (by
      intro y hy hd
      have hdR : dist y x≤r := (mem_ball.mp hy.1).le.trans (by linarith)
      have hLog : 0≤Real.log (r/dist y x):=Real.log_nonneg ((one_le_div₀ hd).2 hdR)
      simp only [sub_self,abs_zero]
      positivity)
    change ‖roundGradient (B₂ s) x‖≤C₂*V*(1+0*r)/r at hG
    calc
      _≤r*(C₂*V*(1+0*r)/r):=mul_le_mul_of_nonneg_left hG hr.le
      _=C₂*V:=by field_simp [hr.ne'] <;> ring
      _≤C*V:=mul_le_mul_of_nonneg_right (le_max_right _ _) hV
  · have hδp : 0<δ:=lt_of_le_of_ne hδ (Ne.symm hδ0)
    let a':=ENNReal.ofReal δ⁻¹*a
    have ha' : a'≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha
    let K:=H/R
    have hK : 0≤K:=div_nonneg hH hR.le
    have hKR : K*r≤H := by
      dsimp [K]
      calc
        _=H*(r/R):=by ring
        _≤H*1:=mul_le_mul_of_nonneg_left ((div_le_one₀ hR).2 (by dsimp [r];linarith)) hH
        _=H:=mul_one _
    let F₁:=fun s y=>δ*B₁ s y
    let b₁:=fun y=>δ^2*Z₀ y-δ*(δ*Z₁ y)
    let b₂:=fun y=>δ*Z₁ y-δ*Z₂ y
    let B:=(2+D)*V
    have hB : 0≤B:=by dsimp [B];positivity
    have hScale : ENNReal.ofReal δ⁻¹•ρ=a'•surfaceMeasure M:=by dsimp [ρ,a'];rw [smul_smul]
    have ⟨hEq1,hEq2⟩ := localPhysical_two_charge_equations ρ U Z₀ Z₁ Z₂ δ hδp hE₁ hE₂
    rw [hScale] at hEq1 hEq2
    have hVal (y:E (n+2)) (hy:y∈localSphereCapSet p.val r) :
        |δ*Z₁ y|+|b₁ y|≤B ∧ |Z₂ y|+|b₂ y|≤B :=
      localPhysical_two_charge_bounds Z₀ Z₁ Z₂ δ D 1 V hδ hδD zero_le_one hV S
        (fun y hy=>by simpa only [one_mul] using h0 y hy)
        (fun y hy=>by simpa only [one_mul] using h1 y hy)
        (fun y hy=>by simpa only [one_mul] using h2 y hy) y (hCsub hy) |>.elim
        (fun a b=>⟨by simpa only [one_mul,mul_one,B,b₁] using a,by simpa only [one_mul,mul_one,B,b₂] using b⟩)
    have hRim₁ (y:E (n+2)) (hy:y∈localSphereCapBoundarySet p.val r) : |δ*Z₁ y|≤B := by
      have h:=h1 y (hRimSub hy)
      rw [abs_of_nonneg (mul_nonneg hδ h.1)]
      exact h.2.trans (by dsimp [B];nlinarith [mul_nonneg hD hV])
    have hRim₂ (y:E (n+2)) (hy:y∈localSphereCapBoundarySet p.val r) : |Z₂ y|≤B := by
      have h:=h2 y (hRimSub hy)
      rw [abs_of_nonneg h.1]
      exact h.2.trans (by dsimp [B];nlinarith [mul_nonneg hD hV])
    have hGrowth (y:E (n+2)) (hy:y∈localSphereCapSet p.val (r/4)) (t:ℝ) (ht:0<t) (htR:t≤2*r) :
        (a'•surfaceMeasure M).real (closedBall y t)≤K*t^n := by
      have hNear : dist y p.val≤R/8:=by have hh:=mem_ball.mp hy.1;dsimp [r] at hh;linarith
      have htS : t≤R/16:=by dsimp [r] at htR;linarith
      have h := localPhysical_density_normalized_closed_growth hM (by omega : 0<n) a ha p.val hR hR1 hδp
        y hy.2 hNear t ht htS
      rw [←hScale]
      exact h
    have E₁ : LocalChordCapData M c a' p r K B F₁ b₁ U := {
      hypersurface:=hM, sides:=hc, finiteScale:=ha', radiusPos:=hr, radiusSmall:=hrSmall
      growthNonneg:=hK, boundNonneg:=hB
      smooth:=fun s=>contDiff_const.mul (hB₁ s)
      trace:=fun y hy=>by dsimp [F₁];rw [hT₁ hy]
      valueContinuous:=by rw [glueSphereRegions_const_mul];exact continuousOn_const.mul hZ₁
      chargeContinuous:=by dsimp [b₁];exact (continuousOn_const.mul hZ₀).sub (continuousOn_const.mul (continuousOn_const.mul hZ₁))
      distribution:=by rw [glueSphereRegions_const_mul];exact hEq1
      capInside:=hInside
      growth:=hGrowth
      chargeBound:=fun y hy=>(le_add_of_nonneg_left (abs_nonneg (δ*Z₁ y))).trans (hVal y hy).1
      valueBound:=fun y hy=>by
        rw [glueSphereRegions_const_mul]
        exact (le_add_of_nonneg_right (abs_nonneg (b₁ y))).trans (hVal y hy).1
      rimBound:=fun y hy=>by rw [glueSphereRegions_const_mul];exact hRim₁ y hy }
    have E₂ : LocalChordCapData M c a' p r K B B₂ b₂ U := {
      hypersurface:=hM, sides:=hc, finiteScale:=ha', radiusPos:=hr, radiusSmall:=hrSmall
      growthNonneg:=hK, boundNonneg:=hB
      smooth:=hB₂, trace:=hT₂, valueContinuous:=hZ₂
      chargeContinuous:=by dsimp [b₂];exact (continuousOn_const.mul hZ₁).sub (continuousOn_const.mul hZ₂)
      distribution:=hEq2
      capInside:=hInside
      growth:=hGrowth
      chargeBound:=fun y hy=>(le_add_of_nonneg_left (abs_nonneg (Z₂ y))).trans (hVal y hy).2
      valueBound:=fun y hy=>(le_add_of_nonneg_right (abs_nonneg (b₂ y))).trans (hVal y hy).2
      rimBound:=hRim₂ }
    have hCharge : EqOn b₂ (fun y=>glueSphereRegions M c F₁ y-δ*glueSphereRegions M c B₂ y) (unitSphere n) := by
      intro y hy
      rw [glueSphereRegions_const_mul]
    have hFinal:=hGrad E₁ E₂ hKR δ hδ hδD hCharge s x hxSide hx
    exact hFinal.trans ((show C₁*B=(C₁*(2+D))*V by dsimp [B];ring).le.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hV))

end YauGap.Sampling
