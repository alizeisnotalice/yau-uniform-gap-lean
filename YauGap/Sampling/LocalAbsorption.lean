module

public import YauGap.Sampling.LocalAbsorptionContraction
public import YauGap.Sampling.LocalAbsorptionCriticalMass

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ} {M : Set (E (n+2))}

/-- Literal local absorption lemma for the actual continuous
representative (the representative fixed by the original proof).
Constants depend only on n, γ₀, δ. The radius is the true capped
density radius of the actual trace measure. No bound on sheet
multiplicity or geometry of the fixed surface is assumed. -/
theorem localAbsorption_continuous (n : ℕ) (hn : 2≤n) {γ₀ δ : ℝ}
    (hγ₀ : 0<γ₀) (hδ : 0<δ) :
    ∃ M₀ ε₀ : ℝ,0<M₀ ∧ 0<ε₀ ∧
      ∀ {M : Set (E (n+2))} (hM : Hypersurface M) (c : ℝ≥0∞) (hc : c≠⊤)
      {σ d₀ : ℝ} (hσ : 0<σ) (hd₀ : 0<d₀) (hd₁ : d₀≤1)
      (x : sphere (0 : E (n+2)) 1),
      let d:=densityRadius (volumeSphereTraceMeasure M c) n σ d₀ x
      d<d₀ → d≤ε₀ →
      ∀ (Z : E (n+2)→ℝ) (hZm : Measurable Z) (hZ : ContinuousOn Z (unitSphere n)),
      (∀ y∈unitSphere n,0≤Z y ∧ Z y≤1) →
      localAbsorptionDistribution (c•surfaceMeasure M) (γ₀/σ) (ball x.val (M₀*d)) Z →
      Z x.val<δ := by
  let a:=(Real.exp ((n:ℝ)/4)*2^n)⁻¹
  have ha : 0<a := by dsimp [a];positivity
  obtain ⟨L,θ,hL,hθ,hθ1,hStep⟩:=localAbsorption_one_step n hn ha hγ₀
  let q:=1-θ
  have hq : 0<q := sub_pos.mpr hθ1
  have hq1 : q<1 := by dsimp [q];linarith
  obtain ⟨k,hk⟩:=exists_pow_lt_of_lt_one hδ hq1
  let M₀:=2*L^k
  let ε₀:=(1/2:ℝ)/L^k
  have hLp : 0<L := by linarith
  have hLk : 0<L^k := pow_pos hLp _
  refine ⟨M₀,ε₀,by dsimp [M₀];positivity,by dsimp [ε₀];positivity,?_⟩
  intro M hM c hc σ d₀ hσ hd₀ hd₁ x d hBelow hdε Z hZm hZ hBounds hEq
  let μ:=c•surfaceMeasure M
  obtain ⟨⟨l,hl,hPos⟩,_⟩:=volumeMinimal_densityRadius_basic hM (by omega) c hc hσ hd₀ hd₁
  have hd : 0<d := hl.trans_le (hPos x)
  have hx : ‖x.val‖=1 := by simpa only [mem_sphere,dist_zero_right] using x.property
  have hμ : ∀ᵐ y ∂μ,y∈unitSphere n :=
    Measure.ae_smul_measure ((ae_restrict_mem hM.1.measurableSet).mono
      (fun y hy=>hM.2.2.1 y hy)) c
  have hR : L^k*d≤1/2 := by
    have h := (le_div_iff₀ hLk).mp hdε
    simpa only [mul_comm] using h
  have hClosed : closedBall x.val (L^k*d)⊆ball x.val (M₀*d) := by
    intro y hy
    exact mem_ball.mpr ((mem_closedBall.mp hy).trans_lt (by dsimp [M₀];nlinarith))
  have hInitial : localAbsorptionDistribution μ (γ₀/σ) (closedBall x.val (L^k*d)) Z :=
    localAbsorptionDistribution_congr μ hμ hEq hClosed (fun y _=>rfl)
  have hIter (j : ℕ) : ∀ {r : ℝ},d≤r→L^j*r≤1/2→
      localAbsorptionDistribution μ (γ₀/σ) (closedBall x.val (L^j*r)) Z→
      ∀ p∈closedBall x.val r∩unitSphere n, Z p≤q^j := by
    induction j with
    | zero =>
      intro r hdr hr hE p hp
      simpa using (hBounds p hp.2).2
    | succ j ih =>
      intro r hdr hr hE p hp
      have hr0 : 0<r := hd.trans_le hdr
      have hrLarge : d≤L*r := hdr.trans (by nlinarith [mul_le_mul_of_nonneg_right hL.le hr0.le])
      have hEqR : L^j*(L*r)=L^(j+1)*r := by rw [pow_succ];ring
      have hLarge : L^j*(L*r)≤1/2 := hEqR.le.trans hr
      have hE' : localAbsorptionDistribution μ (γ₀/σ) (closedBall x.val (L^j*(L*r))) Z := by
        rwa [hEqR]
      have hPrevious := ih hrLarge hLarge hE'
      have hqj : 0<q^j := pow_pos hq _
      let W:=fun y=>min 1 ((q^j)⁻¹*Z y)
      have hWm : Measurable W := measurable_const.min (measurable_const.mul hZm)
      have hW : ContinuousOn W (unitSphere n) := (continuousOn_const : ContinuousOn (fun _ : E (n+2)=>(1:ℝ)) (unitSphere n)).inf (continuousOn_const.mul hZ)
      have hWbounds (y : E (n+2)) (hy : y∈unitSphere n) : 0≤W y∧W y≤1 :=
        ⟨le_min zero_le_one (mul_nonneg (inv_nonneg.mpr hqj.le) (hBounds y hy).1),min_le_left _ _⟩
      have hLR : L*r≤L^(j+1)*r := by
        rw [pow_succ]
        have hPow : 1≤L^j:=one_le_pow₀ hL.le
        nlinarith [mul_le_mul_of_nonneg_right hPow (show 0≤L*r by positivity)]
      have hWW : EqOn W (fun y=>(q^j)⁻¹*Z y) (closedBall x.val (L*r)∩unitSphere n) := by
        intro y hy
        change min 1 ((q^j)⁻¹*Z y)=(q^j)⁻¹*Z y
        apply min_eq_right
        have h:=mul_le_mul_of_nonneg_left (hPrevious y hy) (inv_nonneg.mpr hqj.le)
        rwa [inv_mul_cancel₀ hqj.ne'] at h
      have hWE : localAbsorptionDistribution μ (γ₀/σ) (closedBall x.val (L*r)) W :=
        localAbsorptionDistribution_congr μ hμ (localAbsorptionDistribution_const_mul μ hE (q^j)⁻¹)
          (closedBall_subset_closedBall hLR) hWW
      have hrSmall : r≤1 := by nlinarith [hLR.trans hr,mul_le_mul_of_nonneg_right hL.le hr0.le]
      have hMass := localAbsorption_critical_mass hM (by omega) c hc hσ hd₀ hd₁ x hBelow hdr hrSmall
      have hLoss := hStep hM c hc hσ x.val hx hr0 (hLR.trans hr) hMass W hWm hW hWbounds hWE p hp
      have hpLarge : p∈closedBall x.val (L*r)∩unitSphere n :=
        ⟨closedBall_subset_closedBall (by nlinarith [mul_le_mul_of_nonneg_right hL.le hr0.le]) hp.1,hp.2⟩
      rw [hWW hpLarge] at hLoss
      have h' := mul_le_mul_of_nonneg_left hLoss hqj.le
      rw [←mul_assoc,mul_inv_cancel₀ hqj.ne',one_mul] at h'
      simpa [q,pow_succ] using h'
  exact (hIter k le_rfl hR hInitial x.val ⟨mem_closedBall_self hd.le,hx⟩).trans_lt hk

end YauGap.Sampling
