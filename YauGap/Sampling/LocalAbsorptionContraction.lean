module

public import YauGap.Sampling.LocalAbsorptionIntegratedReverse
public import YauGap.Sampling.LocalAbsorptionSourceMass
public import YauGap.Sampling.LocalAbsorptionHeatCost
public import YauGap.Sampling.LocalAbsorptionAlgebra
public import YauGap.Sampling.LocalAbsorptionRestriction

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ} {M : Set (E (n+2))}

theorem localClosedBall_triangle {x p : E (n+2)} {r R L : ℝ}
    (hp : p∈closedBall x r) (hRL : R+r≤L) :
    closedBall p R⊆closedBall x L := by
  intro y hy
  exact mem_closedBall.mpr ((dist_triangle y p x).trans
    ((add_le_add (mem_closedBall.mp hy) (mem_closedBall.mp hp)).trans hRL))

/-- Uniform strict loss of the actual continuous sphere profile on a
critical ball. The only source mass input is its genuine geometric
lower bound; the heat law and all mean/potential estimates are derived. -/
theorem localAbsorption_one_step (n : ℕ) (hn : 2≤n) {a γ₀ : ℝ}
    (ha : 0<a) (hγ₀ : 0<γ₀) :
    ∃ L θ : ℝ,1<L ∧ 0<θ ∧ θ<1 ∧
      ∀ {M : Set (E (n+2))} (hM : Hypersurface M)
      (c : ℝ≥0∞) (hc : c≠⊤) {σ : ℝ} (hσ : 0<σ)
      (x : E (n+2)) (hx : ‖x‖=1) {r : ℝ} (hr : 0<r)
      (hrL : L*r≤1/2)
      (hMass : a*σ*r^(n-1)≤(c•surfaceMeasure M).real (closedBall x r))
      (Z : E (n+2)→ℝ) (hZm : Measurable Z) (hZ : ContinuousOn Z (unitSphere n))
      (hBounds : ∀ y∈unitSphere n,0≤Z y ∧ Z y≤1)
      (hEq : localAbsorptionDistribution (c•surfaceMeasure M) (γ₀/σ) (closedBall x (L*r)) Z),
      ∀ p∈closedBall x r∩unitSphere n, Z p≤1-θ := by
  obtain ⟨m,D,hm,hD,hIntegrated⟩:=localAbsorption_integrated_reverse n hn
  let ε:=m/(8*D)
  have hε : 0<ε := by dsimp [ε];positivity
  let C:=4*((n:ℝ)+3)
  have hC : 0<C := by dsimp [C];positivity
  have hChoose : 2*(9+2*(n:ℝ))≤C^2 := by dsimp [C];nlinarith [sq_nonneg (n:ℝ)]
  obtain ⟨Lb,T,hLbC,hLb,hT,hBulk⟩:=localAbsorption_bulk_deficit n hn (show 0<C+2 by linarith) hε
  obtain ⟨Ls,E',hLsC,hLs,hE,hSource⟩:=localAbsorption_source_mass n hn (show 0<C+2 by linarith)
  let L:=2+max Lb Ls
  have hL0 : 1<L := by dsimp [L];linarith [le_max_left Lb Ls]
  have hLbulk : Lb+1≤L := by dsimp [L];linarith [le_max_left Lb Ls]
  have hLsource : Ls+1≤L := by dsimp [L];linarith [le_max_right Lb Ls]
  let W:=Real.exp (1/4+(n:ℝ)^2/2)*2^n*2^n
  let B:=2/((n:ℝ)-1)*W
  have hW : 0<W := by dsimp [W];positivity
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hBpos : 0<B := by dsimp [B];exact mul_pos (div_pos (by norm_num) (by linarith)) hW
  let θ:=min (1/2:ℝ) (m/(8*(1+D*T+B*E'+m*E'/(a*γ₀))))
  have hθ0 : 0<θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ<1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨L,θ,hL0,hθ0,hθ1,?_⟩
  intro M hM c hc σ hσ x hx r hr hrL hMass Z hZm hZ hBounds hEq p hp
  let μ:=c•surfaceMeasure M
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure μ := ⟨by
    change c*surfaceMeasure M univ<⊤
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  have hμ : ∀ᵐ y ∂μ,y∈unitSphere n :=
    Measure.ae_smul_measure ((ae_restrict_mem hM.1.measurableSet).mono
      (fun y hy=>hM.2.2.1 y hy)) c
  have hMassReal : 0<μ.real (closedBall x r) :=
    (by positivity : 0<a*σ*r^(n-1)).trans_le hMass
  have hMassPos : 0<μ (closedBall x r) := ENNReal.toReal_pos_iff.mp hMassReal |>.1
  have hr1 : r≤1 := by nlinarith [mul_le_mul_of_nonneg_right hL0.le hr.le]
  obtain ⟨π,hπfinite,hπ,hHalf,hDom,hSupp,hGrowth⟩:=
    exists_localAbsorptionHeatLaw hM (by omega) c hc x hx hr hr1 hC hChoose hMassPos
  let : IsFiniteMeasure π := hπfinite
  let V:=closedBall x ((C+1)*r)
  let μ':=μ.restrict V
  have hV : MeasurableSet V := measurableSet_closedBall
  have hμ' : ∀ᵐ y ∂μ',y∈unitSphere n := ae_restrict_of_ae hμ
  have hAtom (q : E (n+2)) : μ' {q}=0 := by
    have h := Measure.restrict_le_self (μ:=μ) (s:=V) {q}
    have hZero : μ {q}=0 := by
      simp [μ,Measure.smul_apply,Absorption.surfaceMeasure_singleton (by omega : 0<n)]
    exact le_antisymm (h.trans_eq hZero) bot_le
  have hVL : V⊆closedBall x (L*r) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (by linarith) hr.le)
  have hDist : localAbsorptionDistribution μ' (γ₀/σ) V Z :=
    localAbsorptionDistribution_restrict_measure μ hμ hEq hVL hV
  have hSuppV : ∀ᵐ y ∂π,y∈V := hSupp.mono (fun y hy=>
    mem_closedBall.mpr ((mem_ball.mp hy.1).le.trans (by nlinarith)))
  have hR : ∀ᵐ q ∂π,q∈unitSphere n∧closedBall q r∩unitSphere n⊆V∧
      closedBall q r∩unitSphere n⊆V := by
    filter_upwards [hSupp] with q hq
    have hSub : closedBall q r⊆V := by
      intro y hy
      exact mem_closedBall.mpr ((dist_triangle y q x).trans
        (show dist y q+dist q x≤(C+1)*r by linarith [mem_closedBall.mp hy,(mem_ball.mp hq.1).le]))
    exact ⟨hq.2,(inter_subset_left.trans hSub),(inter_subset_left.trans hSub)⟩
  have hColumn := localAbsorption_heat_column n hn π hr hGrowth
  let J:=∫ y,Z y ∂μ'
  let I:=∫ y,Z y ∂π
  let A:=∫ y in V,1-Z y ∂sphereVolume n
  have hRev := hIntegrated μ' π hμ' hAtom hπ (div_pos hγ₀ hσ)
    V V hV Z hZm hZ hBounds hDist hr hr1 hR
    (show 0≤W/r^(n-1) by positivity) hColumn
  have hNear : V⊆closedBall p ((C+2)*r) := by
    intro y hy
    apply mem_closedBall.mpr
    have hTri := dist_triangle y x p
    rw [dist_comm x p] at hTri
    exact hTri.trans (by linarith [mem_closedBall.mp hy,mem_closedBall.mp hp.1])
  have hUbulk : closedBall p (Lb*r)∩unitSphere n⊆closedBall x (L*r) :=
    inter_subset_left.trans (localClosedBall_triangle hp.1 (by nlinarith [mul_le_mul_of_nonneg_right hLbulk hr.le]))
  have hUsource : closedBall p (Ls*r)∩unitSphere n⊆closedBall x (L*r) :=
    inter_subset_left.trans (localClosedBall_triangle hp.1 (by nlinarith [mul_le_mul_of_nonneg_right hLsource hr.le]))
  have hRb : Lb*r≤1/2 := (mul_le_mul_of_nonneg_right (by linarith) hr.le).trans hrL
  have hRs : Ls*r≤1/2 := (mul_le_mul_of_nonneg_right (by linarith) hr.le).trans hrL
  have hBulk' := hBulk μ hμ (div_nonneg hγ₀.le hσ.le) _ Z hZ hBounds hEq p hp.2 hr hRb hUbulk
  have hSource' := hSource μ hμ (div_pos hγ₀ hσ) _ Z hZ hBounds hEq p hp.2 hr hRs hUsource
  let ν:=sphereVolume n
  let : IsFiniteMeasure ν := finite_sphereVolume n
  have hNu : ∀ᵐ y ∂ν,y∈unitSphere n := ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hZInt := local_integrable_continuousOn_sphere μ hμ Z hZ
  have hDInt := local_integrable_continuousOn_sphere ν hNu (fun y=>1-Z y) (continuousOn_const.sub hZ)
  have hA : A≤r^(n+1)*(ε+T*(1-Z p)) := by
    refine (integral_mono_measure (Measure.restrict_mono hNear le_rfl)
      (ae_restrict_of_ae (hNu.mono (fun y hy=>sub_nonneg.mpr (hBounds y hy).2)))
      hDInt.integrableOn).trans hBulk'
  have hJ : γ₀/σ*J≤E'*r^(n-1)*(1-Z p) := by
    refine (mul_le_mul_of_nonneg_left (integral_mono_measure (Measure.restrict_mono hNear le_rfl)
      (ae_restrict_of_ae (hμ.mono (fun y hy=>(hBounds y hy).1))) hZInt.integrableOn)
      (div_nonneg hγ₀.le hσ.le)).trans hSource'
  have hI := localAbsorption_heat_integral_dom μ π hμ _ V hV hMassPos hDom hSuppV Z hZ
    (fun y hy=>(hBounds y hy).1)
  have hπOn : ∀ᵐ y ∂π,y∈unitSphere n := hSupp.mono (fun _ h=>h.2)
  have hπInt := local_integrable_continuousOn_sphere π hπOn Z hZ
  have hIntegralDiff : (∫ q,1-Z q ∂π)=π.real univ-I := by
    rw [integral_sub (integrable_const 1) hπInt,integral_const,smul_eq_mul,mul_one]
  have hRev' : m*(1/2-I)≤m/8+(D*T+B*E')*(1-Z p) := by
    have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hHalf I) hm.le
    rw [←hIntegralDiff] at h1
    refine h1.trans (hRev.trans ?_)
    have h2 := mul_le_mul_of_nonneg_left hA (by positivity : 0≤D/r^(n+1))
    have h3 := mul_le_mul_of_nonneg_left hJ (by positivity : 0≤B/r^(n-1))
    calc
      _=D/r^(n+1)*A+B/r^(n-1)*(γ₀/σ*J) := by dsimp [A,J,B];ring
      _≤D/r^(n+1)*(r^(n+1)*(ε+T*(1-Z p)))+
          B/r^(n-1)*(E'*r^(n-1)*(1-Z p)) := add_le_add h2 h3
      _=m/8+(D*T+B*E')*(1-Z p) := by
        dsimp [ε];field_simp [hr.ne',hD.ne'];ring
  exact localAbsorption_scalar_loss hm hD hT hE hBpos.le ha hγ₀ hr hσ (hBounds p hp.2).2 hMass
    (pow_pos hr _) hJ hI hRev'

end YauGap.Sampling
