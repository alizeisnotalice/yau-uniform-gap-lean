module
public import YauGap.Rotation.ExponentialSphereHausdorff
public import YauGap.Hodge.LaplaceRange
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Topology.MetricSpace.ThickenedIndicator

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric
open YauGap.Geometry YauGap.Hodge YauGap.Limit
open scoped Topology ContDiff NNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability (LocalAmbient n)

/-- Pairing a genuine L¹ density with continuous tests is continuous in the sup norm. -/
def l1ContinuousPair (h:S→ℝ) (hh:Integrable h ρ):C(S,ℝ)→L[ℝ]ℝ:=by
  letI:CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let I (g:C(S,ℝ)) := hh.mul_bdd g.continuous.aestronglyMeasurable
    (ae_of_all _ fun x=>g.norm_coe_le_norm x)
  let L:C(S,ℝ)→ₗ[ℝ]ℝ:={
    toFun:=fun g=>∫ x,h x*g x ∂ρ
    map_add':=fun g k=>by
      simp only [ContinuousMap.add_apply,mul_add]
      exact integral_add (I g) (I k)
    map_smul':=fun c g=>by
      change (∫ x,h x*(c*g x) ∂ρ)=c*(∫ x,h x*g x ∂ρ)
      simp_rw [show ∀ x,h x*(c*g x)=c*(h x*g x) by intro; ring]
      rw [integral_const_mul] }
  refine L.mkContinuous (∫ x,‖h x‖∂ρ) fun g=>?_
  change ‖∫ x,h x*g x ∂ρ‖≤_
  calc
    _≤∫ x,‖h x*g x‖∂ρ:=norm_integral_le_integral_norm _
    _≤∫ x,‖h x‖*‖g‖∂ρ:=integral_mono (I g).norm (hh.norm.mul_const _)
      (fun x=>by rw [norm_mul];exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) (norm_nonneg _))
    _=_:=integral_mul_const _ _

theorem l1ContinuousPair_apply (h:S→ℝ) (hh:Integrable h ρ) (g:C(S,ℝ)):
    l1ContinuousPair h hh g=∫ x,h x*g x ∂ρ:=rfl

/-- The only L¹ distributional solution of the homogeneous spherical Laplace
equation is a constant. All continuous tests, not just the polynomial core,
are recovered by the verified uniform Laplace range and closed-set approximation. -/
theorem sphere_L1_distributional_constant {h:S→ℝ} (hh:Integrable h ρ)
    (hLap:∀ φ:SmoothSphereTests n, (∫ x,h x*roundLaplacian φ.val x ∂ρ)=0):
    h=ᵐ[ρ] fun _=>∫ x,h x ∂ρ:=by
  letI:CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let c:=∫ x,h x ∂ρ
  let k (x:S):ℝ:=h x-c
  have hk:Integrable k ρ:=hh.sub (integrable_const c)
  have hkmean:(∫ x,k x ∂ρ)=0:=by simp [k,integral_sub hh (integrable_const c),c]
  let L:=l1ContinuousPair k hk
  have hmean(g:C(S,ℝ)):roundAverage n g=∫ x,g x ∂ρ:=by
    rw [sphericalProbability_eq_roundProbability_all,roundProbability,integral_smul_measure,
      roundAverage_apply,ENNReal.toReal_inv,smul_eq_mul,div_eq_mul_inv,mul_comm]
    rfl
  have hL (φ:SmoothSphereTests n):L (roundLaplaceLinear n φ)=0:=by
    let g:=roundLaplaceLinear n φ
    have hG:Integrable (fun x:S=>roundLaplacian φ.val x) ρ:=by
      letI:CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
      exact g.continuous.integrable_of_hasCompactSupport isClosed_closure.isCompact
    change (∫ x,k x*roundLaplacian φ.val x ∂ρ)=0
    simp only [k,sub_mul]
    have hHg:Integrable (fun x:S=>h x*roundLaplacian φ.val x) ρ:=
      hh.mul_bdd g.continuous.aestronglyMeasurable (ae_of_all _ fun x=>g.norm_coe_le_norm x)
    rw [integral_sub hHg (hG.const_mul c),hLap φ,integral_const_mul]
    have he:∫ x,roundLaplacian φ.val x ∂ρ=0:=by
      change (∫ x,g x ∂ρ)=0
      rw [←hmean]
      exact roundAverage_roundLaplaceLinear φ
    rw [he,mul_zero,sub_zero]
  have hAll (g:C(S,ℝ)):L g=0:=by
    let g₀:=centerRoundMap n g
    obtain ⟨φ,hφ⟩:=exists_laplace_approximants g₀ (roundAverage_centerRoundMap g)
    have hT:=L.continuous.continuousAt.tendsto.comp hφ
    have hEq:(fun j=>L (roundLaplaceLinear n (φ j)))=fun _=>0:=funext fun j=>hL _
    change Tendsto (fun j=>L (roundLaplaceLinear n (φ j))) atTop (𝓝 (L g₀)) at hT
    rw [hEq] at hT
    have hzero:L g₀=0:=(tendsto_nhds_unique tendsto_const_nhds hT).symm
    have he:g=g₀+(roundAverage n g)•(1:C(S,ℝ)):=by
      ext q
      simp [g₀,centerRoundMap_apply,add_comm]
    have h1:L 1=0:=by
      change (∫ x,k x*(1:C(S,ℝ)) x ∂ρ)=0
      simpa only [ContinuousMap.one_apply,mul_one] using hkmean
    rw [he,map_add,map_smul,hzero,h1,smul_zero,add_zero]
  have hK:k=ᵐ[ρ] 0:=by
    apply ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hk
    intro A hA
    let δ (j:ℕ):ℝ:=1/((j:ℝ)+1)
    let ψ (j:ℕ):C(S,ℝ):=⟨fun x=>(thickenedIndicator (δ:=δ j) (by dsimp [δ];positivity) A x:ℝ),
      NNReal.continuous_coe.comp (thickenedIndicator (δ:=δ j) (by dsimp [δ];positivity) A).continuous⟩
    have hψ : ∀ j x,‖ψ j x‖≤1:=by
      intro j x
      change ‖((thickenedIndicator (δ:=δ j) (by dsimp [δ];positivity) A x:ℝ≥0):ℝ)‖≤1
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast thickenedIndicator_le_one (δ:=δ j) (by dsimp [δ];positivity) A x
    have hP:=thickenedIndicator_tendsto_indicator_closure
      (δseq:=δ) (fun j=>by dsimp [δ];positivity) tendsto_one_div_add_atTop_nhds_zero_nat A
    rw [tendsto_pi_nhds,hA.closure_eq] at hP
    have hlim:Tendsto (fun j=>∫ x,k x*ψ j x ∂ρ) atTop
      (𝓝 (∫ x,A.indicator k x ∂ρ)):=by
      apply tendsto_integral_of_dominated_convergence (fun x=>‖k x‖)
      · exact fun j=>hk.aestronglyMeasurable.mul (ψ j).continuous.aestronglyMeasurable
      · exact hk.norm
      · exact fun j=>ae_of_all _ fun x=>by rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (hψ j x)
      · refine ae_of_all _ fun x=>?_
        have H:=NNReal.continuous_coe.continuousAt.tendsto.comp (hP x)
        have he:NNReal.toReal (A.indicator (fun _=>(1:ℝ≥0)) x)*k x=A.indicator k x:=by
          by_cases hx:x∈A <;> simp [hx]
        have HH:=H.mul_const (k x)
        rw [he] at HH
        change Tendsto (fun j=>ψ j x*k x) atTop (𝓝 (A.indicator k x)) at HH
        simpa only [mul_comm] using HH
    have hZ:(fun j=>∫ x,k x*ψ j x ∂ρ)=fun _=>0:=funext fun j=>hAll (ψ j)
    rw [hZ] at hlim
    rw [←integral_indicator hA.measurableSet]
    exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm
  filter_upwards [hK] with x hx
  change h x-c=0 at hx
  exact sub_eq_zero.mp hx

end YauGap.Rotation
