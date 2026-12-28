module

public import YauGap.Normalization.SelectedComponents
public import YauGap.Frequency.PhysicalPreselection
public import YauGap.Normal.Selection
public import YauGap.Spectral.UnmaskedMajorant
public import YauGap.Hodge.GlobalTangentialApproxFiltered

/-! # Actual selected physical data from the approaching Rayleigh sequence -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Geometry YauGap.Limit YauGap.Separation YauGap.Harmonic YauGap.Resolvent
open YauGap.Normal YauGap.Intrinsic YauGap.Frequency YauGap.Spectral YauGap.Hodge

namespace YauGap.Normalization

variable {n : ℕ}

/-- Selected data keep the surface subsequence, exact area scaling, graph
resolvent parameter, actual signed smooth trace and a smooth majorant.
The last disjunction records precisely the two bulk hypotheses of the
unmasked and masked branches rather than imposing a global norm in the
masked branch. -/
structure SelectedPhysicalData (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i)) where
  k : ℕ→ℕ
  hk : StrictMono k
  κ : ℕ→ℝ
  σ : ℕ→ℝ
  hκ : ∀i,0<κ i
  hσ : ∀i,0<σ i
  u : ℕ→SmoothPhysicalTrace n
  H : ℕ→SmoothPhysicalTrace n
  sigma_zero : Tendsto σ atTop (𝓝 0)
  central_mass : ∀i,1/8≤(ENNReal.ofReal (κ i)•surfaceMeasure (M (k i))).real
    {x|(u i).value x∈Icc (1:ℝ) 2}
  defect_zero : Tendsto (fun i=>centeredIntrinsicDefect (M (k i))
    (ENNReal.ofReal (κ i)•surfaceMeasure (M (k i))) ((n:ℝ)/2) (u i).value) atTop (𝓝 0)
  mean_zero : Tendsto (fun i=>meanConstantMass
    (ENNReal.ofReal (κ i)•surfaceMeasure (M (k i))) (u i).value) atTop (𝓝 0)
  reflection_zero : Tendsto (fun i=>(ENNReal.ofReal (κ i)•surfaceMeasure (M (k i))).real univ*
    reflectionMass (hM (k i)) (σ i/κ i) (u i).value (u i).smooth.continuous) atTop (𝓝 0)
  majorant : ∀i x,|(u i).value x|≤(H i).value x
  majorant_bounded : ∃ C:ℝ,0<C ∧ ∀i,
    centeredIntrinsicDefect (M (k i)) (ENNReal.ofReal (κ i)•surfaceMeasure (M (k i)))
      ((n:ℝ)/2) (H i).value≤C ∧
    meanConstantMass (ENNReal.ofReal (κ i)•surfaceMeasure (M (k i))) (H i).value≤C
  tail : ∀c:ℝ,0<c→∃ C:ℝ,0<C ∧ ∀i,
    (∫ x in {x | c < |(u i).value x|},|(u i).value x|^(3/2:ℝ)
      ∂(ENNReal.ofReal (κ i)•surfaceMeasure (M (k i))))≤C
  majorant_tail : ∀c:ℝ,0<c→∃ C:ℝ,0<C ∧ ∀i,
    (∫ x in {x | c < (H i).value x},(H i).value x^(3/2:ℝ)
      ∂(ENNReal.ofReal (κ i)•surfaceMeasure (M (k i))))≤C
  branch :
    (∃ K:ℝ,0≤K ∧ ∀i,Real.sqrt (κ i)*‖(u i).vec (hM (k i))‖≤K) ∨
    (∃ L:ℕ→ℝ,(∀i,0≤L i) ∧ (∀i x,x∈M (k i)→|(u i).value x|≤L i) ∧
      Tendsto (fun i=>σ i*(L i)^2) atTop (𝓝 0))

/-- The exact preselected Rayleigh tails, with no additional spectral,
small-scale or high-value-tail hypothesis. -/
theorem physical_preselection_from_rayleigh
    (hn : 0<n) (M : ℕ→Set (E (n+2))) (hM : ∀i,Hypersurface (M i))
    (hlim : Tendsto (fun i=>firstRayleighValue (M i)) atTop (𝓝 ((n:ℝ)/2))) :
    ∃ (N:ℕ) (s:ℕ→ℝ) (u : ℕ→SmoothPhysicalTrace n) (v:ℕ→E (n+2)→ℝ),
      (∀i,ContDiff ℝ ∞ (v i)) ∧ (∀i,0<s i) ∧
      (∀i,(∫ x,(u i).value x∂areaProbability (M (i+N)))=0 ∧
        (∫ x,(u i).value x^2∂areaProbability (M (i+N)))=1) ∧
      (∀i,Green.IsLaplacian (M (i+N)) (u i).value
        (fun x=>-(v i x+(n:ℝ)/2*(u i).value x))) ∧
      Tendsto (fun i=>centeredIntrinsicDefect (M (i+N)) (areaProbability (M (i+N)))
        ((n:ℝ)/2) (u i).value) atTop (𝓝 0) ∧
      Tendsto (fun i=>reflectionMass (hM (i+N)) (s i*area (M (i+N)))
        (u i).value (u i).smooth.continuous) atTop (𝓝 0) ∧
      Tendsto (fun i=>Real.sqrt (surfaceMass (M (i+N)) (v i)/area (M (i+N)))) atTop (𝓝 0) ∧
      (∃ E₀:ℝ,0≤E₀ ∧ ∀i,dirichletEnergy (M (i+N)) (u i).value/area (M (i+N))≤E₀) ∧
      Tendsto s atTop (𝓝 0) ∧
      (∀δ>0,Tendsto (fun i=>scaledSquaredTail (areaProbability (M (i+N))) (u i).value (s i) δ)
        atTop (𝓝 0)) := by
  obtain ⟨N,s,u,v,hu,hv,hs,hav,hcut,hLap,hDef,hRef,hRes⟩ :=
    normal_frequency_selection_tail hM hn hlim
  let U i : SmoothPhysicalTrace n := ⟨u i,hu i⟩
  have hD : Tendsto (fun i=>centeredIntrinsicDefect (M (i+N)) (areaProbability (M (i+N)))
      ((n:ℝ)/2) (U i).value) atTop (𝓝 0) := by
    apply hDef.congr
    intro i
    rw [centeredIntrinsicDefect_areaProbability (hM (i+N)),show (U i).value=u i from rfl,(hav i).1]
    ring
  have hR : Tendsto (fun i=>reflectionMass (hM (i+N)) (s i*area (M (i+N)))
      (U i).value (U i).smooth.continuous) atTop (𝓝 0) := hRef
  have hV : Tendsto (fun i=>Real.sqrt (surfaceMass (M (i+N)) (v i)/area (M (i+N)))) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hRes)
    rw [Real.sqrt_zero] at h
    apply h.congr
    intro i
    change Real.sqrt (∫ x,v i x^2 ∂areaProbability (M (i+N))) = _

    rw [integral_areaProbability (hM (i+N))]
    rfl
  have hm (i:ℕ) : surfaceMass (M (i+N)) (u i)/area (M (i+N))=1 := by
    have h := (hav i).2
    rw [integral_areaProbability (hM (i+N))] at h
    exact h
  have hE : Tendsto (fun i=>dirichletEnergy (M (i+N)) (u i)/area (M (i+N))) atTop (𝓝 ((n:ℝ)/2)) := by
    have h := hDef.add_const ((n:ℝ)/2)
    rw [zero_add] at h
    apply h.congr
    intro i
    rw [sub_div,mul_div_assoc,hm i]
    ring
  obtain ⟨E₀,hE₀⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hE)
  have hEB (i:ℕ) : dirichletEnergy (M (i+N)) (u i)/area (M (i+N))≤max E₀ 0 :=
    (le_abs_self _).trans ((hE₀ _ ⟨i,rfl⟩).trans (le_max_left _ _))
  have h := actual_preselection_small_s_and_tail hn (fun i=>M (i+N)) (fun i=>hM (i+N))
    U s hs (fun i=>(hav i).2) hcut hD hR
  exact ⟨N,s,U,v,hv,hs,hav,hLap,hD,hR,hV,⟨max E₀ 0,le_max_right _ _,hEB⟩,h.1,h.2⟩

end YauGap.Normalization
