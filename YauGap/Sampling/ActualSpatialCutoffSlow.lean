module

public import YauGap.Sampling.ActualSpatialCutoffPlateau

@[expose] public noncomputable section
open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology BigOperators
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Limit
variable {n:ℕ}

/-- Choose one slowly vanishing true density threshold; the mass of
ALL points above it tends to zero. No restriction to fresh centers. -/
theorem actualSpatial_slow_radius (P:PhysicalNormalSequence n)
    {cap t₀:ℝ} (hcap:0<cap) (ht₀:0<t₀) (hσ:Tendsto P.σ atTop (𝓝 0)) :
    ∃u:ℕ→ℝ,(∀i,0<u i∧u i≤t₀)∧Tendsto u atTop (𝓝 0)∧
      Tendsto (fun i=>(P.area i).real {x∈unitSphere n|u i≤P.radius cap i x}) atTop (𝓝 0) := by
  let t (k:ℕ):=t₀/(k+1)
  have ht (k:ℕ):0<t k:=div_pos ht₀ (by positivity)
  have hu (k:ℕ):t k≤t₀:=div_le_self ht₀.le (by norm_num)
  have hT:Tendsto t atTop (𝓝 0):=by
    have H:=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
    simpa only[t,mul_one_div,mul_zero] using H.const_mul t₀
  let E:=fun i k=>(P.area i).real {x∈unitSphere n| t k≤P.radius cap i x}
  have hE (k:ℕ):Tendsto (fun i=>E i k) atTop (𝓝 0):=by
    obtain ⟨A,hA,hUpper⟩:=physical_largeRadius_mass n (ht k)
    exact squeeze_zero (fun _=>ENNReal.toReal_nonneg)
      (fun i=>hUpper (P.hM i) (P.κ i) (P.hσ i) hcap)
      (by simpa using hσ.const_mul A)
  have hBound (k:ℕ):∀ᶠ i in atTop,E i k≤1/(k+1):=
    ((hE k).eventually_lt_const (by positivity)).mono (fun _ h=>h.le)
  obtain ⟨N,hN,hPre⟩:=exists_slow_prefix hBound
  let k:=fun i=>N i-1
  have hK:Tendsto k atTop atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [(Filter.tendsto_atTop.mp hN) (b+1)] with i hi
    dsimp [k];omega
  let u:=fun i=>t (k i)
  refine ⟨u,fun i=>⟨ht _,hu _⟩,hT.comp hK,?_⟩
  have hLimit : Tendsto (fun i=>1/((k i:ℝ)+1)) atTop (𝓝 0):=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hK
  apply squeeze_zero' (Eventually.of_forall fun _=>ENNReal.toReal_nonneg) _ hLimit
  filter_upwards [(Filter.tendsto_atTop.mp hN) 1] with i hi
  change E i (k i)≤_
  exact hPre i _ (Finset.mem_range.mpr (by dsimp [k];omega))

end YauGap.Sampling
