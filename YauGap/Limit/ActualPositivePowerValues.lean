module
public import YauGap.Limit.PositivePowerDistribution
public import YauGap.Limit.PhysicalDensityGeometry
public import YauGap.Sampling.LocalPhysicalPositiveValues

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling YauGap.Normal YauGap.Frequency

/-- Apply the actual uniform positive-resolvent iteration to the
actual canonical P^j family. The same τ and physical δ are chosen
before m, so all finite preceding-power charges share the exact
same mass factor. -/
theorem actual_positive_power_values_uniform (n:ℕ)(hn:2≤n):
    ∃τ:ℝ,0<τ∧τ≤1/16∧∀m:ℕ,n+4≤m→∃C:ℝ,0<C∧
      ∀ {M:Set (E (n+2))} {c:Round n→Bool}(hM:Hypersurface M)(hc:GlobalSides (wall M) c)
        {κ σ δ₀:ℝ}(hκ:0<κ)(hσ:0<σ)(hδ₀:0<δ₀)(hδ₁:δ₀≤1)
        (K:SmoothPhysicalTrace n)(hK:∀q∈M,0≤K.value q)
        (p:sphere (0:E (n+2)) 1),
      let d:=physicalDensityRadius M κ σ δ₀ p.val
      let R:=τ*d
      let μ:=ENNReal.ofReal σ⁻¹ • (ENNReal.ofReal κ•surfaceMeasure M)
      let δ:=(localNormalizedTrace μ p.val R univ).toReal
      let Z:=positivePowerChamber hM hc (show 0<n by omega) (div_pos hσ hκ) K
      ∀k,n+1≤k → k≤m →∀y∈localSphereCapSet p.val (localNestedRadius R (n+1)),
        δ^(m-k)*(Z k).value y≤C*(Z m).value p.val:=by
  obtain ⟨τ,hτ,hτ16,hVals⟩:=localPhysical_positive_values_uniform n hn
  refine ⟨τ,hτ,hτ16,?_⟩
  intro m hm
  obtain ⟨C,hC,hVal⟩:=hVals m hm
  refine ⟨C,hC,?_⟩
  intro M c hM hc κ σ δ₀ hκ hσ hδ₀ hδ₁ K hK p d R μ δ Z
  let B:=fun j=>(Z j).chambers
  have hZ:=positivePowerChamber_chain hM hc (show 0<n by omega) hκ hσ K hK
  have he:=hVal hM hc B (fun j s=>(Z j).smooth s) (fun j=>(Z j).same_trace)
    hZ.2.1 hZ.1 hZ.2.2.1 (ENNReal.ofReal κ) ENNReal.ofReal_ne_top hσ hδ₀ hδ₁ p univ
    (fun j=>hZ.2.2.2 j univ) (subset_univ _)
  change ∀k,n+1≤k → k≤m →∀y∈localSphereCapSet p.val (localNestedRadius
    (τ*densityRadius (volumeSphereTraceMeasure M (ENNReal.ofReal κ)) n σ δ₀ p) (n+1)),
    ((localNormalizedTrace μ p.val (τ*densityRadius (volumeSphereTraceMeasure M (ENNReal.ofReal κ)) n σ δ₀ p) univ).toReal)^(m-k)*
      (Z k).value y≤C*(Z m).value p.val at he
  rw[←physicalDensityRadius_eq_subtype hM κ σ δ₀ p] at he
  exact he

end YauGap.Limit
