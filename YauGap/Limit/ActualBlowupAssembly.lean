module

public import YauGap.Limit.RescaledPhysicalContradiction
public import YauGap.Limit.ChamberLipschitz

@[expose] public noncomputable section

open scoped BigOperators ContDiff ENNReal InnerProductSpace MeasureTheory NNReal Topology
open Filter Function InnerProductSpace MeasureTheory Metric Set

namespace YauGap.Limit

open Geometry Harmonic Separation YauGap.Normal

variable {n:ℕ}

/-- The regular Hessian on the actual two open chambers, in the radial
convention. The interface is a null set for its volume integration. -/
def ActualChamberExtension.hessianEnergyDensity {M:Set (E (n+2))}{hM:Hypersurface M}
    {c:Round n→Bool}{hc:GlobalSides (wall M) c}
    {a:E (n+2)→ℝ}{ha:ContDiff ℝ ∞ a}(A:ActualChamberExtension hM hc a ha) : E (n+2)→ℝ:=
  glueSphereRegions M c (sphereHessianSquared ∘ (radialExtension ∘ A.chambers))

/-- Section 6.5 applied to the *same* smooth normal-related traces and
their actual harmonic extensions used by the selected physical balls.
Nothing is assumed about the existence of a limit, jump tests, normal
measures, trace nonvanishing in that limit or its concavity. They are
constructed by the preceding local theorem. The hypotheses are the
upstream quantitative physical selection and local gradient estimates. -/
theorem no_selected_normalPair_blowup
    {θ:ℝ}(hθ:0<θ)(hn:1≤n)
    (M:ℕ→Set (E (n+2)))(hM:∀i,Hypersurface (M i))
    (c:∀i:ℕ,Round n→Bool)(hc:∀i,GlobalSides (wall (M i)) (c i))
    (a f:ℕ→E (n+2)→ℝ)(ha:∀i,ContDiff ℝ ∞ (a i))(hf:∀i,ContDiff ℝ ∞ (f i))
    (A:∀i,ActualChamberExtension (hM i) (hc i) (a i) (ha i))
    (B:∀i,ActualChamberExtension (hM i) (hc i) (f i) (hf i))
    (κ σ:ℕ→ℝ)(hκ:∀i,0≤κ i)(hσ:∀i,0<σ i)
    (hPair:∀i,IsNormalPair (hM i) (surfaceL2 (hM i) (a i) (ha i).continuous)
      ((κ i/σ i) • surfaceL2 (hM i) (f i) (hf i).continuous))
    (p:ℕ→E (n+2))(hp:∀i,‖p i‖=1)(r:ℕ→ℝ)(hr:∀i,0<r i)(hr₀:Tendsto r atTop (𝓝 0))
    {L:ℝ≥0}
    (hGradA:∀ᶠ i in atTop,∀ s q,q∈region (M i) (c i) s→q∈ball (p i) (15*θ*r i)→
      ‖roundGradient ((A i).chambers s) q‖≤(L/(r i).toNNReal:ℝ≥0))
    (hGradB:∀ᶠ i in atTop,∀ s q,q∈region (M i) (c i) s→q∈ball (p i) (15*θ*r i)→
      ‖roundGradient ((B i).chambers s) q‖≤(L/(r i).toNNReal:ℝ≥0))
    {R:ℝ}(hValues:∀ᶠ i in atTop,∀q∈ball (p i) (15*θ*r i)∩unitSphere n,
      ‖(A i).value q‖≤R∧‖(B i).value q‖≤R∧1/2≤(B i).value q)
    (hEnergy:Tendsto (fun i=>(r i)^((3:ℤ)-n) *
      ∫q in ball (p i) (15*θ*r i),(A i).hessianEnergyDensity q∂sphereVolume n) atTop (𝓝 0))
    (C:ℝ≥0)
    (hUpper:∀ᶠ i in atTop, (ENNReal.ofReal (κ i) • surfaceMeasure (M i)) (ball (p i) (15*θ*r i))
      ≤(C:ℝ≥0∞)*ENNReal.ofReal (σ i*(r i)^(n-1)))
    (m:ℝ≥0∞)(hm:0<m)
    (hLower:∀ᶠ i in atTop, m*ENNReal.ofReal (σ i*(r i)^(n-1))≤
      (ENNReal.ofReal (κ i) • surfaceMeasure (M i)) (closedBall (p i) (5*θ*r i)))
    (b ε:ℕ→ℝ)(hb:∀k,0<b k)(hε:∀k,0<ε k)(hb₀:Tendsto b atTop (𝓝 0))(hε₀:Tendsto ε atTop (𝓝 0))
    (d:ℕ→E (n+2)→ℝ){c₁ γ:ℝ}(hc₁:0<c₁)(hγ:0<γ)
    (hRadius:∀ᶠ i in atTop,∀q∈ball (p i) (15*θ*r i)∩unitSphere n,γ*r i≤d i q)
    (Ebad:ℕ→ℕ→Set (E (n+2)))(hEbad:∀i k,MeasurableSet (Ebad i k))
    (hPhysical:∀k,∀ᶠ i in atTop,∀ᵐ q∂surfaceMeasure (M i),q∈ball (p i) (15*θ*r i)→
      (∃y∈unitSphere n,∃z∈unitSphere n,
        y∈ball q (c₁*b k*d i q)∧z∈ball q (c₁*b k*d i q)∧ε k*b k<(A i).value y-(A i).value z)→q∈Ebad i k)
    (N:ℕ→ℕ)(hN:Tendsto N atTop atTop)(C₀:ℝ≥0∞)(hC₀fin:C₀≠⊤)
    (hBudget:∀ᶠ i in atTop,(∑ k∈Finset.range (N i),
      (ENNReal.ofReal (κ i) • surfaceMeasure (M i)) (Ebad i k∩ball (p i) (15*θ*r i)))
      ≤C₀*ENNReal.ofReal (σ i*(r i)^(n-1))):False:=by
  choose D hDi hDs hDσ hDκ hDch hDV hDw _ _ hCharge hReilly using
    (fun i=>physicalNormalData_of_extensions (hM i) (hc i) (ha i) (hf i) (A i) (B i) (hκ i) (hσ i) (hPair i))
  have hDArea (i:ℕ):(D i).area=ENNReal.ofReal (κ i) • surfaceMeasure (M i):=by
    rw[SphericalPoissonData.area,hDκ i,hDi i]
  have hDHess (i:ℕ):(D i).hessianEnergyDensity=(A i).hessianEnergyDensity:=by
    unfold SphericalPoissonData.hessianEnergyDensity ActualChamberExtension.hessianEnergyDensity
    rw[hDch i]
    -- The two labels are in the same ambient sphere; no quotient chosen.
    rw[hDi i,hDs i]
  have hSource (i:ℕ):∀ᵐ q∂surfaceMeasure (D i).interface,q∈ball (p i) (15*θ*r i)→
      (D i).charge q=((D i).areaFactor/(D i).normalization)*(D i).V q:=by
    filter_upwards [hCharge i] with q hq _
    simpa only[hDκ i,hDσ i] using hq
  have hSmall:∀ᶠ i in atTop,15*θ*r i≤1:=by
    have hT:Tendsto (fun i=>15*θ*r i) atTop (𝓝 0):=by
      simpa using tendsto_const_nhds.mul hr₀
    exact (hT.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))).mono fun _ h=>h.le
  have hLipA:∀ᶠ i in atTop,LipschitzOnWith ((2*L)/(r i).toNNReal) (D i).value
      (ball (p i) (15*θ*r i)∩unitSphere n):=by
    filter_upwards[hGradA,hSmall] with i hg hs
    rw[hDw i,mul_div_assoc]
    exact (A i).lipschitzOn_cap_of_open_gradient (hp i) (mul_pos (mul_pos (by norm_num) hθ) (hr i)) hs _ hg
  have hLipB:∀ᶠ i in atTop,LipschitzOnWith ((2*L)/(r i).toNNReal) (D i).V
      (ball (p i) (15*θ*r i)∩unitSphere n):=by
    filter_upwards[hGradB,hSmall] with i hg hs
    rw[hDV i,mul_div_assoc]
    exact (B i).lipschitzOn_cap_of_open_gradient (hp i) (mul_pos (mul_pos (by norm_num) hθ) (hr i)) hs _ hg
  refine no_selected_sphericalPoisson_blowup (R:=R) hθ hn D p hp r hr hr₀ hSource hLipA hLipB ?_ ?_
    C ?_ m hm ?_ b ε hb hε hb₀ hε₀ d hc₁ hγ hRadius Ebad hEbad ?_ N hN C₀ hC₀fin ?_
  · simpa only[hDw,hDV] using hValues
  · simpa only[hDHess] using hEnergy
  · simpa only[hDArea,hDσ] using hUpper
  · simpa only[hDArea,hDσ] using hLower
  · intro k
    simpa only[hDi,hDw] using hPhysical k
  · simpa only[hDArea,hDσ] using hBudget

end YauGap.Limit
