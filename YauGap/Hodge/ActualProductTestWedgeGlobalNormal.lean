module
public import YauGap.Hodge.ActualProductTestWedgeAlphaIntegrated

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit YauGap.Normalization
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal Classical
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
variable {Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs}{hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}(T:ActualSpatialContactFamily G a C Lc ε)

/-- The genuine case (b) normal wedge uses the whole actual scale
source and the ordinary selected row. No local density compensation is
needed for log D. -/
theorem actualProduct_wedge_global_normal {J:Type*}[Fintype J]
    (hLc:0<Lc)(i:ℕ)(hi:G.N ≤ i)(A:ℝ)(l:Fin 5)
    (g:ℤ→J→V→ℝ)(hg:∀j m,Measurable (g j m))
    (hSupport:∀j∈T.F.I i,∀m,∀y∈(P.filtered hn).M i,T.F.chi i j y=0→g j m y=0)
    (B₁:ℝ)(hB₁:0≤B₁)(hList:∀j∈T.F.I i,∀y∈(P.filtered hn).M i,∑m,(g j m y)^2≤B₁^2)
    (weight:ℤ→ℝ)(b D C₂:ℝ)(hb:0<b)(hD:0≤D)(hC₂:0≤C₂)
    (hweight:∀j∈T.F.I i,0<weight j)(htπ:∀j∈T.F.I i,b*T.F.r i j≤Real.pi/2)
    (k:ℤ→ℝ→ℝ)(hI:∀j∈T.F.I i,IntegrableOn (fun u=>k j u*(weight j*Real.sin u^n)) (Icc 0 (b*T.F.r i j)))
    (hDeriv:∀j∈T.F.I i,∀u∈Ioo 0 (b*T.F.r i j),
      |deriv (radialCompactGreen n (weight j) (b*T.F.r i j) (k j)) u|≤D*edgeWeight n (u/(b*T.F.r i j))/u^n)
    (hRow:∀j∈T.F.I i,∀z:V,∀h:ℝ,0<h→h≤b*T.F.r i j→
      let Q:=P.filtered hn
      ((surfaceMeasure (Q.M i)).restrict (support (T.F.chi i j))) (ball z h)≤ENNReal.ofReal ((C₂*Q.σ i/Q.κ i/T.F.r i j)*h^n))
    (E₀:ℝ≥0∞)
    (hProj:∀d:ℕ,
      let Q:=P.filtered hn
      (∑j∈T.F.I i,rootWedgeProjectedEnergy n
        (rootWedgePhysicalSource (Q.M i) (support (T.F.chi i j)))
        (rootWedgePhysicalOutput (n:=n) univ) (rootWedgeDyadicRadius (b*T.F.r i j) d)
        (fun y:S=>rootWedgeNormalExt (Q.M i) (Q.c i) y)
        (fun y:S=>actualProductAlphaVector T A i hi j l y))≤E₀):
    let Q:=P.filtered hn
    (∑j∈T.F.I i,∑m:J,∫⁻x,ENNReal.ofReal (rootWedgeSquared
        (wedgeActualNormal (Q.M i) (Q.c i) (weight j) (b*T.F.r i j) (k j) (g j m) x)
        (actualProductAlphaVector T A i hi j l x))∂sphereVolume n)
      ≤12*(ENNReal.ofReal ((D*2^n)^2*B₁^2*(C₂*Q.σ i/Q.κ i)*b)*E₀):=by
  intro Q
  have hκ:0<Q.κ i:=P.hκ i
  let R:=↥(T.F.I i)
  letI:MeasurableSpace R:=⊤
  letI:MeasurableSingletonClass R:=⟨fun _=>by trivial⟩
  letI:MeasurableSpace J:=⊤
  letI:MeasurableSingletonClass J:=⟨fun _=>by trivial⟩
  let Src(r:R):Set V:=support (T.F.chi i r.val)
  let v(r:R):V→V:=actualProductAlphaVector T A i hi r.val l
  have hSrc(r:R):MeasurableSet (Src r):=((measurableSet_eq_fun (T.F.chi_measurable i r.val hLc) measurable_const)).compl
  let σ:=C₂*Q.σ i/Q.κ i
  have hσ:0≤σ:=by have hσ0:=Q.hσ i;dsimp[σ];positivity
  have hPr(d:ℕ):∑r:R,ENNReal.ofReal (1:ℝ)*rootWedgeProjectedEnergy n
      (rootWedgePhysicalSource (Q.M i) (Src r)) (rootWedgePhysicalOutput (n:=n) univ)
      (rootWedgeDyadicRadius (b*T.F.r i r.val) d) (fun y:S=>rootWedgeNormalExt (Q.M i) (Q.c i) y) (fun y:S=>v r y)≤E₀:=by
    simp only[ENNReal.ofReal_one,one_mul,Src,v]
    rw[Finset.sum_coe_sort (T.F.I i) (fun j:ℤ=>rootWedgeProjectedEnergy n
        (rootWedgePhysicalSource (Q.M i) (support (T.F.chi i j)))
        (rootWedgePhysicalOutput (n:=n) univ) (rootWedgeDyadicRadius (b*T.F.r i j) d)
        (fun y:S=>rootWedgeNormalExt (Q.M i) (Q.c i) y) (fun y:S=>actualProductAlphaVector T A i hi j l y))]
    exact hProj d
  have hN:=actualProduct_wedge_measurable_grouped_normal (Q.hM i) (Q.hc i) Src hSrc (fun r m=>g r.val m)
    (fun r m=>hg r.val m) (fun r m y hy hnot=>hSupport r.val r.property m y hy (notMem_support.mp hnot)) B₁ hB₁
    (fun r y hy=>hList r.val r.property y hy)
    v (fun r=>actualProduct_alpha_vector_measurable T hLc A i hi r.val l) (fun r x hx=>(actualProduct_alpha_vector_properties T A i hi r.val l).2.2.1 x hx)
    (fun r=>T.F.r i r.val) (fun r=>weight r.val) (fun _=>1) (fun r=>(T.F.scale i r.val r.property).1)
    (fun r=>hweight r.val r.property) (fun _=>zero_le_one)
    σ b D hσ hb hD (fun r=>htπ r.val r.property) (fun r=>k r.val) (fun r=>hI r.val r.property)
    (fun r=>hDeriv r.val r.property) (fun r z h hh hle=>by rw[one_mul];exact hRow r.val r.property z h hh hle)
    E₀ hPr
  rw[Fintype.sum_prod_type] at hN
  change (∑r:R,∑m:J,∫⁻x,ENNReal.ofReal (rootWedgeSquared
        (wedgeActualNormal (Q.M i) (Q.c i) (weight r.val) (b*T.F.r i r.val) (k r.val) (g r.val m) x)
        (actualProductAlphaVector T A i hi r.val l x))∂sphereVolume n)≤_ at hN
  rwa[Finset.sum_coe_sort (T.F.I i) (fun j:ℤ=>∑m:J,∫⁻x,ENNReal.ofReal (rootWedgeSquared
        (wedgeActualNormal (Q.M i) (Q.c i) (weight j) (b*T.F.r i j) (k j) (g j m) x)
        (actualProductAlphaVector T A i hi j l x))∂sphereVolume n)] at hN

end YauGap.Hodge
