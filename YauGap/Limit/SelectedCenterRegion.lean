module
public import YauGap.Limit.SelectedCenterMass
public import YauGap.Limit.ActualCenterContactSupport

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Normalization Hodge Intrinsic
  YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}

/-- The literal §4.5 region data on one of the already selected surfaces.
Every trace and chamber is on this same indexed physical configuration. -/
structure ActualSelectedCenter (P:SelectedPhysicalData M hM)(hn:0<n)
    (K Λ c₀ δ B:ℝ)(i:ℕ) where
  t : ℝ
  threshold : t∈Ioo (1/24:ℝ) (1/16)
  v : E (n+2)→ℝ
  F : E (n+2)→ℝ
  g : E (n+2)→ℝ
  z : E (n+2)→ℝ
  hF : ContDiff ℝ ∞ F
  hg : ContDiff ℝ ∞ g
  hz : ContDiff ℝ ∞ z
  Z : ActualChamberExtension ((P.filtered hn).hM i) ((P.filtered hn).hc i) z hz
  continuous_v : ContinuousOn v ((P.filtered hn).M i)
  range_v : ∀q∈(P.filtered hn).M i,v q∈Icc (0:ℝ) 1
  inside_v : ∀q∈{x|(P.filtered hn).f i x<t},v q=F q
  outside_v : ∀q∉{x|(P.filtered hn).f i x<t},v q=0
  equation_v : ∀U X,Patch ((P.filtered hn).M i) U X→∀y∈U,
    (P.filtered hn).f i (X y)<t → localLaplacian X (v∘X) y=Λ*(v (X y)-1)
  cost_v : (∫q in {x|(P.filtered hn).f i x<t},(1-v q)^2∂(P.filtered hn).area i)<c₀/64
  grad_v : (∫q in {x|(P.filtered hn).f i x<t},‖surfaceGradient ((P.filtered hn).M i) F q‖^2
    ∂(P.filtered hn).area i)≤B
  g_eq : ∀q∈(P.filtered hn).M i,g q=1-Real.smoothTransition (4*(v q-1/2))
  range_g : ∀q∈(P.filtered hn).M i,g q∈Icc (0:ℝ) 1
  resolvent_z : surfaceL2 ((P.filtered hn).hM i) z hz.continuous=
    fullP ((P.filtered hn).hM i) (1024*P.σ i/P.κ i)
      (surfaceL2 ((P.filtered hn).hM i) g hg.continuous)
  range_Z : ∀q∈unitSphere n,Z.value q∈Icc (0:ℝ) 1
  mass_z : P.κ i*‖surfaceL2 ((P.filtered hn).hM i) z hz.continuous‖^2≤B
  grad_z : P.κ i*‖surfaceGradientL2 ((P.filtered hn).hM i) z (hz.of_le (by simp))‖^2≤B
  hess_Z : P.σ i*(∫q,glueSphereRegions ((P.filtered hn).M i) ((P.filtered hn).c i)
    (sphereHessianSquared∘radialExtension∘Z.chambers) q∂sphereVolume n)≤B
  retained_mass : c₀/2≤((P.filtered hn).area i).real (selectedCenterSet P hn K i∩{q|z q≤1-δ})

namespace ActualSelectedCenter

variable {P:SelectedPhysicalData M hM}{hn:0<n}{K Λ c₀ δ B:ℝ}{i:ℕ}
  (D:ActualSelectedCenter P hn K Λ c₀ δ B i)

def region : Set (E (n+2)):=selectedCenterSet P hn K i∩{q|D.z q≤1-δ}

theorem region_measurable:MeasurableSet D.region:=
  (selectedCenterSet_measurable P hn K i).inter (measurableSet_le D.hz.continuous.measurable measurable_const)

theorem region_subset_surface:D.region⊆(P.filtered hn).M i:=fun q hq=>hq.1.1

theorem region_retained_mass:c₀/2≤((P.filtered hn).area i).real D.region:=D.retained_mass

theorem region_margin {q:E (n+2)}(hq:q∈D.region):
    ((P.filtered hn).B i).value q∈Icc (3/4:ℝ) (9/4)∧
    (selectedPositiveH P hn i).value q≤K ∧ D.Z.value q≤1-δ:=by
  have hx:=D.region_subset_surface hq
  exact ⟨by rw[((P.filtered hn).B i).eqOn_value hx];exact hq.1.2.1,
    hq.1.2.2,by rw[D.Z.eqOn_value hx];exact hq.2⟩

theorem g_eq_one {q:E (n+2)}(hq:q∈(P.filtered hn).M i)(hv:D.v q≤1/2):D.g q=1:=by
  rw[D.g_eq q hq,Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]

end ActualSelectedCenter

/-- The same actual selected sequence has the full §4.5 retained-center
construction, under only the already isolated intrinsic narrow-band
energy estimate. No new subsequence or global L² norm is chosen.
Its outstanding band input is the separate actual §3 band estimate. -/
theorem exists_selected_center_region (P:SelectedPhysicalData M hM)(hn:0<n)
    {W₁:ℝ}(hW₁:0≤W₁)
    (hBand:∀ᶠ i in atTop,(∫q in {q|(P.filtered hn).f i q∈Icc (1/24:ℝ) (1/16)},
      ‖surfaceGradient ((P.filtered hn).M i) ((P.filtered hn).f i) q‖^2∂(P.filtered hn).area i)≤W₁):
    ∃K Λ c₀ δ B:ℝ,0<K∧1≤Λ∧0<c₀∧0<δ∧0≤B∧
      ∀ᶠ i in atTop,Nonempty (ActualSelectedCenter P hn K Λ c₀ δ B i):=by
  let Q:=P.filtered hn
  obtain ⟨K,hK,hMass⟩:=selectedCenterSet_mass P hn
  obtain ⟨Q₂,hQ₂,hMassUpper⟩:=selectedFilter_low_band_mass P hn
  obtain ⟨W,hW,hTail⟩:=selectedFilter_tail P hn (n+8) (n+8) (n+8) (1/4) (by norm_num)
  have hRef:=selectedFilter_reflection_zero P hn (p:=n+8) (a:=n+8) (b:=n+8) (by omega)
  obtain ⟨Λ,c₀,δ,B,hΛ,hc₀,hδ,hB,hCenter⟩:=uniform_actual_center_region
    (q:=1/16) (Q:=Q₂) (W:=W) (Q₁:=Q₂) (W₁:=W₁) (Q₂:=Q₂)
    (by norm_num) hQ₂.le hW.le hQ₂.le hW₁ hQ₂.le
  refine ⟨K,Λ,c₀,δ,B,hK,hΛ,hc₀,hδ,hB,?_⟩
  filter_upwards[hMass,hBand,hRef.eventually_lt_const (show 0<(1/16:ℝ)/16384 by norm_num)] with i hi hBand' hRef'
  let μ:=Q.area i
  letI:IsFiniteMeasure μ:=Q.area_finite i
  let C:=selectedCenterSet P hn K i
  have hC:MeasurableSet C:=selectedCenterSet_measurable P hn K i
  have hLower:C⊆{q|(1/24:ℝ)≤Q.f i q}:=fun q hq=>show (1/24:ℝ)≤Q.f i q from (by linarith[(show Q.f i q∈Icc (3/4:ℝ) (9/4) from hq.2.1).1])
  have hUp:μ.real C≤Q₂:=(measureReal_mono hLower (measure_ne_top _ _)).trans (hMassUpper i)
  have hSub:{q|Q.f i q∈Icc (1/24:ℝ) (1/16)}⊆{q|(1/24:ℝ)≤Q.f i q}:=fun q hq=>
    (show Q.f i q∈Icc (1/24:ℝ) (1/16) from hq).1
  have hQb:μ.real {q|Q.f i q∈Icc (1/24:ℝ) (1/16)}≤Q₂:=
    (measureReal_mono hSub (measure_ne_top _ _)).trans (hMassUpper i)
  have hCval:∀q∈C,Q.f i q≤9/4:=fun q hq=>hq.2.1.2
  -- n>0 permits the exact intrinsic regularity theorem in dimension d+1.
  cases n with
  | zero=>omega
  | succ d=>
    obtain ⟨t,ht,v,F,g,z,hg,hz,A,hv,hF,hRange,hIn,hOut,hEq,hErr,hGrad,hgEq,hgRange,hP,hZ,hMassz,hGradz,hHess,hRet⟩:=
      hCenter (Q.hM i) (Q.hc i) (Q.hf i) (P.hκ i) (P.hσ i) hC hi hUp hCval hRef'.le
        (hTail i) hQb hBand' (hMassUpper i)
    exact ⟨⟨t,ht,v,F,g,z,hF,hg,hz,A,hv,hRange,hIn,hOut,hEq,hErr,hGrad,hgEq,hgRange,hP,hZ,
      hMassz,hGradz,hHess,hRet⟩⟩

end YauGap.Limit
