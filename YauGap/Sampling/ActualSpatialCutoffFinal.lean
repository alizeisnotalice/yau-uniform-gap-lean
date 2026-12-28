module

public import YauGap.Sampling.ActualSpatialCutoffFamilyEnergy
public import YauGap.Sampling.ActualSpatialCutoffOverlap
public import YauGap.Sampling.LocalGreenLocalValueLipschitzGradient

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Contacts YauGap.Normalization YauGap.Harmonic
variable {n:ℕ} {M:Set (E (n+2))}

theorem actualSpatial_radial_gradient_bound {x:E (n+2)} (hx:‖x‖=1)
    (f:E (n+2)→ℝ) {L:ℝ} (hL:0≤L)
    (hLip:∀y∈unitSphere n,|f y-f x|≤L*dist y x):
    ‖gradient (radialExtension f) x‖≤2*L := by
  have hNear:∀ᶠ y in 𝓝 x,y∈ball x (1/2:ℝ):=ball_mem_nhds _ (by norm_num)
  have hLip':∀ᶠ y in 𝓝 x,‖radialExtension f y-radialExtension f x‖≤(2*L)*‖y-x‖:=by
    filter_upwards[hNear] with y hy
    have hy0:y≠0:=by
      intro h
      have hd:=mem_ball.mp hy
      rw[h,dist_zero_left,hx] at hd
      norm_num at hd
    have hr:=localChord_radialRetraction_bound hx hy0
    have hNorm:=localChord_radialRetraction_norm hy0
    rw[radialExtension_eq_on_unit f hx,radialExtension,Function.comp_apply,Real.norm_eq_abs]
    exact (hLip _ hNorm).trans (by rw[dist_eq_norm];nlinarith [mul_le_mul_of_nonneg_left hr hL])
  rw[gradient,LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lip' ℝ (by positivity : 0≤2*L) hLip'

variable {Ms:ℕ→Set (E (n+2))} {hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs} {hn:0<n} {K Λ c₀ δ B cap θ:ℝ} {L:ℝ≥0}

/-- The original contact distance, exact selected spatial family, and
genuine contact geometry on the same indexed physical surfaces. -/
structure ActualSpatialContactFamily (G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L)
    (a C Lc ε:ℝ) where
  F : ActualSpatialCutoffFamily G a C Lc ε
  lower : ∀i (hi:G.N≤ i),∀x∈(G.D i hi).widerRegion (G.H i),
    a*(P.filtered hn).radius cap i x≤Contacts.distance ((P.filtered hn).M i) (G.D i hi).v Lc x
  upper : ∀i (hi:G.N≤ i),∀x∈(G.D i hi).widerRegion (G.H i),
    (P.filtered hn).radius cap i x<cap→(P.filtered hn).radius cap i x<ε→
    Contacts.distance ((P.filtered hn).M i) (G.D i hi).v Lc x≤C*(P.filtered hn).radius cap i x
  regular : ∀i (hi:G.N≤ i),∀U X,Patch ((P.filtered hn).M i) U X→∀z∈U,0<(G.D i hi).v (X z)→
    ContDiffAt ℝ ∞ ((G.D i hi).v∘X) z∧-Λ≤localLaplacian X ((G.D i hi).v∘X) z
  R : ∀i (hi:G.N≤ i),Set (E (n+2))
  open_R : ∀i hi,IsOpen (R i hi)
  trace_R : ∀i hi,R i hi∩unitSphere n=(G.D i hi).widerRegion (G.H i)∩
    {x|0<F.Ddist i x∧F.Ddist i x<a*min cap ε}
  contacts : ∀i hi,∀x∈R i hi∩unitSphere n,0<F.Ddist i x∧
     ∃y∈(P.filtered hn).M i,1/4<(G.D i hi).v y∧F.Ddist i x=cost (G.D i hi).v Lc x y∧dist x y≤1

theorem actualSpatial_contact_family_allcaps (hn:2≤n) {K δ:ℝ} (hK:0<K) (hδ:0<δ):
    ∃a C Lc ε:ℝ,0<a∧0<C∧0<Lc∧0<ε∧
      ∀{Ms:ℕ→Set (E (n+2))} {hMs:∀i,Hypersurface (Ms i)}
      (P:SelectedPhysicalData Ms hMs) {Λ c₀ B θ:ℝ} {L:ℝ≥0}
      (hΛ:0≤Λ) {cap:ℝ} (hcap:0<cap) (hcap1:cap≤1)
      (G:SelectedAccessibleGeometry P (show 0<n by omega) K Λ c₀ δ B cap θ L),
      Nonempty (ActualSpatialContactFamily G a C Lc ε):=by
  obtain ⟨a,C,Lc,ε,ha,hC,hLc,hε,hContact⟩:=uniform_selected_wider_contact_region hn hK hδ
  refine ⟨a,C,Lc,ε,ha,hC,hLc,hε,?_⟩
  intro Ms hMs P Λ c₀ B θ L hΛ cap hcap hcap1 G
  let Q:=P.filtered (show 0<n by omega)
  have H (i:ℕ) (hi:G.N≤ i):=
    hContact P hΛ (G.D i hi) (G.H i) hcap hcap1 (G.competitor i hi)
  have hLower (i:ℕ) (hi:G.N≤ i):∀x∈(G.D i hi).widerRegion (G.H i),a*Q.radius cap i x≤
    Contacts.distance (Q.M i) (G.D i hi).v Lc x:=(H i hi).1
  obtain ⟨F⟩:=actualSpatial_family_exists hn P G ha hC hε hcap hcap1 hLower
  have HR (i:ℕ) (hi:G.N≤ i) := (H i hi).2.2.2.2.2
  choose R hR hTrace hPts using HR
  have hTrace' (i:ℕ) (hi:G.N≤ i) : R i hi∩unitSphere n=(G.D i hi).widerRegion (G.H i)∩
      {x|0<F.Ddist i x∧F.Ddist i x<a*min cap ε}:=by
    simp only[ActualSpatialCutoffFamily.Ddist,dite_eq_left hi];exact hTrace i hi
  refine ⟨{
    F:=F
    lower:=hLower
    upper:=fun i hi=>(H i hi).2.1
    regular:=fun i hi=>(H i hi).2.2.2.2.1
    R:=R
    open_R:=hR
    trace_R:=hTrace'
    contacts:=?_}⟩
  intro i hi x hx
  obtain ⟨hpos,hUp,y,hy,hv,heq,hDist⟩:=hPts i hi x hx
  simp only[ActualSpatialCutoffFamily.Ddist,dite_eq_left hi]
  exact ⟨hpos,y,hy,hv,heq,hDist⟩

namespace ActualSpatialContactFamily
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L} {a C Lc ε:ℝ}
  (T:ActualSpatialContactFamily G a C Lc ε)

theorem lower_Ddist (i:ℕ) (hi:G.N≤ i) :
    ∀x∈(G.D i hi).widerRegion (G.H i),a*(P.filtered hn).radius cap i x≤T.F.Ddist i x:=by
  simp only[ActualSpatialCutoffFamily.Ddist,dite_eq_left hi];exact T.lower i hi

theorem upper_Ddist (i:ℕ) (hi:G.N≤ i) :
    ∀x∈(G.D i hi).widerRegion (G.H i),
    (P.filtered hn).radius cap i x<cap→(P.filtered hn).radius cap i x<ε→
    T.F.Ddist i x≤C*(P.filtered hn).radius cap i x:=by
  simp only[ActualSpatialCutoffFamily.Ddist,dite_eq_left hi];exact T.upper i hi

theorem actualSpatial_contact_family_energy (hn2:2≤n) (ha:0<a) (hK:0<K) (hδ:0<δ)
    (hcap:0<cap) (hε:0<ε) (hLc:0<Lc) (hΛ:0≤Λ) (hB:0≤B):
    ∃W>0,∀i (hi:G.N≤ i),let Q:=P.filtered hn
      let μ:=Q.area i
      (∀j∈T.F.I i,Integrable (fun x=>‖intrinsicTraceGradient (Q.M i) (T.F.chi i j) x‖^2) μ∧
        Integrable (fun x=>‖intrinsicTraceGradient (Q.M i) (T.F.Aroot i j) x‖^2) μ)∧
      (∑j∈T.F.I i,∫x,‖intrinsicTraceGradient (Q.M i) (T.F.chi i j) x‖^2∂μ)≤W∧
      (∑j∈T.F.I i,∫x,‖intrinsicTraceGradient (Q.M i) (T.F.Aroot i j) x‖^2∂μ)≤W∧
      ∀ᵐ x∂μ,∀j∈T.F.I i,‖intrinsicTraceGradient (Q.M i) (T.F.A i j) x‖=
        2*Real.sqrt (T.F.A i j x)*‖intrinsicTraceGradient (Q.M i) (T.F.Aroot i j) x‖ :=by
  obtain ⟨A,hA,hLog⟩:=actualSpatial_family_log_energy hn2 hK hδ ha hLc hε hcap P (C:=C)
  obtain ⟨C₁,hC₁,hEn⟩:=T.F.actualSpatial_family_energy ha hK hδ hcap hε hLc hB
  let W₀:=A*(1+Λ+B)^2
  have hW₀:0≤W₀:=by positivity
  refine ⟨C₁*(1+B+W₀),by positivity,?_⟩
  intro i hi Q μ
  have hLogI:=hLog hΛ hB G T.F i hi (T.regular i hi) (T.R i hi) (T.open_R i hi)
    (T.trace_R i hi) (T.contacts i hi)
  exact hEn i hi hLogI.1 W₀ hW₀ hLogI.2

end ActualSpatialContactFamily
end YauGap.Sampling
