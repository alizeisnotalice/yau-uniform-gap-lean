module
public import YauGap.Limit.ActualRotationSpatialSamplingReceiver

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators NNReal
open MeasureTheory Set Filter Metric Function Finset
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Contacts Normalization Rotation Hodge
  YauGap.Normal YauGap.Frequency
open MeasureTheory.Measure

variable {n:ℕ}{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}

/-- One actual selected spatial sampling frame. Its P, D, H, C, χ, A
and finite scale list all come from the single original selected family,
and the density cap was chosen only after the fixed local constants and
relative neighborhood. The earlier genuine contradiction is recorded
as its actual theorem, not a new mathematical hypothesis. -/
structure ActualSelectedSamplingFrame (P:SelectedPhysicalData M hM)(hn:2≤n) where
  K : ℝ
  Λ : ℝ
  c₀ : ℝ
  δ : ℝ
  B : ℝ
  θ : ℝ
  L : ℝ≥0
  cap : ℝ
  a : ℝ
  C : ℝ
  Lc : ℝ
  ε : ℝ
  Kpos : 0<K
  Λone : 1≤Λ
  c₀pos : 0<c₀
  δpos : 0<δ
  Bnonneg : 0≤B
  θpos : 0<θ
  θsmall : 20*θ≤1/4
  θL : 40*θ*(L:ℝ)≤1/4
  θgate : θ≤actualSpatialThetaBound n K δ L
  cap_pos : 0<cap
  cap_small : cap≤1/3
  a_pos : 0<a
  Cpos : 0<C
  Lcpos : 0<Lc
  εpos : 0<ε
  G : SelectedAccessibleGeometry P (show 0<n by omega) K Λ c₀ δ B cap θ L
  F : ActualSpatialCutoffFamily G a C Lc ε
  contactLower : ∀i (hi:G.N ≤ i),∀x∈(G.D i hi).widerRegion (G.H i),
    a*(P.filtered (show 0<n by omega)).radius cap i x≤
      Contacts.distance ((P.filtered (show 0<n by omega)).M i) (G.D i hi).v Lc x
  contactUpper : ∀i (hi:G.N ≤ i),∀x∈(G.D i hi).widerRegion (G.H i),
    (P.filtered (show 0<n by omega)).radius cap i x<cap→
    (P.filtered (show 0<n by omega)).radius cap i x<ε→
    Contacts.distance ((P.filtered (show 0<n by omega)).M i) (G.D i hi).v Lc x≤
      C*(P.filtered (show 0<n by omega)).radius cap i x
  contactLipschitz : ∀i (hi:G.N ≤ i),
    let DD:=Contacts.distance ((P.filtered (show 0<n by omega)).M i) (G.D i hi).v Lc
    Continuous DD∧∀x y,|DD x-DD y|≤Real.exp Lc*dist x y
  contactSmooth : ∀i (hi:G.N ≤ i),∀U X,Patch ((P.filtered (show 0<n by omega)).M i) U X →
    ∀z∈U,0<(G.D i hi).v (X z)→
      ContDiffAt ℝ ∞ ((G.D i hi).v∘X) z∧-Λ≤localLaplacian X ((G.D i hi).v∘X) z
  contactRegion : ∀i (hi:G.N ≤ i),
    let Q:=P.filtered (show 0<n by omega)
    let D:=G.D i hi
    let DD:=Contacts.distance (Q.M i) D.v Lc
    ∃R:Set (E (n+2)),IsOpen R∧
      R∩unitSphere n=D.widerRegion (G.H i)∩{x|0<DD x∧DD x<a*min cap ε}∧
      ∀x∈R∩unitSphere n,0<DD x∧DD x≤C*Q.radius cap i x∧
        ∃y∈Q.M i,1/4<D.v y∧DD x=cost D.v Lc x y∧dist x y≤1
  false_of_bad : ActualRotationBadSets G.base→False

/-- All selections before rotation are unconditionally available from
the actual normalized P. The cap follows the genuine final
dimensional smallness threshold; the dyadic family is constructed
only after that choice, with the correct same D and H. -/
theorem exists_actual_selected_sampling_frame (P:SelectedPhysicalData M hM)(hn:2≤n):
    Nonempty (ActualSelectedSamplingFrame P hn):=by
  let bnd:ℝ→ℝ→ℝ→ℝ→ℝ→ℝ≥0→ℝ:=fun K Λ c₀ δ B L=>actualSpatialThetaBound n K δ L
  have hbnd:∀K Λ c₀ δ B L,0<K→1≤Λ→0<c₀→0<δ→0≤B→0<bnd K Λ c₀ δ B L:=
    fun K Λ c₀ δ B L hK _ _ hδ _=>actualSpatialThetaBound_pos n hK hδ L
  obtain ⟨K,Λ,c₀,δ,B,θ,L,hK,hΛ,hc₀,hδ,hB,hθ,hθs,hθL,hθb,hGeometry⟩:=
    exists_selected_accessible_geometry_bounded_theta P hn bnd hbnd
  obtain ⟨a,C,Lc,ε,ha,hC,hLc,hε,hContact⟩:=uniform_selected_wider_contact_region hn hK hδ
  obtain ⟨cap,hcap,hcapSmall,hContradict⟩:=no_actual_accessible_with_rotation
    (show 0<n by omega) hθ hθs L hθL
  have hcap1:cap≤1:=hcapSmall.trans (by norm_num)
  obtain ⟨G⟩:=hGeometry cap hcap hcap1
  have hData (i:ℕ)(hi:G.N≤ i):=
    hContact P (show 0≤Λ by linarith) (G.D i hi) (G.H i) hcap hcap1 (G.competitor i hi)
  have hLower (i:ℕ)(hi:G.N≤ i):= (hData i hi).1
  have hUpper (i:ℕ)(hi:G.N≤ i):= (hData i hi).2.1
  obtain ⟨F⟩:=actualSpatial_family_exists hn P G ha hC hε hcap hcap1 hLower
  exact ⟨{
    K:=K,Λ:=Λ,c₀:=c₀,δ:=δ,B:=B,θ:=θ,L:=L,cap:=cap,a:=a,C:=C,Lc:=Lc,ε:=ε
    Kpos:=hK
    Λone:=hΛ
    c₀pos:=hc₀
    δpos:=hδ
    Bnonneg:=hB
    θpos:=hθ
    θsmall:=hθs
    θL:=hθL
    θgate:=hθb
    cap_pos:=hcap
    cap_small:=hcapSmall
    a_pos:=ha
    Cpos:=hC
    Lcpos:=hLc
    εpos:=hε
    G:=G
    F:=F
    contactLower:=hLower
    contactUpper:=hUpper
    contactLipschitz:=fun i hi=>⟨(hData i hi).2.2.1,(hData i hi).2.2.2.1⟩
    contactSmooth:=fun i hi=>(hData i hi).2.2.2.2.1
    contactRegion:=fun i hi=>(hData i hi).2.2.2.2.2
    false_of_bad:=hContradict cap hcap le_rfl (P.filtered (show 0<n by omega)) G.base
  }⟩

end YauGap.Limit
