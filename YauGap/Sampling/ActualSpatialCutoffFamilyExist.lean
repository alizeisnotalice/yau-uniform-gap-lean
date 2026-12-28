module

public import YauGap.Sampling.ActualSpatialCutoffFamily

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Contacts YauGap.Normalization YauGap.Harmonic
variable {n:ℕ} {M:ℕ→Set (E (n+2))} {hM:∀i,Hypersurface (M i)}
variable {K Λ c₀ δ B cap θ:ℝ} {L:ℝ≥0}

theorem actualSpatial_family_exists (hn:2≤n)
    (P:SelectedPhysicalData M hM)
    (G:SelectedAccessibleGeometry P (show 0<n by omega) K Λ c₀ δ B cap θ L)
    {a C Lc ε:ℝ} (ha:0<a) (hC:0<C) (hε:0<ε) (hcap:0<cap) (hcap1:cap≤1)
    (hLower:∀i (hi:G.N≤ i),∀x∈(G.D i hi).widerRegion (G.H i),
      a*(P.filtered (show 0<n by omega)).radius cap i x≤
        Contacts.distance ((P.filtered (show 0<n by omega)).M i) (G.D i hi).v Lc x):
    Nonempty (ActualSpatialCutoffFamily G a C Lc ε):=by
  let Q:=P.filtered (show 0<n by omega)
  let t₀:=min (cap/2) (min (ε/2) (min (1/(4*C)) (a*min cap ε/(64*C))))
  have ht₀:0<t₀:=lt_min (half_pos hcap) (lt_min (half_pos hε)
    (lt_min (by positivity) (div_pos (mul_pos ha (lt_min hcap hε)) (by positivity))))
  obtain ⟨u,hu,hU,hMass⟩:=actualSpatial_slow_radius Q hcap ht₀ P.sigma_zero
  have hcapu (i:ℕ):u i<cap:=(hu i).2.trans_lt (by dsimp [t₀]; linarith [min_le_left (cap/2) (min (ε/2) (min (1/(4*C)) (a*min cap ε/(64*C))))])
  have hεu (i:ℕ):u i<ε:=(hu i).2.trans_lt (by
    dsimp [t₀];linarith [(min_le_right (cap/2) _).trans (min_le_left (ε/2) (min (1/(4*C)) (a*min cap ε/(64*C))))])
  let U:=fun i=>4*C*u i
  have hUp (i:ℕ):0<U i:=mul_pos (by positivity) (hu i).1
  have hU1 (i:ℕ):U i≤1:=by
    have hh : u i≤1/(4*C):=(hu i).2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hh':u i*(4*C)≤1:=(le_div_iff₀ (by positivity : 0<4*C)).mp hh
    dsimp [U];nlinarith
  have hU2 (i:ℕ):16*U i≤a*min cap ε:=by
    have hh : u i≤a*min cap ε/(64*C):=(hu i).2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hh':u i*(64*C)≤a*min cap ε:=(le_div_iff₀ (by positivity : 0<64*C)).mp hh
    dsimp [U];nlinarith
  have hA (i:ℕ):∃m>0,∀x∈unitSphere n,m≤Q.radius cap i x:=by
    obtain ⟨m,hm,h⟩:=physicalDensityRadius_positive (Q.hM i) (show 0<n by omega) (Q.κ i) (Q.hσ i) hcap hcap1
    exact ⟨m,hm,fun x hx=>(h x hx).1⟩
  choose m hm hMlower using hA
  let lo:=fun i=>min (a*m i/2) (U i/2)
  have hlo (i:ℕ):0<lo i:=lt_min (half_pos (mul_pos ha (hm i))) (half_pos (hUp i))
  refine ⟨{
    u:=u
    lower:=lo
    upper:=U
    u_pos:=fun i=>(hu i).1
    u_small:=fun i=>⟨hcapu i,hεu i⟩
    u_zero:=hU
    tail:=hMass
    lower_pos:=hlo
    lower_le:=fun i=>min_le_right _ _
    upper_eq:=fun i=>rfl
    upper_one:=hU1
    upper_small:=hU2
    lower_contact:=?_}⟩
  intro i hi x hx
  have hh:=hMlower i x hx.1
  have hd:=hLower i hi x hx
  exact (min_le_left _ _).trans_lt ((by linarith [mul_pos ha (hm i)] : a*m i/2<a*m i).trans_le
    ((mul_le_mul_of_nonneg_left hh ha.le).trans hd))

namespace ActualSpatialCutoffFamily
variable {P:SelectedPhysicalData M hM} {hn:0<n}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L} {a C Lc ε:ℝ}
    (F:ActualSpatialCutoffFamily G a C Lc ε)

theorem actualSpatial_family_plateau
    (hK:0<K) (hδ:0<δ) (hcap:0<cap) (hcap1:cap≤1)
    (hθ:0<θ) (hθs:20*θ≤1/4) (hθb:θ≤actualSpatialThetaBound n K δ L)
    (hUpper:∀i (hi:G.N≤ i),∀x∈(G.D i hi).widerRegion (G.H i),
        (P.filtered hn).radius cap i x<cap→(P.filtered hn).radius cap i x<ε→
        Contacts.distance ((P.filtered hn).M i) (G.D i hi).v Lc x≤C*(P.filtered hn).radius cap i x)
    (hC:0<C) :
    ∀ᶠ i in atTop,∀y∈(P.filtered hn).M i,
      y∈actualAccessiblePatch G.base i→(P.filtered hn).radius cap i y<F.u i→
      ∑j∈F.I i,F.chi i j y^2=1 := by
  filter_upwards [eventually_ge_atTop G.N] with i hi
  intro y hyM hy hd
  let Q:=P.filtered hn
  let D:=G.D i hi
  have hyS := (Q.hM i).2.2.1 y hyM
  obtain ⟨x,h⟩:=mem_iUnion.mp hy
  obtain ⟨hx,hyB⟩:=mem_iUnion.mp h
  have hS:=actualSpatial_selectedPlateau P hn G hK hδ hcap hcap1 hθ hθs hθb i hi x hx y ⟨hyB,hyS⟩
  have hyW:y∈D.widerRegion (G.H i):=by
    refine ⟨hyS,(actualSpatialScores_outer hK hδ).mp ?_⟩
    exact fun j=>(hS j).trans_lt (by norm_num)
  have hLow:=F.lower_contact i hi y hyW
  have hUp:=hUpper i hi y hyW (hd.trans (F.u_small i).1) (hd.trans (F.u_small i).2)
  have h4 : Contacts.distance (Q.M i) D.v Lc y≤F.upper i/4:=by
    rw [F.upper_eq i]
    nlinarith [mul_le_mul_of_nonneg_left hd.le hC.le]
  have hT : F.t i y=actualSpatialLog (Contacts.distance (Q.M i) D.v Lc y):=by
    unfold t Ddist
    simp only [dite_eq_left hi]
    rw [max_eq_right hLow.le]
  simp only [I,ite_eq_left hi,chi,dite_eq_left hi,hT]
  exact actualSpatialChi_physical_partition (F.lower_pos i) hLow.le h4 hS

theorem actualSpatial_family_compare (ha:0<a) (hC:0<C)
    (hK:0<K) (hδ:0<δ) (hcap:0<cap) (hcap1:cap≤1)
    (hθ:0<θ) (hθs:20*θ≤1/4) (hθb:θ≤actualSpatialThetaBound n K δ L)
    (hLower:∀i (hi:G.N≤ i),∀x∈(G.D i hi).widerRegion (G.H i),
      a*(P.filtered hn).radius cap i x≤Contacts.distance ((P.filtered hn).M i) (G.D i hi).v Lc x)
    (hUpper:∀i (hi:G.N≤ i),∀x∈(G.D i hi).widerRegion (G.H i),
        (P.filtered hn).radius cap i x<cap→(P.filtered hn).radius cap i x<ε→
        Contacts.distance ((P.filtered hn).M i) (G.D i hi).v Lc x≤C*(P.filtered hn).radius cap i x) :
    let Kscale:=1+2/a+2*C
    1≤Kscale∧∀ᶠ i in atTop,∀y∈(P.filtered hn).M i,
      y∈actualAccessiblePatch G.base i→(P.filtered hn).radius cap i y<F.u i→
      ∀j∈F.I i,F.chi i j y≠0→(P.filtered hn).radius cap i y≤Kscale*F.r i j∧
        F.r i j≤Kscale*(P.filtered hn).radius cap i y := by
  let Kscale:=1+2/a+2*C
  change 1≤Kscale∧_
  refine ⟨by dsimp [Kscale];linarith [show 0≤2/a by positivity,hC.le],?_⟩
  filter_upwards [eventually_ge_atTop G.N] with i hi
  intro y hyM hy hd j hj hc
  let Q:=P.filtered hn
  let d:=Q.radius cap i y
  let DD:=Contacts.distance (Q.M i) (G.D i hi).v Lc y
  have hyS := (Q.hM i).2.2.1 y hyM
  obtain ⟨x,h⟩:=mem_iUnion.mp hy
  obtain ⟨hx,hyB⟩:=mem_iUnion.mp h
  have hS:=actualSpatial_selectedPlateau P hn G hK hδ hcap hcap1 hθ hθs hθb i hi x hx y ⟨hyB,hyS⟩
  have hyW:y∈(G.D i hi).widerRegion (G.H i):=
    ⟨hyS,(actualSpatialScores_outer hK hδ).mp (fun j=>(hS j).trans_lt (by norm_num))⟩
  have hLow:=F.lower_contact i hi y hyW
  have hDpos:0<DD:=(F.lower_pos i).trans hLow
  have hDlower:=hLower i hi y hyW
  have hDupper:=hUpper i hi y hyW (hd.trans (F.u_small i).1) (hd.trans (F.u_small i).2)
  have hT : F.t i y=actualSpatialLog DD:=by
    unfold t Ddist
    simp only [dite_eq_left hi]
    rw [max_eq_right hLow.le]
  unfold chi at hc
  simp only [dite_eq_left hi,hT,actualSpatialChi] at hc
  have hRad:=actualSpatialRho_radius hDpos (right_ne_zero_of_mul hc)
  have hjpos:0<F.r i j:=(F.scale i j hj).1
  have hdpos:0<d:=by
    have h:(0:ℝ)<C*d:=hDpos.trans_le hDupper
    exact pos_of_mul_pos_right h hC.le
  change d≤Kscale*F.r i j∧F.r i j≤Kscale*d
  constructor
  · have h1:d≤(2/a)*F.r i j:=by
      have hh:a*d≤2*F.r i j:=hDlower.trans hRad.2.le
      have h':d≤(2*F.r i j)/a:=(le_div_iff₀ ha).mpr (by nlinarith [hh])
      convert h' using 1 <;> ring
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp [Kscale];linarith) hjpos.le)
  · have h1:F.r i j≤2*C*d:=by change (2:ℝ)^j≤_;nlinarith [hRad.1,hDupper]
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp [Kscale];linarith [show 0≤2/a by positivity]) hdpos.le)

end ActualSpatialCutoffFamily
end YauGap.Sampling
