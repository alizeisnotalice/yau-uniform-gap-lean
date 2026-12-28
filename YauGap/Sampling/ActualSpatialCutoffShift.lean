module

public import YauGap.Sampling.ActualSpatialCutoffPhysicalLip
public import YauGap.Limit.ActualRotationSpatialSamplingReceiver
public import YauGap.Rotation.ProjectedGradientDistanceTransport

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Contacts YauGap.Normalization YauGap.Harmonic
variable {n:ℕ} {M:ℕ→Set (E (n+2))} {hM:∀i,Hypersurface (M i)}

theorem actualSpatial_family_shift (hn:2≤n)
    {P:SelectedPhysicalData M hM}{K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
    (G:SelectedAccessibleGeometry P (show 0<n by omega) K Λ c₀ δ B cap θ L)
    {a C Lc ε:ℝ}(F:ActualSpatialCutoffFamily G a C Lc ε)
    (ha:0<a)(hC:0<C)(hLc:0<Lc)(hK:0<K)(hδ:0<δ)(hε:0<ε)
    (hcap:0<cap)(hcap1:cap≤1)
    (hLower:∀i (hi : G.N ≤ i),∀x∈(G.D i hi).widerRegion (G.H i),
      a*(P.filtered (show 0<n by omega)).radius cap i x≤
        Contacts.distance ((P.filtered (show 0<n by omega)).M i) (G.D i hi).v Lc x)
    (hUpper:∀i (hi : G.N ≤ i),∀x∈(G.D i hi).widerRegion (G.H i),
      (P.filtered (show 0<n by omega)).radius cap i x<cap→
      (P.filtered (show 0<n by omega)).radius cap i x<ε→
        Contacts.distance ((P.filtered (show 0<n by omega)).M i) (G.D i hi).v Lc x≤
          C*(P.filtered (show 0<n by omega)).radius cap i x):
    ∃Cshift bshift:ℝ,0≤Cshift∧0<bshift∧∀b,0<b→b≤bshift→
      ∀ᶠ i in atTop,∀j∈F.I i,∀y∈(P.filtered (show 0<n by omega)).M i,
        F.chi i j y≠0→∀U∈shortRotationBall (E (n+2)) (b*F.r i j),
          F.chi i j (stabilizerValue 0 U y)≤F.chi i j y+Cshift*b:=by
  let Q:=P.filtered (show 0<n by omega)
  obtain ⟨bs,A,hbs,hA,hLip⟩:=actualSpatial_family_physicalLip hn hK hδ ha hC hLc hε
  have hLower':∀i (hi:G.N≤ i),∀x∈(G.D i hi).widerRegion (G.H i),a*Q.radius cap i x≤F.Ddist i x:=by
    intro i hi x hx
    unfold ActualSpatialCutoffFamily.Ddist;rw[dite_eq_left hi]
    exact hLower i hi x hx
  have hUpper':∀i (hi:G.N≤ i),∀x∈(G.D i hi).widerRegion (G.H i),Q.radius cap i x<cap→Q.radius cap i x<ε→
      F.Ddist i x≤C*Q.radius cap i x:=by
    intro i hi x hx hcap hε
    unfold ActualSpatialCutoffFamily.Ddist;rw[dite_eq_left hi]
    exact hUpper i hi x hx hcap hε
  have hActual:=hLip hcap hcap1 P G F hLower' hUpper'
  refine ⟨A,bs,hA.le,hbs,?_⟩
  intro b hb hsmall
  filter_upwards [eventually_ge_atTop G.N] with i hi
  intro j hj y hy hχ U hU
  have hyS:y∈unitSphere n:=(Q.hM i).2.2.1 y hy
  have hyS': stabilizerValue 0 U y∈unitSphere n:=by
    change ‖Unitary.linearIsometryEquiv U.1 y‖=1
    rw[LinearIsometryEquiv.norm_map]
    exact hyS
  have hDisp : dist (stabilizerValue 0 U y) y≤b*F.r i j:=by
    rw[dist_eq_norm]
    change ‖Unitary.linearIsometryEquiv U.1 y-y‖≤_
    have hy1:‖y‖=1:=hyS
    simpa only [hy1,mul_one] using shortRotation_displacement hU y
  have h:=((hActual i hi j hj).1 y hyS _ hyS').1
  have hr:0<F.r i j:=(F.scale i j hj).1
  have hh: F.chi i j (stabilizerValue 0 U y)-F.chi i j y≤A*b:=
    (le_abs_self _).trans (h.trans ((mul_le_mul_of_nonneg_left hDisp (by positivity)).trans_eq (by field_simp[hr.ne'])))
  linarith

end YauGap.Sampling
