module
public import YauGap.Rotation.IncrementGroupedActualProfile
public import YauGap.Sampling.ActualSpatialCutoffGrowth

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory Finset
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal NNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Sampling YauGap.Limit YauGap.Normalization
namespace YauGap.Rotation

variable {n:ℕ} {Ms:ℕ→Set (E (n+2))} {hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs} {hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ} {L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}

/-- A globally well-defined profile multiplier equals the manuscript
quotient on the actual active support; the clamp never changes it there. -/
def angularIncrementActualProfileMultiplier (F:ActualSpatialCutoffFamily G a C Lc ε)
    (i:ℕ)(j:ℤ)(Φ:ℝ→ℝ)(q:E (n+2)):ℝ:=
  F.A i j q*Φ (((P.filtered hn).B i).value q)/max (1/4:ℝ) (((P.filtered hn).B i).value q)

theorem angularIncrement_actual_multiplier_trace (T:ActualSpatialContactFamily G a C Lc ε)
    (ha:0<a)(hC:0<C)(hK:0<K)(hδ:0<δ)(hcap:0<cap)(hε:0<ε)
    (i:ℕ)(hi : G.N ≤ i)(j:ℤ)(hj:j∈T.F.I i)(Φ:ℝ→ℝ)
    (q:E (n+2))(hq:q∈(P.filtered hn).M i):
    angularIncrementActualProfileMultiplier T.F i j Φ q*(P.filtered hn).f i q=
      T.F.A i j q*Φ ((P.filtered hn).f i q):=by
  unfold angularIncrementActualProfileMultiplier
  rw [((P.filtered hn).B i).eqOn_value hq]
  by_cases h:T.F.A i j q=0
  · simp [h]
  · have hw: q∈(G.D i hi).widerRegion (G.H i):=
      (T.actualSpatial_active_radius ha hC hK hδ hcap hε i hi j hj q (((P.filtered hn).hM i).2.2.1 _ hq) (Or.inr (fun hz=>h (by unfold ActualSpatialCutoffFamily.A;rw[hz];norm_num)))).1
    have hf:1/4<(P.filtered hn).f i q:=by
      change q∈unitSphere n∧1/4<((P.filtered hn).B i).value q∧_ at hw
      rw [((P.filtered hn).B i).eqOn_value hq] at hw
      exact hw.2.1
    rw [max_eq_right hf.le,div_mul_cancel₀ _ (by linarith: (P.filtered hn).f i q≠0)]


end YauGap.Rotation
