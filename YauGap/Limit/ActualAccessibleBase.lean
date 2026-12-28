module
public import YauGap.Limit.SelectedRegionLocal

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators NNReal
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Normalization Spectral
  YauGap.Normal YauGap.Frequency

/-- All already derived geometric and energy data needed by the final
§6.5 contradiction before the separate angular oscillation result.
Precisely the fields of AccessibleTruncatedPhysicalData other than the
actual bad-set oscillation budget. -/
structure ActualAccessibleBase {n:ℕ}(P:PhysicalNormalSequence n)(δ θ:ℝ)(L:ℝ≥0) where
  C : ℕ→Set (E (n+2))
  Cmeas : ∀i,MeasurableSet (C i)
  subsetSphere : ∀i,C i⊆unitSphere n
  q : ℝ
  qpos : 0<q
  centerMass : ∀ᶠ i in atTop,q≤(P.area i).real (C i)
  centerBand : ∀i x,x∈C i→(P.B i).value x∈Icc (3/4:ℝ) (9/4)
  σzero : Tendsto P.σ atTop (𝓝 0)
  gradA : ∀ᶠ i in atTop,∀x∈C i,∀s y,y∈region (P.M i) (P.c i) s→
    y∈ball x (20*θ*P.radius δ i x)→
      ‖roundGradient ((P.A i).chambers s) y‖≤(L/(P.radius δ i x).toNNReal:ℝ≥0)
  gradB : ∀ᶠ i in atTop,∀x∈C i,∀s y,y∈region (P.M i) (P.c i) s→
    y∈ball x (20*θ*P.radius δ i x)→
      ‖roundGradient ((P.B i).chambers s) y‖≤(L/(P.radius δ i x).toNNReal:ℝ≥0)
  R : ℝ
  valuesA : ∀ᶠ i in atTop,∀x∈C i,∀y∈ball x (20*θ*P.radius δ i x)∩unitSphere n,
    ‖(P.A i).value y‖≤R
  W : ℝ
  W_nonneg : 0≤W
  bulkBand : ∀ᶠ i in atTop,
    P.σ i*(∫ q in {q|(P.B i).value q.val∈Icc (1/4:ℝ) 4},
      ‖glueSphereRegions (P.M i) (P.c i) (roundGradient∘(P.B i).chambers) q.val‖^2
        ∂samplingSphereVolume (F:=E (n+2)) (n+1))≤W
  traceBand : ∀ᶠ i in atTop,
    (∫ q in {q|P.f i q∈Icc (1/4:ℝ) 4},‖surfaceGradient (P.M i) (P.f i) q‖^2∂P.area i)≤W
  tail : ∀ᶠ i in atTop,(∫ q in {q|1/4≤|P.f i q|},|P.f i q|^(3/2:ℝ)∂P.area i)≤W
  reilly_zero : Tendsto (fun i=>P.κ i*thresholdForm (P.M i) (P.a i) (P.f i)) atTop (𝓝 0)

/-- The exact missing rotation bad-set input. The geometry and energy
of the actual accessible center are not included as assumptions here. -/
structure ActualRotationBadSets {n:ℕ}{P:PhysicalNormalSequence n}{δ θ:ℝ}{L:ℝ≥0}
    (T:ActualAccessibleBase P δ θ L) where
  c₁ : ℝ
  c₁pos : 0<c₁
  Ebad : ℕ→ℝ→ℕ→Set (E (n+2))
  Ebad_meas : ∀ k b i,MeasurableSet (Ebad k b i)
  physical : ∀(k:ℕ) (b:ℝ),0<b→∀ᶠ i in atTop,∀x∈T.C i,∀ᵐ y∂surfaceMeasure (P.M i),
    y∈ball x (15*θ*P.radius δ i x)→
    (∃u∈unitSphere n,∃v∈unitSphere n,
      u∈ball y (c₁*b*P.radius δ i y)∧v∈ball y (c₁*b*P.radius δ i y)∧
      (1/((k:ℝ)+1))*b<(P.A i).value u-(P.A i).value v)→y∈Ebad k b i
  oscillation : ∀k,∃C b₀:ℝ,0≤C∧0<b₀∧∀b,0<b→b≤b₀→
    IsBoundedUnder (·≤·) atTop (fun i=>(P.area i).real (Ebad k b i))∧
    limsup (fun i=>(P.area i).real (Ebad k b i)) atTop ≤ C*b

def ActualAccessibleBase.toAccessible {n:ℕ}{P:PhysicalNormalSequence n}{δ θ:ℝ}{L:ℝ≥0}
    (T:ActualAccessibleBase P δ θ L)(U:ActualRotationBadSets T):
    AccessibleTruncatedPhysicalData P δ θ L where
  C:=T.C
  subsetSphere:=T.subsetSphere
  q:=T.q
  qpos:=T.qpos
  centerMass:=T.centerMass
  centerBand:=T.centerBand
  σzero:=T.σzero
  gradA:=T.gradA
  gradB:=T.gradB
  R:=T.R
  valuesA:=T.valuesA
  W:=T.W
  W_nonneg:=T.W_nonneg
  bulkBand:=T.bulkBand
  traceBand:=T.traceBand
  tail:=T.tail
  reilly_zero:=T.reilly_zero
  c₁:=U.c₁
  c₁pos:=U.c₁pos
  Ebad:=U.Ebad
  Ebad_meas:=U.Ebad_meas
  physical:=U.physical
  oscillation:=U.oscillation

/-- The actual contradiction for the complete same-sequence base once
the separate true rotation-oscillation statement has been proved. -/
theorem no_actual_accessible_with_rotation {n:ℕ}(hn:0<n){θ:ℝ}(hθ:0<θ)(hθsmall:20*θ≤1/4)
    (L:ℝ≥0)(hLθ:40*θ*(L:ℝ)≤1/4):
    ∃δ₀:ℝ,0<δ₀∧δ₀≤1/3∧∀δ:ℝ,0<δ→δ≤δ₀→∀P:PhysicalNormalSequence n,
      ∀T:ActualAccessibleBase P δ θ L,ActualRotationBadSets T→False:=by
  obtain ⟨δ₀,hδ₀,hδ,H⟩:=no_accessible_truncated_physical_normalPair_sequence hn hθ hθsmall L hLθ
  exact ⟨δ₀,hδ₀,hδ,fun δ hd he P T U=>H δ hd he P (T.toAccessible U)⟩

end YauGap.Limit
