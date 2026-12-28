module
public import YauGap.Rotation.ProjectedGradientRegularChamberData
public import YauGap.Hodge.ActualProductTestWedgePatches
public import YauGap.Limit.SelectedHCompensation
public import YauGap.Frequency.FilteredPhysicalBudgets
public import YauGap.Spectral.SelectedBandBridge

@[expose] public noncomputable section
open Filter Function MeasureTheory MeasureTheory.Measure Set Metric Finset
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation YauGap.Spectral YauGap.Normal YauGap.Frequency YauGap.Resolvent
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {M:ℕ→Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}(T:ActualSpatialContactFamily G a C Lc ε)

/-- The actual normal-related smooth trace and normalized charge, with
one common chamber extension. The raw charge is κ/σ times q. -/
structure ActualProjectedRegularField (P:SelectedPhysicalData M hM)(hn:0<n)(i:ℕ) where
  a : SmoothPhysicalTrace n
  q : SmoothPhysicalTrace n
  A : ActualChamberExtension ((P.filtered hn).hM i) ((P.filtered hn).hc i) a.value a.smooth
  pair : IsNormalPair ((P.filtered hn).hM i) (a.vec ((P.filtered hn).hM i))
    ((P.κ i/P.σ i)•q.vec ((P.filtered hn).hM i))

namespace ActualProjectedRegularField
variable {P:SelectedPhysicalData (n:=n) M hM}{hn:0<n}{i:ℕ}(F:ActualProjectedRegularField P hn i)

def rawCharge : SmoothPhysicalTrace n:=F.q.scale (P.κ i/P.σ i)

theorem rawPair : IsNormalPair ((P.filtered hn).hM i) (F.a.vec ((P.filtered hn).hM i))
    (F.rawCharge.vec ((P.filtered hn).hM i)):=by
  rw [rawCharge,SmoothPhysicalTrace.vec_scale]
  exact F.pair

theorem rawCharge_eq : EqOn F.rawCharge.value
    (sphereTraceCharge ((P.filtered hn).M i) ((P.filtered hn).c i) (projectedRegularChambers F.A))
    ((P.filtered hn).M i):=projectedRegular_chambers_charge F.A F.rawCharge.smooth F.rawPair

end ActualProjectedRegularField

def actualRegularV (P:SelectedPhysicalData M hM)(hn:0<n)(i:ℕ):ActualProjectedRegularField P hn i:=
  let Q:=P.filtered hn
  ⟨⟨Q.f i,Q.hf i⟩,filterXF (Q.hM i) hn (div_pos (P.hσ i) (P.hκ i)) (P.u i),Q.B i,
    (filtered_adjacent_pairs (Q.hM i) hn (P.hκ i) (P.hσ i) (P.u i)).2.2.1⟩

def actualRegularW (P:SelectedPhysicalData M hM)(hn:0<n)(i:ℕ):ActualProjectedRegularField P hn i:=
  let Q:=P.filtered hn
  ⟨⟨Q.a i,Q.ha i⟩,⟨Q.f i,Q.hf i⟩,Q.A i,Q.pair i⟩

def actualRegularH (G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L)(i:ℕ):ActualProjectedRegularField P hn i:=
  ⟨(G.H i).h,(G.H i).charge,(G.H i).A,(G.H i).pair⟩

def actualRegularZ (G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L)(i:ℕ)(hi:G.N ≤ i):ActualProjectedRegularField P hn i:=by
  let Q:=P.filtered hn
  let D:=G.D i hi
  let g:SmoothPhysicalTrace n:=⟨D.g,D.hg⟩
  let z:SmoothPhysicalTrace n:=⟨D.z,D.hz⟩
  let R:=g.difference z
  have hR:R.vec (Q.hM i)=fullR (Q.hM i) ((1024*P.σ i)/P.κ i) (g.vec (Q.hM i)):=by
    rw[SmoothPhysicalTrace.vec_difference,show z.vec (Q.hM i)=_ from D.resolvent_z]
    exact sub_eq_of_eq_add ((full_split (Q.hM i) _ _).symm.trans (add_comm _ _))
  have hPair:=adjacent_smooth_normal_pair (Q.hM i) (P.hκ i)
    (mul_pos (by norm_num:0<(1024:ℝ)) (P.hσ i)) (g.vec (Q.hM i)) z.smooth R.smooth D.resolvent_z hR
  refine ⟨z,R.scale (1/1024),D.Z,?_⟩
  rw[SmoothPhysicalTrace.vec_scale,smul_smul]
  change IsNormalPair _ _ ((P.κ i/P.σ i*(1/1024))•R.vec (Q.hM i))
  rw[show P.κ i/P.σ i*(1/1024)=P.κ i/(1024*P.σ i) by ring]
  exact hPair

def actualRegularField (G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L)(i:ℕ)(hi:G.N ≤ i)(l:Fin 5):
    ActualProjectedRegularField P hn i:=
  match l.val with
  | 0 => actualRegularV P hn i
  | 1 => actualRegularH G i
  | 2 => actualRegularZ G i hi
  | _ => actualRegularW P hn i

theorem actualRegularField_value_eq (i:ℕ)(hi:G.N ≤ i)(j:ℤ)(l:Fin 5)(hl:l≠3):
    (actualRegularField G i hi l).A.value=actualProductAlphaFields T i hi j l:=by
  fin_cases l
  · rfl
  · rfl
  · rfl
  · exact False.elim (hl rfl)
  · rfl

end YauGap.Rotation
