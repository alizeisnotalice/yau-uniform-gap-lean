module
public import YauGap.Rotation.IncrementSelectedSamplingAngular
public import YauGap.Rotation.AngularGlobalProjectorSelected

@[expose] public noncomputable section
open Set Filter Function Metric MeasureTheory MeasureTheory.Measure Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling YauGap.Normalization
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators Classical
namespace YauGap.Rotation
variable {n:ℕ}{Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}{P:SelectedPhysicalData Ms hMs}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

theorem increment_selected_projector_pair_from_B (T:ActualSelectedSamplingFrame P hn)
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (μ:Measure G)[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    (ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    (hAngularBound:
      ∃δ CA g K:ℝ,0<δ∧0<CA∧0<g∧0<K∧
      (∀ᶠ i in atTop,∀ j∈T.F.I i,∀x:V,∀l:ℝ,0<l→l≤g*T.F.r i j→
        (((P.filtered (show 0<n by omega)).area i).restrict
          ((P.filtered (show 0<n by omega)).M i∩support (T.F.Aroot i j))) (ball x l)≤
          ENNReal.ofReal ((K*P.σ i/T.F.r i j)*l^n))∧
      ∀{b:ℝ},0<b→b<δ→
        ∃ B:ℕ→ℤ→ℝ,∃ e:ℕ→ℝ,(∀i,0≤e i)∧Tendsto e atTop (𝓝 0)∧∀ᶠ i in atTop,
          let Q:=P.filtered (show 0<n by omega)
          (∀j∈T.F.I i,0≤B i j∧∀t,0<t→t≤b*T.F.r i j→
            (ENNReal.ofReal (P.κ i)*roundVolume n univ)^2*ENNReal.ofReal
            (angularScaleSharpIntegral μ ν w t (sphericalSurfaceMeasure (Q.M i))
              (fun x:S=>T.F.A i j x.val) (physicalSurfaceNormal (Q.M i) (Q.c i)))≤ENNReal.ofReal (B i j))∧
          (∑j∈T.F.I i,B i j)≤(CA*b+e i)*P.σ i):
    ∀d:ℝ,0<d→(∀i j,j∈T.F.I i→∀q∈projectorVariable_spatialS T d i j,q∈unitSphere n→T.F.A i j q=1)→
      ProjectorVariableSpatialPair T d:=by
  obtain ⟨δ,CA,g,K,hδ,hCA,hg,hK,hGrow,hAng⟩:=hAngularBound
  let b:=δ/2
  have hb:0<b:=half_pos hδ
  have hbδ:b<δ:=half_lt_self hδ
  obtain ⟨B,e,he,he0,hSharp⟩:=hAng hb hbδ
  have hE:∀ᶠ i in atTop,e i≤1:= (he0.eventually (eventually_lt_nhds (by norm_num: (0:ℝ)<1))).mono fun _ h=>h.le
  have hSharp':∀ᶠ i in atTop,
      let Q:=P.filtered (show 0<n by omega)
      (∀j∈T.F.I i,0≤B i j∧∀t,0<t→t≤b*T.F.r i j→
        (ENNReal.ofReal (Q.κ i)*roundVolume n univ)^2*ENNReal.ofReal
          (angularScaleSharpIntegral μ ν w t (sphericalSurfaceMeasure (Q.M i))
            (fun x:S=>T.F.A i j x.val) (physicalSurfaceNormal (Q.M i) (Q.c i)))≤ENNReal.ofReal (B i j))∧
      ∑j∈T.F.I i,B i j≤(CA*b+1)*P.σ i:=by
    filter_upwards [hSharp,hE] with i hi hEi
    exact ⟨hi.1,hi.2.trans (mul_le_mul_of_nonneg_right (show CA*b+e i≤CA*b+1 by linarith only [hEi]) (P.hσ i).le)⟩
  exact angularGlobal_selected_projector_pair T hw haw μ ν hb hg hK.le (by positivity : 0≤CA*b+1) B hGrow hSharp'


end YauGap.Rotation
