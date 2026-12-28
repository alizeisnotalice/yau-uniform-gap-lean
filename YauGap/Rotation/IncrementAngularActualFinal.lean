module
public import YauGap.Rotation.IncrementAngularIncAssembly
public import YauGap.Rotation.IncrementAngularUndiffScores
public import YauGap.Rotation.ProjectorVariableAngularErrorSup
public import YauGap.Rotation.AngularGlobalSelectedSum

@[expose] public noncomputable section
open Function Set Filter Metric MeasureTheory MeasureTheory.Measure Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling YauGap.Normalization YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators Classical
namespace YauGap.Rotation
variable {n:ℕ}{Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}{P:SelectedPhysicalData Ms hMs}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 3000000

/-- True scale-sensitive source error; no angular projector premise. -/
theorem angularIncrement_actual_error (T:ActualSelectedSamplingFrame P hn):
    ∀ C:ℝ,0<C→∃ CE bE:ℝ,0<CE∧0<bE∧∀ b,0<b→b≤bE→
      ∃ E:ℕ→ℤ→ℝ,(∀i j,0≤E i j)∧
      (∀ᶠ i in atTop,∀j∈T.F.I i,∀ (β:SmoothSphereTests n)(c:ℝ),
        IncrementComponentTest (b*T.F.r i j) C β c→∀ a z:Fin (n+2),
          incrementErrorValue (n:=n) ((P.filtered (show 0<n by omega)).M i) ((P.filtered (show 0<n by omega)).c i)
            (fun x:S=>angularIncrementSelectedErr T i j (fun _=>1) x) β a z≤E i j)∧
      (∀ᶠ i in atTop,∑j∈T.F.I i,(E i j)^2≤CE*b*P.σ i):=by
  intro C hC
  obtain ⟨bE,CE,hbE,hCE,hB⟩:=selected_projectorAngular_error_sup T hC.le
  let Q:=P.filtered (show 0<n by omega)
  refine ⟨CE,bE,hCE,hbE,?_⟩
  intro b hb hbE'
  let D i j:=incrementErrorSup (Q.M i) (Q.c i) (fun x:S=>angularIncrementSelectedErr T i j (fun _=>1) x) (b*T.F.r i j) C
  let E i j:=max 0 (D i j)
  refine ⟨E,fun i j=>le_max_left _ _,?_,?_⟩
  · filter_upwards[hB b hb hbE'] with i hi
    intro j hj β c hβ a z
    have hr:0≤b*T.F.r i j:=mul_nonneg hb.le (T.F.scale i j hj).1.le
    have h:=increment_error_sup_spec hr hC.le (hi.1 j hj)
    exact (h.2.1 hr le_rfl β c a z hβ).trans (le_max_right _ _)
  · filter_upwards[hB b hb hbE'] with i hi
    have he:(∑j∈T.F.I i,E i j^2)=∑j∈T.F.I i,D i j^2:=by
      apply Finset.sum_congr rfl
      intro j hj
      have hr:0≤b*T.F.r i j:=mul_nonneg hb.le (T.F.scale i j hj).1.le
      have h:0≤D i j:=(increment_error_sup_spec hr hC.le (hi.1 j hj)).1
      simp only [E,max_eq_right h]
    rw[he]
    exact hi.2

/-- Actual angular directional supremum, closed without an inserted
projector hypothesis. All constants precede the choice of b. -/
theorem angularIncrement_actual_angular_bound (T:ActualSelectedSamplingFrame P hn)
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (μ:Measure G)[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    (ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]:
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
          (∑j∈T.F.I i,B i j)≤(CA*b+e i)*P.σ i:=by
  obtain ⟨CP,hCP,hP,hQ⟩:=angularIncrement_selected_undiff_single T
  obtain ⟨CI,δI,hCI,hδI,hInc⟩:=angularIncrement_actual_Inc T μ ⟨CP,hCP,hP⟩ hQ (angularIncrement_actual_error T)
  obtain ⟨δA,CA,g,K,hδA,hCA,hg,hK,hGrowth,hB⟩:=angularGlobal_selected_sum T hw haw μ ν hCI.le
  let δ:=min δI δA
  refine ⟨δ,CA,g,K,lt_min hδI hδA,hCA,hg,hK,hGrowth,?_⟩
  intro b hb hbδ
  obtain ⟨Inc,e,hInc0,he,hTe,hPoint,hSum⟩:=hInc b hb (hbδ.le.trans (min_le_left _ _))
  have hbA:b<δA:=hbδ.trans_le (min_le_right _ _)
  obtain ⟨B,hB'⟩:=hB hb hbA Inc e he hTe (by
    filter_upwards[hPoint,hSum] with i hpi hsi
    refine ⟨?_,hsi⟩
    intro j hj
    exact ⟨hInc0 i j,hpi j hj⟩)
  exact ⟨B,e,he,hTe,hB'⟩
end YauGap.Rotation
