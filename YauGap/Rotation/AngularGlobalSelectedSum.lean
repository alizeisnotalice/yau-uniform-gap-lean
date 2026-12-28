module
public import YauGap.Rotation.AngularGlobalSum
public import YauGap.Rotation.IncrementAngularCutoffGrowth
public import YauGap.Rotation.IncrementAngularHomogeneity

@[expose] public noncomputable section
open Filter Function MeasureTheory MeasureTheory.Measure Set Metric Finset
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation YauGap.Spectral
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "W" => Measure.real (roundVolume n) univ
variable {M:ℕ→Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:2≤n}
set_option maxHeartbeats 3000000

/-- The genuine selected angular supremum assembly. All geometric,
derivative and density budgets concern the actual squared Aroot
cutoff on the original selected frame. Only the independently proved
Haar tensor-increment bound is supplied. The error is unchanged. -/
theorem angularGlobal_selected_sum (T:ActualSelectedSamplingFrame P hn)
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (μ:Measure G)[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    (ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {CI:ℝ}(hCI:0≤CI):
    ∃δ CA g K:ℝ,0<δ∧0<CA∧0<g∧0<K∧
      (∀ᶠ i in atTop,∀ j∈T.F.I i,∀x:V,∀l:ℝ,0<l→l≤g*T.F.r i j→
        (((P.filtered (show 0<n by omega)).area i).restrict
          ((P.filtered (show 0<n by omega)).M i∩support (T.F.Aroot i j))) (ball x l)≤
          ENNReal.ofReal ((K*P.σ i/T.F.r i j)*l^n))∧
      ∀{b:ℝ},0<b→b<δ→∀(Inc:ℕ→ℤ→ℝ)(e:ℕ→ℝ),
        (∀i,0≤e i)→Tendsto e atTop (𝓝 0)→
        (∀ᶠ i in atTop,
          let Q:=P.filtered (show 0<n by omega)
          (∀j∈T.F.I i,0≤Inc i j∧∀(L:ℝ≥0)(hA:LipschitzOnWith L (T.F.A i j) (unitSphere n))
            (t:ℝ)[IsProbabilityMeasure (shortHaarProbability μ t)],0<t→t≤b*T.F.r i j→
            (P.κ i*W)^2*incrementTensorEnergy (shortHaarProbability μ t)
              (actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega)
                (actualLipschitzGraph (Q.hM i) (Q.hc i) (T.F.A i j) hA))≤Inc i j)∧
          (∑j∈T.F.I i,Inc i j)≤(CI*b+e i)*P.σ i)→
        ∃ B:ℕ→ℤ→ℝ,∀ᶠ i in atTop,
          let Q:=P.filtered (show 0<n by omega)
          (∀j∈T.F.I i,0≤B i j∧∀t,0<t→t≤b*T.F.r i j→
            (ENNReal.ofReal (P.κ i)*roundVolume n univ)^2*ENNReal.ofReal
            (angularScaleSharpIntegral μ ν w t (sphericalSurfaceMeasure (Q.M i))
              (fun x:S=>T.F.A i j x.val) (physicalSurfaceNormal (Q.M i) (Q.c i)))≤ENNReal.ofReal (B i j))∧
          (∑j∈T.F.I i,B i j)≤(CA*b+e i)*P.σ i:=by
  obtain ⟨δG,D,hδG,hD,hGlobal⟩:=angularGlobal_actual_sum hn hw haw μ ν
  obtain ⟨g,K,hg,hK,hGrow⟩:=angularActual_growth T
  obtain ⟨E,hE,hEnergy⟩:=angularActual_energy T
  obtain ⟨L,hL,hLip⟩:=angularIncrement_A_lip T
  let δ:=min δG (min g 1)
  let CA:=1+CI+D*K*E
  have hCA:0<CA:=by dsimp[CA];positivity
  let Q:=P.filtered (show 0<n by omega)
  have hUpper:Tendsto T.F.upper atTop (𝓝 0):=by
    have h:=T.F.u_zero.const_mul (4*T.C)
    simpa only [←T.F.upper_eq,mul_zero] using h
  have hSmall:∀ᶠ i in atTop,T.F.upper i≤1/8:=by
    filter_upwards [hUpper.eventually (Iio_mem_nhds (show (0:ℝ)<1/8 by norm_num))] with i hi
    exact hi.le
  have hI i j (hj:j∈T.F.I i):T.G.N ≤ i:=by by_contra h;simp[ActualSpatialCutoffFamily.I,h] at hj
  have hRad i j (hj:j∈T.F.I i):T.F.r i j≤T.F.upper i:=by
    have hi:=hI i j hj
    unfold ActualSpatialCutoffFamily.I at hj
    rw[if_pos hi] at hj
    exact actualSpatialScaleList_upper (by linarith [T.F.lower_pos i,T.F.lower_le i]) hj
  refine ⟨δ,CA,g,K,lt_min hδG (lt_min hg (by norm_num)),hCA,hg,hK,?_,?_⟩
  · filter_upwards[eventually_ge_atTop T.G.N] with i hi
    intro j hj x l hl hlg
    exact (hGrow i hi j hj).1 x l hl (by nlinarith [mul_pos hg (T.F.scale i j hj).1])
  intro b hb hbδ Inc e he0 he hInc
  have hbg:b<g:=hbδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hb1:b≤1:=hbδ.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hbG:b<δG:=hbδ.trans_le (min_le_left _ _)
  have hOut:∀ᶠ i in atTop,∃ B:ℤ→ℝ,
      (∀j∈T.F.I i,0≤B j∧∀t,0<t→t≤b*T.F.r i j→
        (ENNReal.ofReal (P.κ i)*roundVolume n univ)^2*ENNReal.ofReal
          (angularScaleSharpIntegral μ ν w t (sphericalSurfaceMeasure (Q.M i))
            (fun x:S=>T.F.A i j x.val) (physicalSurfaceNormal (Q.M i) (Q.c i)))≤ENNReal.ofReal (B j))∧
      (∑j∈T.F.I i,B j)≤(CA*b+e i)*P.σ i:=by
    filter_upwards[eventually_ge_atTop T.G.N,hSmall,hEnergy,hInc] with i hi hsm hen hin
    let I:=T.F.I i
    let J:=↥I
    let r(j:J):ℝ:=T.F.r i j
    let κ(j:J):ℝ:=K*P.σ i/r j
    let Eerr(j:J):ℝ:=∫x,(angularActualErr T i j x)^2∂Q.area i
    let A(j:J):V→ℝ:=T.F.A i j
    let err(j:J):V→ℝ:=angularActualErr T i j
    let Spt(j:J):Set V:=angularActualSupport T i j
    let L'(j:J):ℝ≥0:=(L/r j).toNNReal
    have hA(j:J):LipschitzOnWith (L' j) (A j) (unitSphere n):=hLip i j j.property
    have hr(j:J):0<r j:=(T.F.scale i j j.property).1
    have hκ(j:J):0≤κ j:=div_nonneg (mul_nonneg hK.le (P.hσ i).le) (hr j).le
    have hEerr(j:J):0≤Eerr j:=integral_nonneg fun _=>sq_nonneg _
    have hRad1(j:J):r j≤1/8:=(hRad i j j.property).trans hsm
    have hκr(j:J):κ j*r j≤K*P.σ i:=by dsimp[κ];rw[div_mul_cancel₀ _ (hr j).ne']
    have hBudget(j:J):0<r j∧r j≤1/8∧0≤κ j∧κ j*r j≤K*P.σ i∧0≤Inc i j∧0≤Eerr j:=
      ⟨hr j,hRad1 j,hκ j,hκr j,(hin.1 j j.property).1,hEerr j⟩
    have hGrowR(j:J)(x:V)(l:ℝ)(hl:0<l)(hbr:l≤6*(b*r j)):
        (Q.area i).restrict (Spt j) (ball x l)≤ENNReal.ofReal (κ j*l^n):=
      (hGrow i hi j j.property).1 x l hl (by
        have h:=mul_le_mul_of_nonneg_right hbg.le (hr j).le
        nlinarith only [h,hbr])
    have hGrowP(j:J)(x:V)(hx:x∈Spt j)(l:ℝ)(hl:0<l)(hbr:l≤6*(b*r j)):
        (Q.area i) (ball x l)≤ENNReal.ofReal (κ j*l^n):=
      (hGrow i hi j j.property).2 x hx l hl (by
        have h:=mul_le_mul_of_nonneg_right hbg.le (hr j).le
        nlinarith only [h,hbr])
    have hh:=hGlobal (Q.hM i) (Q.hc i) (P.hκ i) (P.hσ i) hb hb1 hbG hK.le
      (Finset.univ:Finset J) r κ (fun j=>Inc i j) Eerr Spt A err L' hA
      (fun j _=>hBudget j) (fun j _=>angularActual_measurable T i j)
      (fun j _=>angularActual_range T i j)
      (fun j _=>(hen.1 j j.property).2.2.2.1)
      (fun j _=>(hen.1 j j.property).2.2.2.2.1)
      (fun j _=>hGrowR j) (fun j _=>hGrowP j)
      (fun j _=>le_of_eq (hen.1 j j.property).2.2.2.2.2)
      (fun j _ t _ ht htr=>(hin.1 j j.property).2 (L' j) (hA j) t ht htr)
    obtain ⟨B,hB0,hB,hBsum⟩:=hh
    let B'(j:ℤ):ℝ:=if hj:j∈I then B ⟨j,hj⟩ else 0
    refine ⟨B',?_,?_⟩
    · intro j hj
      have hj':j∈I:=hj
      exact ⟨by simpa[B',hj'] using hB0 ⟨j,hj'⟩ (mem_univ _),
        fun t ht htr=>by simpa[B',hj'] using hB ⟨j,hj'⟩ (mem_univ _) t ht htr⟩
    · have hBsum':(∑j∈I,B' j)≤(∑j∈I,Inc i j)+D*K*b*P.σ i*E:=by
        have hBsumEq:(∑ j:J,B j)=(∑j∈I,B' j):=by
          rw [←Finset.sum_coe_sort I B']
          apply sum_congr rfl
          intro j _
          simp [B',j.property]
        have hEnergy' :
          (∑j:J,((∫x,‖A j x‖^2∂Q.area i)+(∫x,‖intrinsicTraceGradient (Q.M i) (A j) x‖^2∂Q.area i)))+
          (∑j:J,Eerr j)≤E:=by
          change (∑j:J,((∫x,‖T.F.A i j x‖^2∂Q.area i)+(∫x,‖intrinsicTraceGradient (Q.M i) (T.F.A i j) x‖^2∂Q.area i)))+
            (∑j:J,∫x,(angularActualErr T i j x)^2∂Q.area i)≤E
          rw [Finset.sum_coe_sort I (fun j:ℤ=>((∫x,‖T.F.A i j x‖^2∂Q.area i)+
              (∫x,‖intrinsicTraceGradient (Q.M i) (T.F.A i j) x‖^2∂Q.area i))),
              Finset.sum_coe_sort I (fun j:ℤ=>∫x,(angularActualErr T i j x)^2∂Q.area i)]
          exact hen.2
        change (∑j:J,B j)≤(∑j:J,Inc i j)+D*K*b*P.σ i*((∑j:J,((∫x,‖A j x‖^2∂Q.area i)+
          (∫x,‖intrinsicTraceGradient (Q.M i) (A j) x‖^2∂Q.area i)))+(∑j:J,Eerr j)) at hBsum
        rw [hBsumEq,Finset.sum_coe_sort I (Inc i)] at hBsum
        exact hBsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hEnergy' (by have :=P.hσ i;positivity)))
      refine hBsum'.trans ?_
      have hI' :=hin.2
      have hh:=add_le_add hI' (le_rfl : D*K*b*P.σ i*E≤D*K*b*P.σ i*E)
      refine hh.trans ?_
      dsimp[CA]
      nlinarith only [mul_nonneg hb.le (P.hσ i).le]
  classical
  let prop (i:ℕ)(B:ℤ→ℝ):Prop:=
      (∀j∈T.F.I i,0≤B j∧∀t,0<t→t≤b*T.F.r i j→
        (ENNReal.ofReal (P.κ i)*roundVolume n univ)^2*ENNReal.ofReal
          (angularScaleSharpIntegral μ ν w t (sphericalSurfaceMeasure (Q.M i))
            (fun x:S=>T.F.A i j x.val) (physicalSurfaceNormal (Q.M i) (Q.c i)))≤ENNReal.ofReal (B j))∧
      (∑j∈T.F.I i,B j)≤(CA*b+e i)*P.σ i
  let B(i:ℕ):ℤ→ℝ:=if h:∃ B,prop i B then Classical.choose h else fun _=>0
  refine ⟨B,?_⟩
  filter_upwards[hOut] with i hi
  have hi':∃ B,prop i B:=hi
  exact (by simpa [B,hi'] using Classical.choose_spec hi' : prop i (B i))
end YauGap.Rotation
