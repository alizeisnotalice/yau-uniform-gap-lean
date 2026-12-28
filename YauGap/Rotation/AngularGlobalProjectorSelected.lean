module
public import YauGap.Rotation.AngularGlobalProjectorBound
public import YauGap.Rotation.ExponentialCompactActualBundle
public import YauGap.Rotation.ProjectorVariableActualSpatialUse
public import YauGap.Rotation.IncrementAngularCutoffMass

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling YauGap.Normalization
open scoped Topology InnerProductSpace ENNReal BigOperators Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
variable {M : ℕ → Set (LocalAmbient n)} {hM : ∀ i, Hypersurface (M i)}
  {P : SelectedPhysicalData (n:=n) M hM} {hn : 2≤n}
set_option maxHeartbeats 4000000

/-- Exact selected geometric pair conclusion from the genuine physical
angular bound and its same-family restricted area growth. All finite
early configurations retained: only the uniform tail estimate uses the
asymptotic angular and support budgets. -/
theorem angularGlobal_selected_projector_pair (T:ActualSelectedSamplingFrame P hn)
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (μ:Measure G)[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    (ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {b g K D:ℝ}(hb:0<b)(hg:0<g)(hK:0≤K)(hD:0≤D)
    (B:ℕ→ℤ→ℝ)
    (hGrowth:∀ᶠ i in atTop,∀j∈T.F.I i,∀x:V,∀l:ℝ,0<l→l≤g*T.F.r i j→
      (((P.filtered (show 0<n by omega)).area i).restrict
        ((P.filtered (show 0<n by omega)).M i∩support (T.F.Aroot i j))) (ball x l) ≤
        ENNReal.ofReal ((K*P.σ i/T.F.r i j)*l^n))
    (hSharp:∀ᶠ i in atTop,
      let Q:=P.filtered (show 0<n by omega)
      (∀j∈T.F.I i,0≤B i j∧∀t,0<t→t≤b*T.F.r i j→
        (ENNReal.ofReal (Q.κ i)*roundVolume n univ)^2*ENNReal.ofReal
          (angularScaleSharpIntegral μ ν w t (sphericalSurfaceMeasure (Q.M i))
            (fun x:S=>T.F.A i j x.val) (physicalSurfaceNormal (Q.M i) (Q.c i)))≤ENNReal.ofReal (B i j))∧
      ∑j∈T.F.I i,B i j≤D*P.σ i):
    ∀d:ℝ,0<d→(∀i j,j∈T.F.I i→∀q∈projectorVariable_spatialS T d i j,q∈unitSphere n→T.F.A i j q=1)→
      ProjectorVariableSpatialPair T d :=by
  obtain ⟨δ,C,hδ,hC,hEst⟩:=angularGlobal_projector_plateau_bound n hn
  obtain ⟨δK,CK,hδK,hCK,hKernel⟩:=exists_actualCompactAngularKernel hn μ hw haw ν
  obtain ⟨Mass,hMass,hMassE⟩:=T.F.actualSpatial_family_Aroot_support_mass T.Kpos T.δpos T.Bnonneg T.Lcpos
  let cStar:=min (b/4) (min g (min (δ/4) (min (δK/4) 1)))
  have hStar:0<cStar:=lt_min (by positivity) (lt_min hg (lt_min (by positivity) (lt_min (by positivity) (by norm_num))))
  have hSb:cStar≤b/4:=min_le_left _ _
  have hSg:cStar≤g:=(min_le_right _ _).trans (min_le_left _ _)
  have hSδ:cStar≤δ/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hSK:cStar≤δK/4:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hS1:cStar≤1:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  intro d hd hAone
  let Q:=P.filtered (show 0<n by omega)
  let Pset:=projectorVariable_spatialS T d
  let PMat i:=projectorVariableMatrix (Q.M i) (Q.c i)
  let F(i:ℕ):ℝ:=∑j∈T.F.I i,(∫q in Pset i j,∫y in Pset i j,
    ({y:V|projectorVariableAngle q y<cStar*T.F.r i j}).indicator
      (fun y=>‖PMat i q-PMat i y‖^2) y∂Q.area i∂Q.area i)/(P.σ i*(T.F.r i j)^(n+1))
  let BD:=C*cStar^(n+1)*D+16*K*cStar^(n+2)*Mass
  have hBD:0≤BD:=by dsimp[BD];positivity
  have hTail:∀ᶠ i in atTop,F i≤BD:=by
    filter_upwards [hGrowth,hSharp,hMassE] with i hGr hSh hm
    let μi:=Q.area i
    letI:IsFiniteMeasure μi:=Q.area_finite i
    have hMe (j:ℤ):MeasurableSet (Pset i j):=isClosed_cthickening.measurableSet
    have hAm (j:ℤ):Measurable (T.F.A i j):=(T.F.Aroot_measurable_actual i j T.Lcpos).pow_const 2
    have hAb (j:ℤ)(x:V):0≤T.F.A i j x∧T.F.A i j x≤1:=by
      unfold ActualSpatialCutoffFamily.A
      exact ⟨sq_nonneg _, by simpa using pow_le_pow_left₀ (T.F.Aroot_range i j x).1 (T.F.Aroot_range i j x).2 2⟩
    let E(j:ℤ):Set V:=Pset i j∩Q.M i
    have hE(j:ℤ):MeasurableSet (E j):=(hMe j).inter (Q.hM i).1.measurableSet
    have hEA (j:ℤ)(hj:j∈T.F.I i): E j⊆Q.M i∩support (T.F.Aroot i j):=by
      intro x hx
      refine ⟨hx.2,?_⟩
      have h:=hAone i j hj x hx.1 ((Q.hM i).2.2.1 x hx.2)
      exact fun hz=>by rw [ActualSpatialCutoffFamily.A,hz,zero_pow (by decide:(2:ℕ)≠0)] at h;norm_num at h
    have hES(j:ℤ):μi.restrict (Pset i j)=μi.restrict (E j):=by
      apply Measure.restrict_congr_set
      filter_upwards [show ∀ᵐ x∂μi,x∈Q.M i from Measure.ae_smul_measure
        (ae_restrict_mem (μ:=μHE[n]) (Q.hM i).1.measurableSet) _] with x hx
      simp only [E,mem_inter_iff,hx,and_true]
    have hRow(j:ℤ)(hj:j∈T.F.I i)(x:V):
        (μi.restrict (E j)) (ball x (cStar*T.F.r i j))≤
        ENNReal.ofReal ((K*P.σ i/T.F.r i j)*(cStar*T.F.r i j)^n):=
      ((Measure.restrict_mono (hEA j hj) le_rfl) _).trans (hGr j hj x _ (mul_pos hStar (T.F.scale i j hj).1)
        (mul_le_mul_of_nonneg_right hSg (T.F.scale i j hj).1.le))
    have hMassJ (j:ℤ)(hj:j∈T.F.I i):(μi.restrict (E j)).real univ≤μi.real (support (T.F.Aroot i j)):=by
      rw [measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ((hEA j hj).trans inter_subset_right))
    have hOne(j:ℤ)(hj:j∈T.F.I i):
        (∫q in Pset i j,∫y in Pset i j,({y:V|projectorVariableAngle q y<cStar*T.F.r i j}).indicator
          (fun y=>‖PMat i q-PMat i y‖^2) y∂μi∂μi)/(P.σ i*(T.F.r i j)^(n+1))≤
        C*cStar^(n+1)*(B i j/P.σ i)+16*K*cStar^(n+2)*μi.real (support (T.F.Aroot i j)):=by
      let r:=T.F.r i j
      let s:=cStar*r
      have hr:0<r:=(T.F.scale i j hj).1
      have hr1:r≤1:=(T.F.scale i j hj).2
      have hs:0<s:=mul_pos hStar hr
      have hsS:s≤cStar:=mul_le_of_le_one_right hStar.le hr1
      have ht1:2*s≤b*r:=by dsimp [s];nlinarith only [mul_le_mul_of_nonneg_right hSb hr.le,mul_pos hb hr]
      have htδ:2*s<δ:=by linarith only [hsS,hSδ,hδ]
      have htK:2*s<δK:=by linarith only [hsS,hSK,hδK]
      obtain ⟨Ker⟩:=hKernel (2*s) (by positivity) htK
      have hκ:0≤K*P.σ i/r:=div_nonneg (mul_nonneg hK (P.hσ i).le) hr.le
      have hBound:=hEst (Q.hM i) (hE j) (Q.hc i) a w hw haw (μ:=μ) (ν:=ν)
        (fun x:S=>T.F.A i j x.val) ((hAm j).comp measurable_subtypeVal) (fun x=>hAb j x.val)
        (fun x hx=>hAone i j hj x.val hx.1 (mem_sphere_zero_iff_norm.mp x.property))
        (P.hκ i) hκ hs (hsS.trans hS1) htδ ((hSh.1 j hj).1) Ker.sharp.ball_measurable
        (hRow j hj) ((hSh.1 j hj).2 _ (by positivity) ht1)
      change (∫q,∫y,({y:V|projectorVariableAngle q y<s}).indicator
          (fun y=>‖PMat i q-PMat i y‖^2) y∂μi.restrict (E j)∂μi.restrict (E j)) ≤
        C*s^(n+1)*B i j+16*(K*P.σ i/r)*s^(n+2)*(μi.restrict (E j)).real univ at hBound
      rw [hES j]
      apply (div_le_iff₀ (mul_pos (P.hσ i) (pow_pos hr _))).mpr
      refine hBound.trans ?_
      have hCoef:0≤16*(K*P.σ i/r)*s^(n+2):=by positivity
      calc
        _≤C*s^(n+1)*B i j+16*(K*P.σ i/r)*s^(n+2)*μi.real (support (T.F.Aroot i j)):=
          add_le_add_right (mul_le_mul_of_nonneg_left (hMassJ j hj) hCoef) _
        _=_:=by
          dsimp [s]
          rw [mul_pow,mul_pow,pow_succ r (n+1)]
          field_simp [hr.ne',(P.hσ i).ne'] <;> ring_nf
    have hsum:=Finset.sum_le_sum hOne
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_div,←Finset.mul_sum] at hsum
    change F i≤_ at hsum
    refine hsum.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hm (by positivity)))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (div_le_iff₀ (P.hσ i)).mpr (hSh.2.trans_eq (by ring))
  obtain ⟨N,hN⟩:=eventually_atTop.mp hTail
  let Pair:=BD+∑i∈Finset.range N,|F i|
  refine ⟨cStar,Pair,hStar,by dsimp[Pair];positivity,?_⟩
  intro i
  change F i≤Pair
  by_cases hi : N ≤ i
  · exact (hN i hi).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>abs_nonneg _))
  · have hmem:i∈Finset.range N:=Finset.mem_range.mpr (lt_of_not_ge hi)
    exact (le_abs_self _).trans ((Finset.single_le_sum (fun i hi=>abs_nonneg (F i)) hmem).trans
      (le_add_of_nonneg_left hBD))

end YauGap.Rotation
