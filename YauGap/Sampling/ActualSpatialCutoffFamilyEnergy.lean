module

public import YauGap.Sampling.ActualSpatialCutoffLogEnergy
public import YauGap.Sampling.ActualSpatialCutoffShift

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Contacts YauGap.Normalization YauGap.Harmonic
variable {n:ℕ} {M:Set (E (n+2))}

theorem actualSpatial_intrinsic_zero (hM:Hypersurface M) {f:E (n+2)→ℝ} {x:E (n+2)}
    (hf:∀x,0≤f x) (hx:f x=0):intrinsicTraceGradient M f x=0:=by
  by_cases h:x∈M
  · obtain ⟨O,X,hX,z,hz,rfl⟩:=hM.2.2.2.1 x h
    rw[intrinsicTraceGradient_eq_chart hX hz]
    exact actualSpatialChartGrad_min_zero X (fun y=>hf (X y)) hx
  · exact intrinsicTraceGradient_zero_off h

theorem actualSpatial_integral_family {X:Type*} [MeasurableSpace X] {μ:Measure X}
    (I:Finset ℤ) (f:ℤ→X→ℝ) (hf:∀j∈I,Measurable (f j))
    (hpos:∀j∈I,∀x,0≤f j x) (g:X→ℝ) (hg:Integrable g μ)
    (h:∀ᵐ x∂μ,∑j∈I,f j x≤g x):
    (∀j∈I,Integrable (f j) μ)∧(∑j∈I,∫x,f j x∂μ)≤∫x,g x∂μ:=by
  have hI (j:ℤ) (hj:j∈I):Integrable (f j) μ:=hg.mono' (hf j hj).aestronglyMeasurable
      (h.mono fun x hx=>by
        rw[Real.norm_of_nonneg (hpos j hj x)]
        exact (single_le_sum (fun k hk=>hpos k hk x) hj).trans hx)
  refine ⟨hI,?_⟩
  have hh:=integral_mono_ae (integrable_finsetSum _ hI) hg h
  change (∫x,∑j∈I,f j x∂μ)≤_ at hh
  rwa[integral_finsetSum _ hI] at hh

variable {Ms:ℕ→Set (E (n+2))} {hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs} {hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ} {L:ℝ≥0}

namespace ActualSpatialCutoffFamily
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L} {a C Lc ε:ℝ}
  (F:ActualSpatialCutoffFamily G a C Lc ε)

/-- The actual sum of the intrinsic spatial cutoff energies is bounded
without dependence on the number of active scales. The squared enlarged
cutoff has its literal weighted gradient identity. -/
theorem actualSpatial_family_energy (ha:0<a) (hK:0<K) (hδ:0<δ) (hcap:0<cap) (hε:0<ε)
    (hLc:0<Lc) (hB:0≤B) :
    ∃A:ℝ,0<A∧∀i (hi:G.N≤ i),
    let Q:=P.filtered hn
    let μ:=Q.area i
    let U:=weightedLogDistance (Q.M i) (G.D i hi).v Lc
    let η:=F.upperWeight i
    Integrable (fun x=>η x^2*‖intrinsicTraceGradient (Q.M i) U x‖^2) μ→
      ∀W≥0,(∫x,η x^2*‖intrinsicTraceGradient (Q.M i) U x‖^2∂μ)≤W→
      (∀j∈F.I i,Integrable (fun x=>‖intrinsicTraceGradient (Q.M i) (F.chi i j) x‖^2) μ∧
        Integrable (fun x=>‖intrinsicTraceGradient (Q.M i) (F.Aroot i j) x‖^2) μ)∧
      (∑j∈F.I i,∫x,‖intrinsicTraceGradient (Q.M i) (F.chi i j) x‖^2∂μ)≤A*(1+B+W)∧
      (∑j∈F.I i,∫x,‖intrinsicTraceGradient (Q.M i) (F.Aroot i j) x‖^2∂μ)≤A*(1+B+W)∧
      ∀ᵐ x∂μ,∀j∈F.I i,‖intrinsicTraceGradient (Q.M i) (F.A i j) x‖=
        2*Real.sqrt (F.A i j x)*‖intrinsicTraceGradient (Q.M i) (F.Aroot i j) x‖ := by
  obtain ⟨D,hD,hRad⟩:=actualSpatial_radial_family_energy_ae
  obtain ⟨E₁,hE₁,h₁⟩:=actualSpatial_selectedGate_budget P hn hK hδ (by norm_num : (1/8:ℝ)<1/4) (by norm_num)
  obtain ⟨E₂,hE₂,h₂⟩:=actualSpatial_selectedGate_budget P hn hK hδ (by norm_num : (1/2:ℝ)<3/4) (by norm_num)
  let l₂:=Real.log 2
  have hl₂:0<l₂:=Real.log_pos (by norm_num)
  let A:=D*(1+E₁+E₂+l₂⁻¹^2)
  have hA:0<A:=by dsimp[A];positivity
  refine ⟨A,hA,?_⟩
  intro i hi Q μ U η hUI W hW hUint
  let Dd:=F.Ddist i
  let g:=fun x=>actualSpatialValueGate K δ (1/8) (1/4) (Q.f i x)
    ((selectedPositiveH P hn i).value x) ((G.D i hi).z x)
  let w:=fun x=>actualSpatialValueGate K δ (1/2) (3/4) (Q.f i x)
    ((selectedPositiveH P hn i).value x) ((G.D i hi).z x)
  have hg:=h₁ hB i (G.D i hi)
  have hw:=h₂ hB i (G.D i hi)
  have hDD:LipschitzWith (⟨Real.exp Lc,Real.exp_nonneg _⟩:ℝ≥0) Dd:=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only[Real.dist_eq]
    unfold Dd ActualSpatialCutoffFamily.Ddist
    rw[dite_eq_left hi,dite_eq_left hi]
    exact distance_lipschitz (Q.hM i).1 (G.D i hi).continuous_v (G.competitor i hi) hLc.le x y
  obtain ⟨⟨J,hJ⟩,hLog⟩:=actualSpatial_logGradient_ae (Q.hM i) Dd hDD (F.lower_pos i)
  have hT:F.t i=fun x=>actualSpatialLog (max (F.lower i) (Dd x)):=rfl
  have hTrace₁ (j:ℤ):EqOn (F.chi i j) (fun x=>g x*actualDyadicRho j (F.t i x)) (Q.M i):=by
    intro x hx
    unfold chi actualSpatialChi
    rw[dite_eq_left hi,(Q.B i).eqOn_value hx,(G.H i).A.eqOn_value hx,(G.H i).trace_eq hx,(G.D i hi).Z.eqOn_value hx]
  have hTrace₂ (j:ℤ):EqOn (F.Aroot i j) (fun x=>w x*actualDyadicWide j (F.t i x)) (Q.M i):=by
    intro x hx
    unfold Aroot actualSpatialAroot
    rw[dite_eq_left hi,(Q.B i).eqOn_value hx,(G.H i).A.eqOn_value hx,(G.H i).trace_eq hx,(G.D i hi).Z.eqOn_value hx]
  have hTrace₃ (j:ℤ):EqOn (F.A i j) (fun x=>(w x*actualDyadicWide j (F.t i x))^2) (Q.M i):=by
    intro x hx
    unfold ActualSpatialCutoffFamily.A
    rw[hTrace₂ j hx]
  have hgrad₁ (j:ℤ):intrinsicTraceGradient (Q.M i) (F.chi i j)=
      intrinsicTraceGradient (Q.M i) (fun x=>g x*actualDyadicRho j (F.t i x)):=
    intrinsicTraceGradient_congr_on (Q.hM i) (hTrace₁ j)
  have hgrad₂ (j:ℤ):intrinsicTraceGradient (Q.M i) (F.Aroot i j)=
      intrinsicTraceGradient (Q.M i) (fun x=>w x*actualDyadicWide j (F.t i x)):=
    intrinsicTraceGradient_congr_on (Q.hM i) (hTrace₂ j)
  have hgrad₃ (j:ℤ):intrinsicTraceGradient (Q.M i) (F.A i j)=
      intrinsicTraceGradient (Q.M i) (fun x=>(w x*actualDyadicWide j (F.t i x))^2):=
    intrinsicTraceGradient_congr_on (Q.hM i) (hTrace₃ j)
  have hAEg:=hRad (Q.hM i) (F.I i) g (F.t i) hg.1 hg.2.1 hJ
  have hAEw:=hRad (Q.hM i) (F.I i) w (F.t i) hw.1 hw.2.1 hJ
  let : IsFiniteMeasure μ:=Q.area_finite i
  have hμ:∀ᵐ x∂μ,x∈Q.M i:=Measure.ae_smul_measure (ae_restrict_mem (μ:=μHE[n]) (Q.hM i).1.measurableSet) _
  have hAll:∀ᵐ x∂μ,
      (∑j∈F.I i,‖intrinsicTraceGradient (Q.M i) (F.chi i j) x‖^2)≤
        D*(‖intrinsicTraceGradient (Q.M i) g x‖^2+l₂⁻¹^2*(η x^2*‖intrinsicTraceGradient (Q.M i) U x‖^2))∧
      (∑j∈F.I i,‖intrinsicTraceGradient (Q.M i) (F.Aroot i j) x‖^2)≤
        D*(‖intrinsicTraceGradient (Q.M i) w x‖^2+l₂⁻¹^2*(η x^2*‖intrinsicTraceGradient (Q.M i) U x‖^2))∧
      ∀j∈F.I i,‖intrinsicTraceGradient (Q.M i) (F.A i j) x‖=
        2*Real.sqrt (F.A i j x)*‖intrinsicTraceGradient (Q.M i) (F.Aroot i j) x‖ := by
    filter_upwards [hμ,Measure.ae_smul_measure hAEg _,Measure.ae_smul_measure hAEw _,Measure.ae_smul_measure hLog _] with x hx hG hW' hL
    have hxS: x∈unitSphere n:=(Q.hM i).2.2.1 x hx
    have hUeq:(fun y=>Real.log (Dd y))=U:=by
      funext y
      unfold Dd ActualSpatialCutoffFamily.Ddist
      rw[dite_eq_left hi];rfl
    have hActive (j:ℤ) (hj:j∈F.I i) (hnz:F.chi i j x≠0∨F.Aroot i j x≠0):
        η x=1∧‖intrinsicTraceGradient (Q.M i) (F.t i) x‖^2=l₂⁻¹^2*‖intrinsicTraceGradient (Q.M i) U x‖^2:=by
      have hh:=F.actualSpatial_family_weight_one ha hcap hε hK hδ i hi x hxS j hj hnz
      refine ⟨hh.1,?_⟩
      rw[show intrinsicTraceGradient (Q.M i) (F.t i) x=l₂⁻¹•intrinsicTraceGradient (Q.M i) U x by
        rw[←hUeq];exact hL hx hh.2.1, norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    refine ⟨?_,?_,?_⟩
    · by_cases h:∃j∈F.I i,F.chi i j x≠0
      · obtain ⟨j,hj,hnz⟩:=h
        obtain ⟨hη,hg'⟩:=hActive j hj (Or.inl hnz)
        simp_rw[hgrad₁]
        refine hG.1.trans ?_
        rw[hη,hg',one_pow,one_mul]
        apply mul_le_mul_of_nonneg_left _ hD.le
        apply add_le_add le_rfl
        have hga: g x^2≤1:=(pow_le_pow_left₀ (hg.2.1 x).1 (hg.2.1 x).2 2).trans_eq (one_pow _)
        exact mul_le_of_le_one_left (by positivity) hga
      · push Not at h
        have hz (j:ℤ) (hj:j∈F.I i):intrinsicTraceGradient (Q.M i) (F.chi i j) x=0:=
          actualSpatial_intrinsic_zero (Q.hM i) (fun y=>(F.chi_range i j y).1) (h j hj)
        rw[sum_congr rfl (fun j hj=>by rw[hz j hj,norm_zero,zero_pow (by norm_num:2≠0)]),sum_const_zero]
        positivity
    · by_cases h:∃j∈F.I i,F.Aroot i j x≠0
      · obtain ⟨j,hj,hnz⟩:=h
        obtain ⟨hη,hg'⟩:=hActive j hj (Or.inr hnz)
        simp_rw[hgrad₂]
        refine hW'.2.1.trans ?_
        rw[hη,hg',one_pow,one_mul]
        apply mul_le_mul_of_nonneg_left _ hD.le
        apply add_le_add le_rfl
        have hwa:w x^2≤1:=(pow_le_pow_left₀ (hw.2.1 x).1 (hw.2.1 x).2 2).trans_eq (one_pow _)
        exact mul_le_of_le_one_left (by positivity) hwa
      · push Not at h
        have hz (j:ℤ) (hj:j∈F.I i):intrinsicTraceGradient (Q.M i) (F.Aroot i j) x=0:=
          actualSpatial_intrinsic_zero (Q.hM i) (fun y=>(F.Aroot_range i j y).1) (h j hj)
        rw[sum_congr rfl (fun j hj=>by rw[hz j hj,norm_zero,zero_pow (by norm_num:2≠0)]),sum_const_zero]
        positivity
    · intro j hj
      rw[hgrad₃,hgrad₂,ActualSpatialCutoffFamily.A,hTrace₂ j hx]
      exact hW'.2.2 j hj
  have hGint (u:E (n+2)→ℝ) (hu:ContDiff ℝ ∞ u):Integrable (fun x=>‖intrinsicTraceGradient (Q.M i) u x‖^2) μ:=by
    refine ((integrable_surfaceGradient_sq (Q.hM i) (hu.of_le (by simp))).smul_measure ENNReal.ofReal_ne_top).congr ?_
    filter_upwards[hμ] with x hx
    rw[actualSpatial_intrinsic_smooth_eq (Q.hM i) hu hx]
  have hIntG:=hGint g hg.1
  have hIntW:=hGint w hw.1
  let Maj (u:E (n+2)→ℝ) (x:E (n+2)):=D*(‖intrinsicTraceGradient (Q.M i) u x‖^2+l₂⁻¹^2*(η x^2*‖intrinsicTraceGradient (Q.M i) U x‖^2))
  have hIntE (u:E (n+2)→ℝ) (hu:ContDiff ℝ ∞ u):Integrable (Maj u) μ:=
    ((hGint u hu).add (hUI.const_mul _)).const_mul _
  have hχI:=actualSpatial_integral_family (F.I i) (fun j x=>‖intrinsicTraceGradient (Q.M i) (F.chi i j) x‖^2)
      (fun j _=>(intrinsicTraceGradient_measurable (Q.hM i) _).norm.pow_const 2) (fun _ _ _=>sq_nonneg _)
      (Maj g) (hIntE g hg.1) (hAll.mono fun _ h=>h.1)
  have hWI:=actualSpatial_integral_family (F.I i) (fun j x=>‖intrinsicTraceGradient (Q.M i) (F.Aroot i j) x‖^2)
      (fun j _=>(intrinsicTraceGradient_measurable (Q.hM i) _).norm.pow_const 2) (fun _ _ _=>sq_nonneg _)
      (Maj w) (hIntE w hw.1) (hAll.mono fun _ h=>h.2.1)
  have hEbound (u:E (n+2)→ℝ) (hu:ContDiff ℝ ∞ u) {C₁:ℝ} (hC₁:0≤C₁) (hC':C₁≤E₁+E₂)
      (hEnergy:(∫x,‖intrinsicTraceGradient (Q.M i) u x‖^2∂μ)≤C₁*(1+B)) :
      (∫x,Maj u x∂μ)≤A*(1+B+W):=by
    unfold Maj
    rw[integral_const_mul,integral_add (hGint u hu) (hUI.const_mul _),integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (add_le_add hEnergy (mul_le_mul_of_nonneg_left hUint (by positivity))) hD.le).trans ?_
    unfold A
    have hB':0≤1+B:=by positivity
    have h1':C₁*(1+B)≤(E₁+E₂)*(1+B):=mul_le_mul_of_nonneg_right hC' hB'
    nlinarith [mul_le_mul_of_nonneg_left h1' hD.le,show 0≤D*(1+E₁+E₂)*(W) by positivity,
      show 0≤D*l₂⁻¹^2*(1+B) by positivity,show 0≤D*(1+B) by positivity]
  exact ⟨fun j hj=>⟨hχI.1 j hj,hWI.1 j hj⟩,hχI.2.trans (hEbound g hg.1 hE₁.le (by linarith) hg.2.2.2),
    hWI.2.trans (hEbound w hw.1 hE₂.le (by linarith) hw.2.2.2),hAll.mono (fun _ h=>h.2.2)⟩

end ActualSpatialCutoffFamily
end YauGap.Sampling
