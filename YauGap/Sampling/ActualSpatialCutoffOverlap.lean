module

public import YauGap.Sampling.ActualSpatialCutoffFamilyMass

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Contacts YauGap.Normalization YauGap.Harmonic
variable {n:ℕ} {M:ℕ→Set (E (n+2))} {hM:∀i,Hypersurface (M i)}
variable {P:SelectedPhysicalData M hM} {hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ} {L:ℝ≥0}

namespace ActualSpatialCutoffFamily
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L} {a C Lc ε:ℝ}
  (F:ActualSpatialCutoffFamily G a C Lc ε)

theorem actualSpatial_family_overlap (i:ℕ) (x:E (n+2)) :
    ((F.I i).filter (fun j=>F.Aroot i j x≠0)).card≤4∧
    ((F.I i).filter (fun j=>F.chi i j x≠0)).card≤4:=by
  classical
  by_cases hi:G.N≤ i
  · have h₁:((F.I i).filter (fun j=>actualDyadicWide j (F.t i x)≠0)).card≤4:=actualDyadicWide_overlap _ _
    constructor
    · refine (Finset.card_le_card (show (F.I i).filter (fun j=>F.Aroot i j x≠0)⊆
        (F.I i).filter (fun j=>actualDyadicWide j (F.t i x)≠0) from ?_)).trans h₁
      intro j hj
      obtain ⟨hj,hnz⟩:=mem_filter.mp hj
      unfold Aroot at hnz;rw[dite_eq_left hi,actualSpatialAroot] at hnz
      exact mem_filter.mpr ⟨hj,right_ne_zero_of_mul hnz⟩
    · refine (Finset.card_le_card (show (F.I i).filter (fun j=>F.chi i j x≠0)⊆
        (F.I i).filter (fun j=>actualDyadicWide j (F.t i x)≠0) from ?_)).trans h₁
      intro j hj
      obtain ⟨hj,hnz⟩:=mem_filter.mp hj
      unfold chi at hnz;rw[dite_eq_left hi] at hnz
      have h:=actualSpatialChi_margin hnz
      exact mem_filter.mpr ⟨hj,by rw[actualDyadicWide_one (by linarith[h.2.1]) (by linarith[h.2.2])];norm_num⟩
  · simp [I,hi]

theorem actualSpatial_family_support_mass (hK:0<K) (hδ:0<δ) (hB:0≤B) (hLc:0<Lc):
    ∃W:ℝ,0<W∧∀ᶠ i in atTop,∑j∈F.I i,((P.filtered hn).area i).real (support (F.chi i j))≤W:=by
  obtain ⟨A,hA,hGate⟩:=actualSpatial_selectedGate_budget P hn hK hδ (by norm_num : (1/8:ℝ)<1/4) (by norm_num)
  refine ⟨4*A,by positivity,?_⟩
  filter_upwards[eventually_ge_atTop G.N] with i hi
  let Q:=P.filtered hn
  let μ:=Q.area i
  let g:=fun x=>actualSpatialValueGate K δ (1/8) (1/4) (Q.f i x) ((selectedPositiveH P hn i).value x) ((G.D i hi).z x)
  let S:=Q.M i∩support g
  have hS:MeasurableSet S:=(Q.hM i).1.measurableSet.inter (isOpen_ne_fun (hGate hB i (G.D i hi)).1.continuous continuous_const).measurableSet
  let : IsFiniteMeasure μ:=Q.area_finite i
  have hμ:∀ᵐ x∂μ,x∈Q.M i:=Measure.ae_smul_measure (ae_restrict_mem (μ:=μHE[n]) (Q.hM i).1.measurableSet) _
  let B (j:ℤ):Set (E (n+2)):=support (F.chi i j)
  have hBmeas (j:ℤ):MeasurableSet (B j):=(measurableSet_eq_fun (F.chi_measurable i j hLc) measurable_const).compl
  have hInt (j:ℤ):Integrable ((B j).indicator (fun _=>1:E (n+2)→ℝ)) μ:=(integrable_const _).indicator (hBmeas j)
  have hI:Integrable (S.indicator (fun _=>4:E (n+2)→ℝ)) μ:=(integrable_const _).indicator hS
  have hIntEq (j:ℤ):(∫x,(B j).indicator (fun _=>1:E (n+2)→ℝ) x∂μ)=μ.real (B j):=by rw[integral_indicator (hBmeas j)];simp [measureReal_def]
  have hMajor:∀ᵐ x∂μ,∑j∈F.I i,(B j).indicator (fun _=>1:E (n+2)→ℝ) x≤S.indicator (fun _=>4:E (n+2)→ℝ) x:=by
    classical
    filter_upwards[hμ] with x hx
    let J:=(F.I i).filter (fun j=>F.chi i j x≠0)
    have hsums:(∑j∈F.I i,(B j).indicator (fun _=>1:E (n+2)→ℝ) x)=(J.card:ℝ):=by
      rw[←sum_subset (show J⊆F.I i from filter_subset _ _) (fun j hj hnj=>by
        apply indicator_of_notMem
        intro h
        exact hnj (mem_filter.mpr ⟨hj,h⟩))]
      have he:(∑j∈J,(B j).indicator (fun _=>1:E (n+2)→ℝ) x)=∑j∈J,(1:ℝ):=
        sum_congr rfl (fun j hj=>indicator_of_mem (show x∈B j from (mem_filter.mp hj).2) _)
      rw[he]
      simp
    rw[hsums]
    by_cases h:x∈S
    · rw[indicator_of_mem h]
      exact_mod_cast (F.actualSpatial_family_overlap i x).2
    · rw[indicator_of_notMem h]
      have h0:g x=0:=notMem_support.mp (fun he=>h ⟨hx,he⟩)
      have hχ (j:ℤ):F.chi i j x=g x*actualDyadicRho j (F.t i x):=by
        unfold chi actualSpatialChi
        rw[dite_eq_left hi,(Q.B i).eqOn_value hx,(G.H i).A.eqOn_value hx,(G.H i).trace_eq hx,(G.D i hi).Z.eqOn_value hx]
      have hJ:J=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hj,hnz⟩:=mem_filter.mp hj
        exact hnz (by rw[hχ,h0,zero_mul])
      simp [hJ]
  have hIntMajor:=integral_mono_ae (integrable_finsetSum _ (fun j _=>hInt j)) hI hMajor
  change (∫x,∑j∈F.I i,(B j).indicator (fun _=>1:E (n+2)→ℝ) x∂μ)≤_ at hIntMajor
  rw[integral_finsetSum _ (fun j _=>hInt j),integral_indicator hS] at hIntMajor
  simp_rw[hIntEq] at hIntMajor
  have he:(∫x in S,4∂μ)=4*μ.real S:=by simp[measureReal_def,mul_comm]
  rw[he] at hIntMajor
  exact hIntMajor.trans (mul_le_mul_of_nonneg_left ((hGate hB i (G.D i hi)).2.2.1) (by norm_num))

end ActualSpatialCutoffFamily
end YauGap.Sampling
