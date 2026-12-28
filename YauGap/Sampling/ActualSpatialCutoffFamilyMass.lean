module

public import YauGap.Sampling.ActualSpatialCutoffCaccioppoli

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

theorem actualSpatial_family_mass (hK:0<K) (hδ:0<δ) (hB:0≤B) (hLc:0<Lc) :
    ∃A:ℝ,0<A∧∀ᶠ i in atTop,
      (∑j∈F.I i,∫y,F.chi i j y∂(P.filtered hn).area i)≤A∧
      (∀j∈F.I i,∀y∈(P.filtered hn).M i,F.chi i j y≠0→
        (1/4:ℝ)<(P.filtered hn).f i y∧(P.filtered hn).f i y<4) := by
  obtain ⟨W,hW,hMass⟩:=actualSpatial_selectedGate_budget P hn hK hδ (by norm_num:(1/8:ℝ)<1/4) (by norm_num)
  refine ⟨4*W,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop G.N] with i hi
  let Q:=P.filtered hn
  let D:=G.D i hi
  let μ:=Q.area i
  let V:=Q.f i
  let H:=(selectedPositiveH P hn i).value
  let Z:=D.z
  let g:=fun x=>actualSpatialValueGate K δ (1/8) (1/4) (V x) (H x) (Z x)
  let S:=Q.M i∩support g
  have hg:= (hMass hB i D).1
  have hS:MeasurableSet S:=(Q.hM i).1.measurableSet.inter (isOpen_ne_fun hg.continuous continuous_const).measurableSet
  let : IsFiniteMeasure μ:=Q.area_finite i
  have hμ:∀ᵐ x∂μ,x∈Q.M i:=Measure.ae_smul_measure (ae_restrict_mem (μ:=μHE[n]) (Q.hM i).1.measurableSet) _
  have hTrace (x:E (n+2)) (hx:x∈Q.M i):∀j,F.chi i j x=g x*actualDyadicRho j (F.t i x):=by
    intro j
    unfold chi
    rw[dite_eq_left hi,actualSpatialChi,(Q.B i).eqOn_value hx,(G.H i).A.eqOn_value hx,
      (G.H i).trace_eq hx,D.Z.eqOn_value hx]
  have hInt (j:ℤ):Integrable (F.chi i j) μ:= (integrable_const (1:ℝ)).mono'
    (F.chi_measurable i j hLc).aestronglyMeasurable
      (Eventually.of_forall fun y=>by rw[Real.norm_of_nonneg (F.chi_range i j y).1];exact (F.chi_range i j y).2)
  have hBound:∀ᵐ y∂μ,∑j∈F.I i,F.chi i j y≤S.indicator (fun _=>4:E (n+2)→ℝ) y:=by
    filter_upwards[hμ] with y hy
    by_cases hs:y∈S
    · rw[indicator_of_mem hs]
      have hC : (∑j∈F.I i,F.chi i j y)≤((F.I i).filter (fun j=>F.chi i j y≠0)).card:=by
        classical
        let J:=(F.I i).filter (fun j=>F.chi i j y≠0)
        rw [←sum_subset (show J⊆F.I i from filter_subset _ _) (fun j hj hj'=>by
          by_contra he
          exact hj' (mem_filter.mpr ⟨hj,he⟩))]
        exact (sum_le_sum (g:=fun _=>(1:ℝ)) (fun j _=>(F.chi_range i j y).2)).trans_eq (by simp [J])
      have hχCard : ((F.I i).filter (fun j=>F.chi i j y≠0)).card≤4:=by
        classical
        refine (Finset.card_le_card (show (F.I i).filter (fun j=>F.chi i j y≠0)⊆
          (F.I i).filter (fun j=>actualDyadicWide j (F.t i y)≠0) from ?_)).trans
            (actualDyadicWide_overlap _ _)
        intro j hj
        obtain ⟨hj,hnz⟩:=mem_filter.mp hj
        have hNZ:=right_ne_zero_of_mul (show g y*actualDyadicRho j (F.t i y)≠0 by rwa[←hTrace y hy])
        have hS := actualSpatialChi_margin (K:=K) (δ:=δ)
            (V:=V y) (H:=H y) (Z:=Z y) (t:=F.t i y) (j:=j)
            (show actualSpatialChi K δ (V y) (H y) (Z y) (F.t i y) j≠0 by
              rw[actualSpatialChi,←hTrace y hy];exact hnz)
        exact mem_filter.mpr ⟨hj,by rw[actualDyadicWide_one (by linarith[hS.2.1]) (by linarith[hS.2.2])];norm_num⟩
      exact hC.trans (by exact_mod_cast hχCard)
    · rw[indicator_of_notMem hs]
      have hg0:g y=0:=notMem_support.mp (fun he=>hs ⟨hy,he⟩)
      simp only[hTrace y hy,hg0,zero_mul,sum_const_zero]
      exact le_rfl
  have hI:Integrable (S.indicator (fun _=>4:E (n+2)→ℝ)) μ:=(integrable_const _).indicator hS
  have hSum:=integral_mono_ae (integrable_finsetSum _ fun j _=>hInt j) hI hBound
  change (∫y,∑j∈F.I i,F.chi i j y∂μ)≤_ at hSum
  rw[integral_finsetSum _ (fun j _=>hInt j),integral_indicator hS] at hSum
  have he:(∫y in S,(4:ℝ)∂μ)=4*μ.real S:=by simp [measureReal_def,mul_comm]
  rw [he] at hSum
  refine ⟨hSum.trans (mul_le_mul_of_nonneg_left ((hMass hB i D).2.2.1) (by norm_num)),?_⟩
  intro j hj y hy h
  have hh := actualSpatialChi_margin (K:=K) (δ:=δ)
      (V:=V y) (H:=H y) (Z:=Z y) (t:=F.t i y) (j:=j)
      (show actualSpatialChi K δ (V y) (H y) (Z y) (F.t i y) j≠0 by rw[actualSpatialChi,←hTrace y hy];exact h)
  exact ⟨((actualSpatialScores_outer hK hδ).mp (fun j=>(hh.1 j).trans (by norm_num))).1,
    ((actualSpatialScores_outer hK hδ).mp (fun j=>(hh.1 j).trans (by norm_num))).2.1⟩

end ActualSpatialCutoffFamily
end YauGap.Sampling
