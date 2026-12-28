module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace YauGap.Spectral

private theorem normal_chain_countable_measure_tests {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    ∃ (I : Type) (_ : Countable I) (φ : I → C(X, ℝ)), ∀ μ ν : FiniteMeasure X,
      (∀ i, (∫ x, φ i x ∂μ) = ∫ x, φ i x ∂ν) → μ = ν := by
  classical
  obtain ⟨basis, hBasis⟩ := exists_seq_basis X
  let I := {p : ℕ × ℕ // closure (basis p.1) ⊆ basis p.2}
  let U (j : I) := basis j.1.1
  let V (j : I) := basis j.1.2
  have hOpenBasis (n : ℕ) : IsOpen (basis n) := hBasis.isOpen (mem_range_self n)
  have hClose (j : I) : closure (U j) ⊆ V j := j.2
  have hTest (j : I) : ∃ g : C(X, ℝ), EqOn g 0 (V j)ᶜ ∧ EqOn g 1 (closure (U j)) ∧
      ∀ x, g x ∈ Icc 0 1 :=
    exists_continuous_zero_one_of_isClosed (hOpenBasis j.1.2).isClosed_compl isClosed_closure
      (disjoint_left.mpr fun _ hx hy => hx (hClose j hy))
  choose g hZero hOne hRange using hTest
  let φ (T : Finset I) : C(X, ℝ) :=
    ⟨fun x => 1 - ∏ j ∈ T, (1 - g j x), continuous_const.sub
      (continuous_finsetProd T fun j _ => continuous_const.sub (g j).continuous)⟩
  refine ⟨Finset I, inferInstance, φ, fun μ ν hEq => ?_⟩
  have hφ (T : Finset I) (x : X) : φ T x ∈ Icc 0 1 := by
    have h₀ (j : I) (_ : j ∈ T) : 0 ≤ 1 - g j x := sub_nonneg.mpr (hRange j x).2
    have h₁ (j : I) (_ : j ∈ T) : 1 - g j x ≤ 1 := sub_le_self _ (hRange j x).1
    exact ⟨sub_nonneg.mpr (Finset.prod_le_one₀ h₀ h₁), sub_le_self _ (Finset.prod_nonneg h₀)⟩
  have hCover {O : Set X} (hO : IsOpen O) {x : X} (hx : x ∈ O) :
      ∃ j : I, x ∈ U j ∧ V j ⊆ O := by
    obtain ⟨V', ⟨k, rfl⟩, hk, hkO⟩ := hBasis.exists_subset_of_mem_open hx hO
    obtain ⟨W, hWo, hxW, hW⟩ := normal_exists_closure_subset isClosed_singleton
      (hOpenBasis k) (singleton_subset_iff.mpr hk)
    obtain ⟨U', ⟨l, rfl⟩, hl, hlW⟩ :=
      hBasis.exists_subset_of_mem_open (hxW (mem_singleton_self x)) hWo
    exact ⟨⟨(l, k), (closure_mono hlW).trans hW⟩, hl, hkO⟩
  have hCut {O K : Set X} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O) :
      ∃ T : Finset I, EqOn (φ T) 1 K ∧ EqOn (φ T) 0 Oᶜ := by
    choose j hj hjO using fun x : K => hCover hO (hKO x.property)
    obtain ⟨S, hS⟩ := hK.elim_finite_subcover (fun x : K => U (j x))
      (fun x => hOpenBasis (j x).1.1) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hj ⟨x, hx⟩⟩)
    let T := S.image j
    refine ⟨T, ?_, ?_⟩
    · intro x hx
      obtain ⟨z, hz, hzX⟩ := mem_iUnion₂.mp (hS hx)
      have hzT : j z ∈ T := Finset.mem_image.mpr ⟨z, hz, rfl⟩
      have hP : (∏ k ∈ T, (1 - g k x)) = 0 :=
        Finset.prod_eq_zero hzT (by rw [hOne (j z) (subset_closure hzX), Pi.one_apply, sub_self])
      change 1 - (∏ k ∈ T, (1 - g k x)) = 1
      rw [hP, sub_zero]
    · intro x hx
      have hP : (∏ k ∈ T, (1 - g k x)) = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hk
        rw [hZero (j z) (show x ∈ (V (j z))ᶜ from fun h => hx (hjO z h)), Pi.zero_apply, sub_zero]
      change 1 - (∏ k ∈ T, (1 - g k x)) = 0
      rw [hP, sub_self]
  have hLe (a b : FiniteMeasure X) (hEq : ∀ T, (∫ x, φ T x ∂a) = ∫ x, φ T x ∂b) :
      (a : Measure X) ≤ (b : Measure X) := by
    have hOpen (O : Set X) (hO : IsOpen O) : (a : Measure X) O ≤ (b : Measure X) O := by
      rw [hO.measure_eq_iSup_isCompact (a : Measure X)]
      refine iSup_le fun K => iSup_le fun hKO => iSup_le fun hK => ?_
      obtain ⟨T, h1, h0⟩ := hCut hO hK hKO
      have hInt (δ : FiniteMeasure X) : Integrable (φ T) (δ : Measure X) := by
        refine (integrable_const (1 : ℝ)).mono' (φ T).continuous.aestronglyMeasurable
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (hφ T x).1]
        exact (hφ T x).2
      have hLo : (a : Measure X).real K ≤ ∫ x, φ T x ∂a := by
        rw [← integral_indicator_one hK.measurableSet]
        refine integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet)
          (hInt a) (fun x => ?_)
        by_cases hx : x ∈ K
        · rw [indicator_of_mem hx, h1 hx]
        · rw [indicator_of_notMem hx]
          exact (hφ T x).1
      have hHi : (∫ x, φ T x ∂b) ≤ (b : Measure X).real O := by
        rw [← integral_indicator_one hO.measurableSet]
        refine integral_mono (hInt b) ((integrable_const (1 : ℝ)).indicator hO.measurableSet)
          (fun x => ?_)
        by_cases hx : x ∈ O
        · rw [indicator_of_mem hx]
          exact (hφ T x).2
        · rw [indicator_of_notMem hx, h0 hx, Pi.zero_apply]
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
        (hLo.trans ((hEq T).le.trans hHi))
    refine Measure.le_iff.mpr fun S _ => ?_
    rw [S.measure_eq_iInf_isOpen (b : Measure X)]
    exact le_iInf₂ fun O hSO => le_iInf fun hO => (measure_mono hSO).trans (hOpen O hO)
  exact Subtype.ext (le_antisymm (hLe μ ν hEq) (hLe ν μ fun T => (hEq T).symm))

/-- All the positive finite measures of a chain admit a common weakly
convergent subsequence. This uses the true weak topology of finite
measures and the countable separating family of continuous cutoff tests. -/
theorem normal_chain_finite_measure_subsequence {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ι : Type*} [Finite ι]
    (μ : ℕ → ι → FiniteMeasure X) (C : ℝ≥0) (hC : ∀ i j, (μ i j).mass ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ η : ι → FiniteMeasure X, ∀ j,
      Tendsto (fun i => μ (σ i) j) atTop (𝓝 (η j)) := by
  let K := {a : FiniteMeasure X | a.mass ≤ C}
  let : CompactSpace K := isCompact_iff_compactSpace.mp
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace X C)
  obtain ⟨I, hI, φ, hSep⟩ := normal_chain_countable_measure_tests (X := X)
  let : Countable I := hI
  let : Encodable I := Encodable.ofCountable I
  have hM : MetrizableSpace K := Metric.PiNatEmbed.TopologicalSpace.MetrizableSpace.of_countable_separating
    (fun i (a : K) => ∫ x, φ i x ∂(a : FiniteMeasure X))
    (fun i => (FiniteMeasure.continuous_integral_of_compactSpace (φ i)).comp continuous_subtypeVal)
    (fun a b hab => by
      by_contra! hEq
      exact hab (Subtype.ext (hSep a b hEq)))
  let μ' (i : ℕ) (j : ι) : K := ⟨μ i j, hC i j⟩
  obtain ⟨η, σ, hσ, hT⟩ := CompactSpace.tendsto_subseq μ'
  exact ⟨σ, hσ, fun j => (η j).val, fun j =>
    (continuous_subtypeVal.tendsto (η j)).comp (tendsto_pi_nhds.mp hT j)⟩

/-- A finite collection of positive measures and a finite collection of
signed gradient or tensor components admit one common subsequence. For
the signed components we extract the two genuine Jordan parts and take
their difference after the positive-measure limit. -/
theorem normal_chain_joint_measure_subsequence {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ι κ : Type*} [Finite ι] [Finite κ]
    (μ : ℕ → ι → FiniteMeasure X) (m : ℕ → κ → SignedMeasure X) (C : ℝ≥0)
    (hC : ∀ i j, (μ i j).mass ≤ C) (hM : ∀ i j, (m i j).variation univ ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ η : ι → FiniteMeasure X, ∃ lim : κ → SignedMeasure X,
      (∀ j, Tendsto (fun i => μ (σ i) j) atTop (𝓝 (η j))) ∧
      ∀ j (φ : C(X, ℝ)), Tendsto (fun i => ∫ᵛ x, φ x ∂•(m (σ i) j)) atTop
        (𝓝 (∫ᵛ x, φ x ∂•(lim j))) := by
  let pos (i : ℕ) (j : κ) : FiniteMeasure X := ⟨(m i j).toJordanDecomposition.posPart, inferInstance⟩
  let neg (i : ℕ) (j : κ) : FiniteMeasure X := ⟨(m i j).toJordanDecomposition.negPart, inferInstance⟩
  let F (i : ℕ) : ι ⊕ (κ ⊕ κ) → FiniteMeasure X := Sum.elim (μ i) (Sum.elim (pos i) (neg i))
  have hMass (i : ℕ) (j : κ) : ((pos i j : Measure X) + (neg i j : Measure X)) univ ≤ C := by
    change (m i j).totalVariation univ ≤ C
    rw [SignedMeasure.totalVariation_eq_variation]
    exact hM i j
  have hPart (i : ℕ) (j : κ) : (pos i j).mass ≤ C ∧ (neg i j).mass ≤ C := by
    have hS := hMass i j
    rw [add_apply] at hS
    constructor
    · exact ENNReal.toNNReal_mono ENNReal.coe_ne_top ((le_self_add).trans hS)
    · exact ENNReal.toNNReal_mono ENNReal.coe_ne_top ((le_add_self).trans hS)
  have hF (i : ℕ) (j : ι ⊕ (κ ⊕ κ)) : (F i j).mass ≤ C := by
    rcases j with j | (j | j)
    · exact hC i j
    · exact (hPart i j).1
    · exact (hPart i j).2
  obtain ⟨σ, hσ, r, hr⟩ := normal_chain_finite_measure_subsequence F C hF
  let p (j : κ) := r (Sum.inr (Sum.inl j))
  let q (j : κ) := r (Sum.inr (Sum.inr j))
  let lim (j : κ) := (p j : Measure X).toSignedMeasure - (q j : Measure X).toSignedMeasure
  refine ⟨σ, hσ, fun j => r (Sum.inl j), lim, fun j => hr (Sum.inl j), fun j φ => ?_⟩
  let B := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  have hFlip : B.flip = B := by
    ext
    simp [B, smul_eq_mul]
  have hI (δ : FiniteMeasure X) : ((δ : Measure X).toSignedMeasure).Integrable φ := by
    change Integrable φ ((δ : Measure X).toSignedMeasure).variation
    rw [Measure.variation_toSignedMeasure]
    exact φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hSplit (a b : FiniteMeasure X) :
      (∫ᵛ x, φ x ∂•((a : Measure X).toSignedMeasure - (b : Measure X).toSignedMeasure)) =
        (∫ x, φ x ∂a) - ∫ x, φ x ∂b := by
    change (∫ᵛ x, φ x ∂[B; (a : Measure X).toSignedMeasure - (b : Measure X).toSignedMeasure]) = _
    rw [← hFlip, VectorMeasure.integral_sub_vectorMeasure (hI a) (hI b)]
    simp only [B, VectorMeasure.integral_toSignedMeasure]
  have hJordan (i : ℕ) : m i j =
      (pos i j : Measure X).toSignedMeasure - (neg i j : Measure X).toSignedMeasure :=
    (SignedMeasure.toSignedMeasure_toJordanDecomposition (m i j)).symm
  simp_rw [hJordan, lim, hSplit]
  exact (FiniteMeasure.tendsto_integral_of_compactSpace φ (hr (Sum.inr (Sum.inl j)))).sub
    (FiniteMeasure.tendsto_integral_of_compactSpace φ (hr (Sum.inr (Sum.inr j))))

end YauGap.Spectral
