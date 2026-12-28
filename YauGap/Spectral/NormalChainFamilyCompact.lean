module

public import YauGap.Spectral.NormalChainFamily

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff NNReal ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ}
local notation "S" => BesselTraceSphere (E (n+2))
local notation "I" => NormalChainIndex n

theorem normal_chain_index_zero (n:ℕ) : (0:ℤ)  ∈  normalChainWindow n 0 := by
  simp only [normalChainWindow,mem_Icc,Nat.cast_zero,add_zero,sub_zero]
  omega

theorem normal_chain_index_prev (n:ℕ) : (-1:ℤ)  ∈  normalChainWindow n 0 := by
  simp only [normalChainWindow,mem_Icc,Nat.cast_zero,add_zero,sub_zero]
  omega

theorem normal_chain_real_mass_le (μ:Measure S) [IsFiniteMeasure μ] (K:ℝ) (h:μ.real univ ≤ K) :
    μ univ ≤ ENNReal.ofReal K := by
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] using ENNReal.ofReal_le_ofReal h

theorem normal_chain_signed_finite (m:SignedMeasure S) : IsFiniteMeasure m.variation := by
  rw [← SignedMeasure.totalVariation_eq_variation]
  infer_instance

namespace NormalChainFamily

variable {M:ℕ → Set (E (n+2))} {hM:∀ i,Hypersurface (M i)}
variable {r:ℕ → ℝ} {a:∀ i,ℤ → testSpace (hM i)}

noncomputable def reindex (A:NormalChainFamily M hM r a) (σ:ℕ → ℕ) :
    NormalChainFamily (M∘σ) (fun i=>hM (σ i)) (r∘σ) (fun i=>a (σ i)) :=
  ⟨fun i=>A.c (σ i),fun i=>A.hc (σ i),fun i=>A.pair (σ i),A.K,A.Knonneg,
    fun i=>A.jetBound (σ i),fun i=>A.offsetBound (σ i),fun i=>A.gradientBound (σ i),
    fun i=>A.valueBound (σ i),fun i=>A.areaH1Bound (σ i),fun i=>A.bulkBound (σ i),
    fun i=>A.bulkDivBound (σ i),fun i=>A.areaBound (σ i),fun i=>A.areaDivBound (σ i)⟩

noncomputable def centralMixed (A:NormalChainFamily M hM r a) (i:ℕ) : SignedMeasure S :=
  normalChainPhysicalMixedMeasure (A.pair i ⟨-1,normal_chain_index_prev n⟩) (A.pair i ⟨0,normal_chain_index_zero n⟩)

/-- Finite simultaneous actual physical limits, including the two
centered trace measures and the signed adjacent mixed bulk measure. -/
theorem extract (A:NormalChainFamily M hM r a) :
    ∃ σ:ℕ → ℕ,StrictMono σ ∧ ∃ P:I → sphereMeanZeroSpace n, ∃ d:I → ℝ,
      ∃ η:I → FiniteMeasure S, ∃ z om:FiniteMeasure S, ∃ m:SignedMeasure S,
      (∀ j y,Tendsto (fun i=>⟪normalChainBulkJet (hM (σ i)) (r (σ i)) (a (σ i) (j.val+1)),y⟫_ℝ)
        atTop (𝓝 ⟪P j,y⟫_ℝ)) ∧
      (∀ j,Tendsto (fun i=>sphereValueL2 n (normalChainBulkJet (hM (σ i)) (r (σ i)) (a (σ i) (j.val+1))).val)
        atTop (𝓝 (sphereValueL2 n (P j).val))) ∧
      (∀ j,Tendsto (fun i=>(A.pair (σ i) j).d) atTop (𝓝 (d j))) ∧
      (∀ j,NormalChainWeakMeasure (fun i=>(A.bulk (σ i) j:Measure S)) (η j:Measure S)) ∧
      NormalChainWeakMeasure (fun i=>(A.z (σ i) ⟨0,normal_chain_index_zero n⟩:Measure S)) z ∧
      NormalChainWeakMeasure (fun i=>(A.om (σ i) ⟨0,normal_chain_index_zero n⟩:Measure S)) om ∧
      (∀ f:S → ℝ,Continuous f → (∃ C:ℝ,∀ y,|f y| ≤ C) → 
        Tendsto (fun i=>∫ᵛ y,f y ∂•A.centralMixed (σ i)) atTop (𝓝 (∫ᵛ y,f y ∂•m))) := by
  let j0 : I := ⟨0,normal_chain_index_zero n⟩
  let jm : I := ⟨-1,normal_chain_index_prev n⟩
  let p i (j:I) := normalChainBulkJet (hM i) (r i) (a i (j.val+1))
  let d i (j:I) := (A.pair i j).d
  let μ i (j:I⊕Bool) : FiniteMeasure S := Sum.elim (A.bulk i) (fun b=>if b then A.om i j0 else A.z i j0) j
  let m i (_:Unit) := A.centralMixed i
  let K : ℝ≥0 := Real.toNNReal (2*A.K)
  have hK : (K:ℝ≥0∞)=ENNReal.ofReal (2*A.K) := rfl
  have hμ (i:ℕ) (j:I⊕Bool) : (μ i j).mass ≤ K := by
    apply ENNReal.coe_le_coe.mp
    rw [FiniteMeasure.ennreal_mass,hK]
    apply normal_chain_real_mass_le
    have hB : ((μ i j : Measure S).real univ) ≤ A.K := by
      rcases j with j|b
      · exact A.bulk_mass i j
      · cases b
        · exact A.z_mass i j0
        · exact A.om_mass i j0
    linarith only [hB,A.Knonneg]
  have hm (i:ℕ) (_:Unit) : (m i ()).variation univ ≤ K := by
    change (A.centralMixed i).variation univ ≤ _
    rw [hK]
    have h := normal_chain_physical_mixed_variation (A.pair i jm) (A.pair i j0)
    let : IsFiniteMeasure (A.pair i jm).bulkEnergy := (A.pair i jm).bulkEnergy_finite
    let : IsFiniteMeasure (A.pair i j0).bulkEnergy := (A.pair i j0).bulkEnergy_finite
    have hp : (normalChainSphericalMeasure (A.pair i jm).bulkEnergy) univ ≤ ENNReal.ofReal A.K :=
      normal_chain_real_mass_le _ _ (A.bulk_mass i jm)
    have hq : (normalChainSphericalMeasure (A.pair i j0).bulkEnergy) univ ≤ ENNReal.ofReal A.K :=
      normal_chain_real_mass_le _ _ (A.bulk_mass i j0)
    refine (h univ).trans ?_
    rw [Measure.add_apply,show 2*A.K=A.K+A.K by ring,ENNReal.ofReal_add A.Knonneg A.Knonneg]
    exact add_le_add hp hq
  obtain ⟨σ,hσ,P,D,ν,τ,hPw,hPs,hD,hν,hτ⟩ := normal_chain_joint_extraction p d μ m A.K A.K A.Knonneg A.Knonneg
    A.jetBound A.offsetBound K hμ hm
  refine ⟨σ,hσ,P,D,fun j=>ν (.inl j),ν (.inr false),ν (.inr true),τ (),hPw,hPs,hD,?_,?_,?_,?_⟩
  · intro j
    exact normal_chain_finite_measure_weak _ _ (hν (.inl j))
  · exact normal_chain_finite_measure_weak _ _ (hν (.inr false))
  · exact normal_chain_finite_measure_weak _ _ (hν (.inr true))
  · intro f hf _
    exact hτ () (show C(S,ℝ) from ⟨f,hf⟩)

end NormalChainFamily

end YauGap.Spectral
