module

public import YauGap.Spectral.NormalChainSphereRellich
public import YauGap.Spectral.NormalChainMeasureCompactness
public import YauGap.Spectral.NormalChainSphereMeasure
public import YauGap.Spectral.NormalChainLimit

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff NNReal ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit

namespace YauGap.Spectral

variable {n : ℕ}
local notation "S" => BesselTraceSphere (E (n+2))

/-- Finite simultaneous extraction of the actual sphere mean-zero
weak jets, their scalar compact limit, offsets, and all positive and
signed weak measures. One common subsequence is used throughout. -/
theorem normal_chain_joint_extraction {ι κ ιs:Type*} [Finite ι] [Finite κ] [Finite ιs]
    (p : ℕ→ι→sphereMeanZeroSpace n) (d : ℕ→ι→ℝ)
    (μ : ℕ→κ→FiniteMeasure S) (m : ℕ→ιs→SignedMeasure S)
    (K D : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hp : ∀ i j,‖p i j‖ ≤ K) (hd : ∀ i j,|d i j| ≤ D)
    (B : ℝ≥0) (hμ : ∀ i j,(μ i j).mass ≤ B) (hm : ∀ i j,(m i j).variation univ ≤ B) :
    ∃ σ:ℕ→ℕ,StrictMono σ ∧ ∃ P:ι→sphereMeanZeroSpace n,∃ a:ι→ℝ,
      ∃ ν:κ→FiniteMeasure S,∃ τ:ιs→SignedMeasure S,
      (∀ j y,Tendsto (fun i=>⟪p (σ i) j,y⟫_ℝ) atTop (𝓝 ⟪P j,y⟫_ℝ)) ∧
      (∀ j,Tendsto (fun i=>sphereValueL2 n (p (σ i) j).val) atTop (𝓝 (sphereValueL2 n (P j).val))) ∧
      (∀ j,Tendsto (fun i=>d (σ i) j) atTop (𝓝 (a j))) ∧
      (∀ j,Tendsto (fun i=>μ (σ i) j) atTop (𝓝 (ν j))) ∧
      (∀ j (φ:C(S,ℝ)),Tendsto (fun i=>∫ᵛ x,φ x ∂•m (σ i) j) atTop (𝓝 (∫ᵛ x,φ x ∂•τ j))) := by
  obtain ⟨σ,hσ,P,hP⟩ := normal_chain_sphere_joint_subsequence p K hK hp
  let A := Icc (-D) D
  let : CompactSpace A := isCompact_iff_compactSpace.mp isCompact_Icc
  let d' (i:ℕ) (j:ι) : A := ⟨d (σ i) j,abs_le.mp (hd _ _)⟩
  obtain ⟨a,γ,hγ,hT⟩ := CompactSpace.tendsto_subseq d'
  have hDT (j:ι) : Tendsto (fun i=>d (σ (γ i)) j) atTop (𝓝 ((a j):ℝ)) :=
    (continuous_subtypeVal.tendsto _).comp ((continuous_apply j).tendsto _ |>.comp hT)
  let μ' i := μ (σ (γ i))
  let m' i := m (σ (γ i))
  obtain ⟨θ,hθ,ν,τ,hν,hτ⟩ := normal_chain_joint_measure_subsequence μ' m' B
    (fun i j=>hμ _ _) (fun i j=>hm _ _)
  refine ⟨σ ∘ γ ∘ θ,hσ.comp (hγ.comp hθ),P,fun j=>a j,ν,τ,?_,?_,?_,hν,hτ⟩
  · intro j y
    exact ((hP j).1 y).comp ((hγ.comp hθ).tendsto_atTop)
  · intro j
    exact (hP j).2.comp ((hγ.comp hθ).tendsto_atTop)
  · intro j
    exact (hDT j).comp hθ.tendsto_atTop

/-- The standard weak convergence of finite positive measures on the
compact true sphere yields the exact bounded continuous test interface. -/
theorem normal_chain_finite_measure_weak {X:Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ→FiniteMeasure X) (ν : FiniteMeasure X)
    (h:Tendsto μ atTop (𝓝 ν)) :
    NormalChainWeakMeasure (fun i=>(μ i:Measure X)) (ν:Measure X) := by
  intro f hf hB
  exact FiniteMeasure.tendsto_integral_of_compactSpace (show C(X,ℝ) from ⟨f,hf⟩) h

end YauGap.Spectral
