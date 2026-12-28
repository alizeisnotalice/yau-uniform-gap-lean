module

public import YauGap.Spectral.NormalChainFamilyRegular
public import YauGap.Spectral.NormalChainCentralCubic
public import YauGap.Spectral.NormalChainZeroEnergy
public import YauGap.Spectral.NormalChainConstantLimit

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff NNReal ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ}
local notation "S" => BesselTraceSphere (E (n+2))
local notation "I" => NormalChainIndex n

theorem normal_chain_index_zero_terminal (n:ℕ) : (0:ℤ) ∈ normalChainWindow n n := by
  rw [normal_chain_terminal_window]
  norm_num

namespace NormalChainFamily

variable {M:ℕ → Set (E (n+2))} {hM:∀ i,Hypersurface (M i)}
variable {r:ℕ → ℝ} {a:∀ i,ℤ → testSpace (hM i)}

/-- Actual elimination along the common extracted subsequence. The
growth, moving limits, both cubic tests, and area centering are all
theorems on these original physical normal pairs. -/
theorem eliminate (A:NormalChainFamily M hM r a) (hn:0<n)
    (hr:∀ i,0<r i)
    (hPair:∀ i j,-((n:ℤ)+4) ≤ j → j<(n:ℤ)+4 → IsNormalPair (hM i)
      (embed (hM i) (a i j)).val (r i • (embed (hM i) (a i (j+1))).val))
    (hD:∀ j,Tendsto (fun i=>B (hM i) (a i j) (a i j)) atTop (𝓝 0))
    (K:ℝ) (hK:0 ≤ K) (hNorm:∀ i j,-((n:ℤ)+4) ≤ j → j ≤ (n:ℤ)+4 → ‖embed (hM i) (a i j)‖ ≤ K)
    (p:I → sphereMeanZeroSpace n) (d:I → ℝ) (η:I → FiniteMeasure S)
    (z om:FiniteMeasure S) (m:SignedMeasure S)
    (hP:∀ j y,Tendsto (fun i=>⟪normalChainBulkJet (hM i) (r i) (a i (j.val+1)),y⟫_ℝ) atTop (𝓝 ⟪p j,y⟫_ℝ))
    (hF:∀ j,Tendsto (fun i=>sphereValueL2 n (normalChainBulkJet (hM i) (r i) (a i (j.val+1))).val) atTop (𝓝 (sphereValueL2 n (p j).val)))
    (hd:∀ j,Tendsto (fun i=>(A.pair i j).d) atTop (𝓝 (d j)))
    (hη:∀ j,NormalChainWeakMeasure (fun i=>(A.bulk i j:Measure S)) (η j:Measure S))
    (hz:NormalChainWeakMeasure (fun i=>(A.z i ⟨0,normal_chain_index_zero n⟩:Measure S)) z)
    (ho:NormalChainWeakMeasure (fun i=>(A.om i ⟨0,normal_chain_index_zero n⟩:Measure S)) om)
    (hm:∀ f:S → ℝ,Continuous f → (∃ C:ℝ,∀ y,|f y| ≤ C) → 
      Tendsto (fun i=>∫ᵛ y,f y ∂•A.centralMixed i) atTop (𝓝 (∫ᵛ y,f y ∂•m))) :
    Tendsto (fun i=>normalChainFullValue (normalChainBulkJet (hM i) (r i) (a i 1)) (A.pair i ⟨0,normal_chain_index_zero n⟩).d)
      atTop (𝓝 0) := by
  let jm:I := ⟨-1,normal_chain_index_prev n⟩
  let j0:I := ⟨0,normal_chain_index_zero n⟩
  obtain ⟨W,hW,hRep,hEn⟩ := A.regular_limit hn hr hPair hD K hK hNorm p d η hP hF hd hη j0 (normal_chain_index_zero_terminal n)
  let P i := A.pair i jm
  let Q i := A.pair i j0
  let w i (y:S) := (Q i).v y.val
  let W' (y:S) := W y.val
  let z' i := normalChainPhysicalArea (Q i)
  let ζ i := normalChainSphericalMeasure (normalChainAreaDivergence (M i) (Q i).a)
  let e (j:I) i := normalChainSphericalMeasure (A.pair i j).bulkEnergy
  let b (j:I) i := normalChainSphericalMeasure (A.pair i j).divergenceMass
  let : ∀ j i,IsFiniteMeasure (e j i) := fun j i=>by
    dsimp only [e]
    let : IsFiniteMeasure (A.pair i j).bulkEnergy := (A.pair i j).bulkEnergy_finite
    infer_instance
  let : ∀ j i,IsFiniteMeasure (b j i) := fun j i=>by
    dsimp only [b]
    let : IsFiniteMeasure (A.pair i j).divergenceMass := (A.pair i j).divergenceMass_finite
    infer_instance
  let : ∀ i,IsFiniteMeasure (z' i) := fun i=>normal_chain_physical_area_finite _
  let : ∀ i,IsFiniteMeasure (ζ i) := fun i=>by
    dsimp only [ζ]
    let : IsFiniteMeasure (normalChainAreaDivergence (M i) (Q i).a) :=
      normal_chain_area_divergence_finite (hM i) (Q i).a (Q i).ha
    infer_instance
  have he (j:I) (i:ℕ) : e j i univ ≤ ENNReal.ofReal A.K :=
    normal_chain_real_mass_le _ _ (A.bulk_mass i j)
  have hb (j:I) (i:ℕ) : b j i univ ≤ ENNReal.ofReal A.K := by
    apply normal_chain_real_mass_le
    change (normalChainSphericalMeasure (A.pair i j).divergenceMass).real univ ≤ _
    rw [measureReal_def,normal_chain_spherical_measure_mass _ (A.pair i j).divergenceMass_support,← measureReal_def]
    exact A.bulkDivBound i j
  have hz' (i:ℕ) : z' i univ ≤ ENNReal.ofReal A.K :=
    normal_chain_real_mass_le _ _ (A.z_mass i j0)
  have hζ (i:ℕ) : ζ i univ ≤ ENNReal.ofReal A.K := by
    apply normal_chain_real_mass_le
    have hSup : ∀ᵐ y ∂normalChainAreaDivergence (M i) (Q i).a,y ∈ sphere (0:E (n+2)) 1 :=
      (withDensity_absolutelyContinuous _ _).ae_le (normal_chain_surface_support (hM i))
    change (normalChainSphericalMeasure (normalChainAreaDivergence (M i) (Q i).a)).real univ ≤ _
    rw [measureReal_def,normal_chain_spherical_measure_mass _ hSup,← measureReal_def]
    exact A.areaDivBound i j0
  have hMove (j:I) : MovingInMeasure (e j) w W' :=
    normal_chain_physical_moving_full hn M hM A.c A.hc r (fun i=>a i 0) (fun i=>a i 1) Q
      (e j) (b j) A.K A.K A.Knonneg A.Knonneg (he j) (hb j) (fun i x=>(A.pair i j).radial_bound (hr i) x)
      (p j0) (d j0) W hW hRep A.K A.Knonneg (A.jetBound · j0) (hF j0) (hd j0)
  have hMoveZ : MovingInMeasure z' w W' :=
    normal_chain_physical_moving_full hn M hM A.c A.hc r (fun i=>a i 0) (fun i=>a i 1) Q
      z' ζ A.K A.K A.Knonneg A.Knonneg hz' hζ
      (fun i x=>normal_chain_area_energy_radial (hM i) (Q i).a (Q i).ha x)
      (p j0) (d j0) W hW hRep A.K A.Knonneg (A.jetBound · j0) (hF j0) (hd j0)
  have hFull := normal_chain_full_value_tendsto _ (p j0) _ (d j0) (hF j0) (hd j0)
  have hGrad := normal_chain_weak_gradient _ (p jm) (hP jm)
  have hLinear := normal_chain_central_linear_tests hn M hM A.c A.hc r hr
    (fun i=>a i (-1)) (fun i=>a i 0) (fun i=>a i 1) P Q
    (normalChainFullValue (p j0) (d j0)) (sideGradientL2 (unitSphere n) (p jm).val)
    hFull hGrad (A.hessian_small hn hD jm) (hD 0) A.K A.K A.K A.Knonneg A.Knonneg
    (A.gradientBound · jm) (A.valueBound · j0) (A.areaH1Bound · j0) z om m hz ho hm
  let : IsFiniteMeasure m.variation := normal_chain_signed_finite m
  have hAB (i:ℕ) : (e jm i+e j0 i) univ ≤ ENNReal.ofReal (2*A.K) := by
    rw [Measure.add_apply,show 2*A.K=A.K+A.K by ring,ENNReal.ofReal_add A.Knonneg A.Knonneg]
    exact add_le_add (he jm i) (he j0 i)
  have hZero := normal_chain_central_zero_moments hn M hM A.c A.hc r hr
    (fun i=>a i (-1)) (fun i=>a i 0) (fun i=>a i 1) P Q z om (η j0:Measure S) m
    hz (hη j0) hm (ENNReal.ofReal (2*A.K)) (ENNReal.ofReal A.K) (ENNReal.ofReal A.K)
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hAB (he j0) hz' K
    (fun i=>hNorm i 1 (by omega) (by omega)) W hW (hMove jm) (hMove j0) hMoveZ hLinear
  obtain ⟨C,hC⟩ := normal_chain_actual_zero_bulk (p j0) (d j0) (η j0:Measure S) hEn W hW hRep hZero
  exact normal_chain_constant_physical_limit_zero hn M hM A.c A.hc r (fun i=>a i 0) (fun i=>a i 1) Q
    (p j0) (d j0) C W hRep hC A.K (A.jetBound · j0) (hF j0) (hd j0)

end NormalChainFamily

end YauGap.Spectral
