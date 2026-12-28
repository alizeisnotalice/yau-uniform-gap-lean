module

public import YauGap.Spectral.NormalChainPhysicalUniform
public import YauGap.Spectral.NormalChainGrowthInduction
public import YauGap.Spectral.NormalChainJointExtraction

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff NNReal ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ}
local notation "S" => BesselTraceSphere (E (n+2))

abbrev NormalChainIndex (n:ℕ) := ↥(normalChainWindow n 0)

instance (n:ℕ) : Finite (NormalChainIndex n) := by
  change Finite (Icc (-((n:ℤ)+4)+(0:ℕ)) ((n:ℤ)+3-(0:ℕ)))
  infer_instance

theorem normal_chain_index_mem {j:ℤ} (h : j  ∈  normalChainWindow n 0) :
    -((n:ℤ)+4) ≤ j ∧ j<(n:ℤ)+4 := by
  simp only [normalChainWindow,mem_Icc,Nat.cast_zero,add_zero,sub_zero] at h
  omega

/-- Actual physical pairs and one concrete uniform energy/trace budget
on every one of the original finite chain indices. -/
structure NormalChainFamily
    (M:ℕ → Set (E (n+2))) (hM:∀ i,Hypersurface (M i))
    (r:ℕ → ℝ) (a:∀ i,ℤ → testSpace (hM i)) where
  c : ∀ i,Separation.Round n → Bool
  hc : ∀ i,Separation.GlobalSides (Separation.wall (M i)) (c i)
  pair : ∀ i (j:NormalChainIndex n),
    NormalChainPhysicalPair (hM i) (hc i) (r i) (a i j.val) (a i (j.val+1))
  K : ℝ
  Knonneg : 0 ≤ K
  jetBound : ∀ i (j:NormalChainIndex n),‖normalChainBulkJet (hM i) (r i) (a i (j.val+1))‖ ≤ K
  offsetBound : ∀ i j,|(pair i j).d| ≤ K
  gradientBound : ∀ i (j:NormalChainIndex n),‖sideGradientL2 (unitSphere n) (normalChainBulkJet (hM i) (r i) (a i (j.val+1))).val‖ ≤ K
  valueBound : ∀ i j,(∫ y,((pair i j).v y)^2 ∂sphereVolume n)+(pair i j).bulkEnergy.real univ ≤ K
  areaH1Bound : ∀ i j,dirichletEnergy (M i) (pair i j).a+(∫ y,((pair i j).a y)^2 ∂surfaceMeasure (M i)) ≤ K
  bulkBound : ∀ i j,(pair i j).bulkEnergy.real univ ≤ K
  bulkDivBound : ∀ i j,(pair i j).divergenceMass.real univ ≤ K
  areaBound : ∀ i j,(normalChainAreaEnergy (M i) (pair i j).a).real univ ≤ K
  areaDivBound : ∀ i j,(normalChainAreaDivergence (M i) (pair i j).a).real univ ≤ K

theorem normal_chain_family_exists (hn:0<n)
    (M:ℕ → Set (E (n+2))) (hM:∀ i,Hypersurface (M i))
    (r:ℕ → ℝ) (hr:∀ i,0<r i) (a:∀ i,ℤ → testSpace (hM i))
    (hPair:∀ i j,-((n:ℤ)+4) ≤ j → j<(n:ℤ)+4 → IsNormalPair (hM i)
      (embed (hM i) (a i j)).val (r i • (embed (hM i) (a i (j+1))).val))
    (A:ℝ) (hA:0 ≤ A)
    (hNorm:∀ i j,-((n:ℤ)+4) ≤ j → j ≤ (n:ℤ)+4 → ‖embed (hM i) (a i j)‖ ≤ A)
    (hDefect:∀ i j,-((n:ℤ)+4) ≤ j → j ≤ (n:ℤ)+4 → B (hM i) (a i j) (a i j) ≤ A) :
    Nonempty (NormalChainFamily M hM r a) := by
  choose c hc using fun i=>Separation.exists_global_sides (hM i) hn
  have hP (i:ℕ) (j:NormalChainIndex n) := hPair i j (normal_chain_index_mem j.property).1 (normal_chain_index_mem j.property).2
  let P i (j:NormalChainIndex n) := Classical.choice (normal_chain_physical_pair_exists (hM i) (hc i) (hr i) (a i j) (a i (j.val+1)) (hP i j))
  obtain ⟨K,hK,hU⟩ := normal_chain_physical_uniform n hn A hA
  have h (i:ℕ) (j:NormalChainIndex n) :=
    hU (hM i) (hc i) (hr i) (a i j) (a i (j.val+1)) (hP i j) (P i j)
      (hNorm i j (normal_chain_index_mem j.property).1 (normal_chain_index_mem j.property).2.le)
      (hNorm i (j.val+1) (by have H:=normal_chain_index_mem j.property;omega) (by have H:=normal_chain_index_mem j.property;omega))
      (hDefect i j (normal_chain_index_mem j.property).1 (normal_chain_index_mem j.property).2.le)
      (hDefect i (j.val+1) (by have H:=normal_chain_index_mem j.property;omega) (by have H:=normal_chain_index_mem j.property;omega))
  exact ⟨⟨c,hc,P,K,hK,fun i j=>(h i j).1,fun i j=>(h i j).2.1,
    fun i j=>(h i j).2.2.1,fun i j=>(h i j).2.2.2.1,fun i j=>(h i j).2.2.2.2.1,
    fun i j=>(h i j).2.2.2.2.2.1,fun i j=>(h i j).2.2.2.2.2.2.1,
    fun i j=>(h i j).2.2.2.2.2.2.2.1,fun i j=>(h i j).2.2.2.2.2.2.2.2⟩⟩

namespace NormalChainFamily

variable {M:ℕ → Set (E (n+2))} {hM:∀ i,Hypersurface (M i)}
variable {r:ℕ → ℝ} {a:∀ i,ℤ → testSpace (hM i)}

noncomputable def bulk (A:NormalChainFamily M hM r a) (i:ℕ) (j:NormalChainIndex n) : FiniteMeasure S := by
  let : IsFiniteMeasure (A.pair i j).bulkEnergy := (A.pair i j).bulkEnergy_finite
  exact ⟨normalChainSphericalMeasure (A.pair i j).bulkEnergy,inferInstance⟩

noncomputable def z (A:NormalChainFamily M hM r a) (i:ℕ) (j:NormalChainIndex n) : FiniteMeasure S :=
  ⟨normalChainPhysicalArea (A.pair i j),normal_chain_physical_area_finite _⟩

noncomputable def om (A:NormalChainFamily M hM r a) (i:ℕ) (j:NormalChainIndex n) : FiniteMeasure S :=
  ⟨normalChainPhysicalAreaGradient (A.pair i j),normal_chain_physical_area_gradient_finite _⟩

theorem bulk_mass (A:NormalChainFamily M hM r a) (i:ℕ) (j:NormalChainIndex n) :
    ((A.bulk i j : Measure S).real univ) ≤ A.K := by
  change (normalChainSphericalMeasure (A.pair i j).bulkEnergy).real univ ≤ _
  rw [measureReal_def,normal_chain_spherical_measure_mass _ (A.pair i j).bulkEnergy_support,← measureReal_def]
  exact A.bulkBound i j

theorem z_mass (A:NormalChainFamily M hM r a) (i:ℕ) (j:NormalChainIndex n) :
    ((A.z i j : Measure S).real univ) ≤ A.K := by
  change (normalChainSphericalMeasure (normalChainAreaEnergy (M i) (A.pair i j).a)).real univ ≤ _
  have hSup : ∀ᵐ y ∂normalChainAreaEnergy (M i) (A.pair i j).a,y ∈ sphere (0:E (n+2)) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (normal_chain_surface_support (hM i))
  rw [measureReal_def,normal_chain_spherical_measure_mass _ hSup,← measureReal_def]
  exact A.areaBound i j

theorem om_mass (A:NormalChainFamily M hM r a) (i:ℕ) (j:NormalChainIndex n) :
    ((A.om i j : Measure S).real univ) ≤ A.K := by
  let P := A.pair i j
  change (normalChainSphericalMeasure (normalChainDensity (surfaceMeasure (M i)) (fun y=>‖surfaceGradient (M i) P.a y‖^2))).real univ ≤ _
  rw [measureReal_def,normal_chain_spherical_measure_mass _
    (normal_chain_density_ae _ _ (normal_chain_surface_support (hM i))),← measureReal_def,
    normal_chain_density_mass_real _ _ (integrable_surfaceGradient_sq (hM i) (P.ha.of_le (by simp))) (ae_of_all _ fun _=>sq_nonneg _)]
  have h := A.areaH1Bound i j
  change dirichletEnergy (M i) P.a ≤ A.K
  linarith only [h,show 0 ≤ ∫ y,(P.a y)^2 ∂surfaceMeasure (M i) from integral_nonneg fun _=>sq_nonneg _]

end NormalChainFamily

end YauGap.Spectral
