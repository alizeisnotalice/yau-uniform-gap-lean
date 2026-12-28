module

public import YauGap.Spectral.NormalChainFullValue
public import YauGap.Spectral.NormalChainSphereMeasure

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ}

/-- A constant full limit has zero centered scalar value, because
the actual sphere jet has zero volume mean. -/
theorem normal_chain_constant_centered_zero
    (p : sphereMeanZeroSpace n) (d C:ℝ) (W:E (n+2)→ℝ)
    (hRep : W=ᵐ[sphereVolume n] normalChainFullValue p d)
    (hC : ∀ y:BesselTraceSphere (E (n+2)),W y.val=C) :
    sphereValueL2 n p.val=0 ∧ d=C := by
  let : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
  have hA : ∀ᵐ y ∂sphereVolume n,y∈sphere (0:E (n+2)) 1 := by
    rw [bessel_trace_sphere_volume_eq]
    exact ae_restrict_mem isClosed_sphere.measurableSet
  have hAE : (sphereValueL2 n p.val : E (n+2)→ℝ)=ᵐ[sphereVolume n] (fun _=>C-d) := by
    filter_upwards [hA,hRep,normal_chain_full_value_ae p d] with y hy h₁ h₂
    have hCy := hC ⟨y,hy⟩
    change W y=C at hCy
    linarith
  have hI := integral_congr_ae hAE
  rw [← sideMeasure_unitSphere,sphereMeanZero_integral,sideMeasure_unitSphere,integral_const,smul_eq_mul] at hI
  have hd : d=C := by
    have h := (mul_eq_zero.mp hI.symm).resolve_left (sphereVolume_mass_pos n).ne'
    linarith
  refine ⟨?_,hd⟩
  apply Lp.ext
  have he : (sphereValueL2 n p.val:E (n+2)→ℝ)=ᵐ[sphereVolume n] (fun _=>0) := by simpa only [hd,sub_self] using hAE
  exact (he.filter_mono (ae_mono (le_of_eq (sideMeasure_unitSphere n)))).trans (Lp.coeFn_zero ℝ 2 (sideMeasure (unitSphere n))).symm

/-- When that constant is reached along actual physical pairs, the
moving area centering makes the remaining offset zero as well. -/
theorem normal_chain_constant_physical_limit_zero (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (c : ∀ i,Separation.Round n→Bool) (hc : ∀ i,Separation.GlobalSides (Separation.wall (M i)) (c i))
    (r : ℕ→ℝ) (g q : ∀ i,testSpace (hM i))
    (P : ∀ i,NormalChainPhysicalPair (hM i) (hc i) (r i) (g i) (q i))
    (p : sphereMeanZeroSpace n) (D C:ℝ) (W:E (n+2)→ℝ)
    (hRep : W=ᵐ[sphereVolume n] normalChainFullValue p D)
    (hC : ∀ y:BesselTraceSphere (E (n+2)),W y.val=C)
    (K:ℝ) (hP : ∀ i,‖normalChainBulkJet (hM i) (r i) (q i)‖≤K)
    (hClose : Tendsto (fun i=>sphereValueL2 n (normalChainBulkJet (hM i) (r i) (q i)).val) atTop
      (𝓝 (sphereValueL2 n p.val)))
    (hd : Tendsto (fun i=>(P i).d) atTop (𝓝 D)) :
    Tendsto (fun i=>normalChainFullValue (normalChainBulkJet (hM i) (r i) (q i)) (P i).d) atTop (𝓝 0) := by
  obtain ⟨hVal,hD⟩ := normal_chain_constant_centered_zero p D C W hRep hC
  rw [hVal] at hClose
  have hd₀ := normal_chain_offset_tendsto_zero hn M hM r g
    (fun i=>normalChainBulkJet (hM i) (r i) (q i)) (fun i=>(P i).a) (fun i=>(P i).v) (fun i=>(P i).w)
    (fun i=>(P i).ha.continuous) (fun i=>(P i).vContinuous) (fun i=>(P i).wContinuous)
    (fun i=>(P i).d) (fun i=>(P i).aRep) (fun i=>(P i).vEq) (fun i=>(P i).vTrace)
    (fun i=>(P i).wRep) K hP hClose
  have hDz : D=0 := tendsto_nhds_unique hd hd₀
  have hT := normal_chain_full_value_tendsto
    (fun i=>normalChainBulkJet (hM i) (r i) (q i)) p (fun i=>(P i).d) D
    (by rwa [hVal]) hd
  let : IsFiniteMeasure (sideMeasure (unitSphere n)) := finite_sideMeasure _
  have hZero : normalChainFullValue p D=0 := by
    rw [normalChainFullValue,hVal,hDz,zero_add]
    apply Lp.ext
    exact (Lp.coeFn_const 2 (sideMeasure (unitSphere n)) (0:ℝ)).trans (Lp.coeFn_zero ℝ 2 (sideMeasure (unitSphere n))).symm
  rwa [hZero] at hT

end YauGap.Spectral
