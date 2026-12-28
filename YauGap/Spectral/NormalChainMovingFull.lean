module

public import YauGap.Spectral.BesselTraceMovingJetBound
public import YauGap.Spectral.NormalChainFullValue
public import YauGap.Spectral.NormalChainPhysicalBudget

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ}
local notation "S" => BesselTraceSphere (E (n+2))

/-- Offsets are restored *after* the genuine moving trace interpolation
for the mean-zero jets. Their limit is uniform in the sphere variable. -/
theorem normal_chain_moving_add_offset {X:Type*} [MeasurableSpace X]
    (μ : ℕ→Measure X) (u : ℕ→X→ℝ) (v : X→ℝ)
    (h : MovingInMeasure μ u v) (d:ℕ→ℝ) (D:ℝ)
    (hd:Tendsto d atTop (𝓝 D)) :
    MovingInMeasure μ (fun i x=>u i x+d i) (fun x=>v x+D) := by
  intro δ hδ
  have hD := (tendsto_iff_dist_tendsto_zero.mp hd).eventually (gt_mem_nhds (half_pos hδ))
  have hT := h (δ/2) (half_pos hδ)
  refine ENNReal.tendsto_nhds_zero.mpr ?_
  intro ε hε
  filter_upwards [hD,ENNReal.tendsto_nhds_zero.mp hT ε hε] with i hi hI
  refine (measure_mono ?_).trans hI
  intro x hx
  change δ<dist (u i x+d i) (v x+D) at hx
  change δ/2<dist (u i x) (v x)
  by_contra! hle
  have hDist : dist (u i x+d i) (v x+D)≤dist (u i x) (v x)+dist (d i) D := by
    rw [Real.dist_eq,Real.dist_eq,Real.dist_eq,show u i x+d i-(v x+D)=u i x-v x+(d i-D) by ring]
    exact abs_add_le _ _
  linarith only [hx,hle,hDist,hi]

/-- True moving convergence of the actual full representative for any
of the physical radial energy measures (bulk or area). -/
theorem normal_chain_physical_moving_full
    (hn : 0<n) (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (c : ∀ i,Separation.Round n→Bool) (hc : ∀ i,Separation.GlobalSides (Separation.wall (M i)) (c i))
    (r : ℕ→ℝ) (g q : ∀ i,testSpace (hM i))
    (P : ∀ i,NormalChainPhysicalPair (hM i) (hc i) (r i) (g i) (q i))
    (η ξ : ℕ→Measure S) [∀ i,IsFiniteMeasure (η i)] [∀ i,IsFiniteMeasure (ξ i)]
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B) (hη : ∀ i,η i univ≤ENNReal.ofReal A)
    (hξ : ∀ i,ξ i univ≤ENNReal.ofReal B)
    (hRad : ∀ i x,BesselTraceRadialBound (η i) (ξ i) n x)
    (p : sphereMeanZeroSpace n) (D:ℝ) (W:E (n+2)→ℝ)
    (hW : Continuous W) (hRep : W=ᵐ[sphereVolume n] normalChainFullValue p D)
    (K:ℝ) (hK:0≤K) (hP : ∀ i,‖normalChainBulkJet (hM i) (r i) (q i)‖≤K)
    (hClose : Tendsto (fun i=>sphereValueL2 n (normalChainBulkJet (hM i) (r i) (q i)).val) atTop
      (𝓝 (sphereValueL2 n p.val)))
    (hd : Tendsto (fun i=>(P i).d) atTop (𝓝 D)) :
    MovingInMeasure η (fun i x=>(P i).v x.val) (fun x=>W x.val) := by
  let V y := W y-D
  have hV : Continuous V := hW.sub continuous_const
  have hVr : (sphereValueL2 n p.val : E (n+2)→ℝ)=ᵐ[sphereVolume n] V := by
    filter_upwards [hRep,normal_chain_full_value_ae p D] with y hy hz
    change sphereValueL2 n p.val y=W y-D
    rw [hy,hz];ring
  have h := bessel_trace_moving_sphere_jets_of_bound hn η ξ A B hA hB hη hξ hRad
    (fun i=>normalChainBulkJet (hM i) (r i) (q i)) p (fun i=>(P i).w) V
    (fun i=>(P i).wContinuous) hV (fun i=>(P i).wRep) hVr K hK hP hClose
  have h' := normal_chain_moving_add_offset η _ _ h (fun i=>(P i).d) D hd
  have h₁ : (fun i (x:S)=>(P i).w x.val+(P i).d)=(fun i x=>(P i).v x.val) := by
    funext i x;exact ((P i).vEq x.val).symm
  have h₂ : (fun x:S=>V x.val+D)=(fun x=>W x.val) := by funext x;dsimp [V];ring
  rwa [h₁,h₂] at h'

theorem normal_chain_moving_add_measure {X:Type*} [MeasurableSpace X]
    (μ ν : ℕ→Measure X) (u : ℕ→X→ℝ) (v : X→ℝ)
    (hμ : MovingInMeasure μ u v) (hν : MovingInMeasure ν u v) :
    MovingInMeasure (fun i=>μ i+ν i) u v := by
  intro δ hδ
  simpa only [Measure.add_apply,add_zero] using (hμ δ hδ).add (hν δ hδ)

end YauGap.Spectral
