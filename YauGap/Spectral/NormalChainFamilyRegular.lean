module

public import YauGap.Spectral.NormalChainFamilyCompact
public import YauGap.Spectral.NormalChainLimitEnergy

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ}
local notation "S" => BesselTraceSphere (E (n+2))
local notation "I" => NormalChainIndex n

theorem normal_chain_window_subset (n a b:ℕ) (hab:a ≤ b) :
    normalChainWindow n b⊆normalChainWindow n a := by
  intro x hx
  simp only [normalChainWindow,mem_Icc] at *
  omega

theorem normal_chain_cross_defect_zero (hn:0<n)
    (M:ℕ → Set (E (n+2))) (hM:∀ i,Hypersurface (M i))
    (g q:∀ i,testSpace (hM i))
    (hg:Tendsto (fun i=>B (hM i) (g i) (g i)) atTop (𝓝 0))
    (hq:Tendsto (fun i=>B (hM i) (q i) (q i)) atTop (𝓝 0)) :
    Tendsto (fun i=>2*B (hM i) (g i) (q i)) atTop (𝓝 0) := by
  have h := ((Real.continuous_sqrt.tendsto 0).comp hg).mul ((Real.continuous_sqrt.tendsto 0).comp hq)
  have he := (tendsto_const_nhds (x:=(2:ℝ))).mul h
  simp only [Real.sqrt_zero,Function.comp_apply,mul_zero] at he
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _=>norm_nonneg _) (fun i=>?_ ) he
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (normal_chain_B_cauchy (hM i) hn (g i) (q i)) (by norm_num)

namespace NormalChainFamily

variable {M:ℕ → Set (E (n+2))} {hM:∀ i,Hypersurface (M i)}
variable {r:ℕ → ℝ} {a:∀ i,ℤ → testSpace (hM i)}

theorem hessian_small (A:NormalChainFamily M hM r a) (hn:0<n)
    (hD:∀ j,Tendsto (fun i=>B (hM i) (a i j) (a i j)) atTop (𝓝 0)) (j:I) :
    Tendsto (fun i=>2*B (hM i) (a i j.val) (a i (j.val+1))) atTop (𝓝 0) :=
  normal_chain_cross_defect_zero hn M hM _ _ (hD _) (hD _)

theorem divergence_volume_small (A:NormalChainFamily M hM r a) (hn:0<n)
    (hr:∀ i,0<r i)
    (hPair:∀ i j,-((n:ℤ)+4) ≤ j → j<(n:ℤ)+4 → IsNormalPair (hM i)
      (embed (hM i) (a i j)).val (r i • (embed (hM i) (a i (j+1))).val))
    (hD:∀ j,Tendsto (fun i=>B (hM i) (a i j) (a i j)) atTop (𝓝 0))
    (K:ℝ) (hK:0 ≤ K) (hNorm:∀ i j,-((n:ℤ)+4) ≤ j → j ≤ (n:ℤ)+4 → ‖embed (hM i) (a i j)‖ ≤ K)
    (j:I) : Tendsto (fun i=>(A.pair i j).divergenceVolume.real univ) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp (A.hessian_small hn hD j)
  have he : Tendsto (fun i=>Real.sqrt (2*B (hM i) (a i j.val) (a i (j.val+1)))*K) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,zero_mul,Function.comp_def] using h.mul tendsto_const_nhds
  refine squeeze_zero (fun _=>measureReal_nonneg) ?_ he
  intro i
  have hIndex := normal_chain_index_mem j.property
  refine ((A.pair i j).divergenceVolume_budget (hr i) (hPair i j hIndex.1 hIndex.2)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hK]
  apply Real.sqrt_le_sqrt
  rw [pow_two]
  exact mul_le_mul (hNorm i j hIndex.1 hIndex.2.le) (hNorm i (j.val+1) (by omega) (by omega)) (norm_nonneg _) hK

/-- Genuine continuous limits of the actual finite normal chain after
its common extraction. All angular radial inequalities are discharged
by the physical stress limit, not supplied independently. -/
theorem regular_limit (A:NormalChainFamily M hM r a) (hn:0<n)
    (hr:∀ i,0<r i)
    (hPair:∀ i j,-((n:ℤ)+4) ≤ j → j<(n:ℤ)+4 → IsNormalPair (hM i)
      (embed (hM i) (a i j)).val (r i • (embed (hM i) (a i (j+1))).val))
    (hD:∀ j,Tendsto (fun i=>B (hM i) (a i j) (a i j)) atTop (𝓝 0))
    (K:ℝ) (hK:0 ≤ K) (hNorm:∀ i j,-((n:ℤ)+4) ≤ j → j ≤ (n:ℤ)+4 → ‖embed (hM i) (a i j)‖ ≤ K)
    (p:I → sphereMeanZeroSpace n) (d:I → ℝ) (η:I → FiniteMeasure S)
    (hP:∀ j y,Tendsto (fun i=>⟪normalChainBulkJet (hM i) (r i) (a i (j.val+1)),y⟫_ℝ) atTop (𝓝 ⟪p j,y⟫_ℝ))
    (hF:∀ j,Tendsto (fun i=>sphereValueL2 n (normalChainBulkJet (hM i) (r i) (a i (j.val+1))).val) atTop (𝓝 (sphereValueL2 n (p j).val)))
    (hd:∀ j,Tendsto (fun i=>(A.pair i j).d) atTop (𝓝 (d j)))
    (hη:∀ j,NormalChainWeakMeasure (fun i=>(A.bulk i j:Measure S)) (η j:Measure S)) :
    ∀ j:I,j.val  ∈  normalChainWindow n n → ∃ W:E (n+2) → ℝ,Continuous W ∧
      (W=ᵐ[sphereVolume n] normalChainFullValue (p j) (d j)) ∧
      normalChainDensity (sphereVolume n) (fun y=>‖sideGradientL2 (unitSphere n) (p j).val y‖^2) ≤ (η j:Measure S).map Subtype.val := by
  classical
  let p' j := if h:j ∈ normalChainWindow n 0 then p ⟨j,h⟩ else 0
  let d' j := if h:j ∈ normalChainWindow n 0 then d ⟨j,h⟩ else 0
  let η' j : Measure S := if h:j ∈ normalChainWindow n 0 then ↑(η ⟨j,h⟩) else 0
  let : ∀ j,IsFiniteMeasure (η' j) := fun j=>by
    dsimp only [η'];split <;> infer_instance
  have hG j := normal_chain_weak_gradient _ (p j) (hP j)
  have hFull j := normal_chain_full_value_tendsto _ (p j) _ (d j) (hF j) (hd j)
  have hEn (j:ℤ) (hj:j ∈ normalChainWindow n 0) :
      normalChainDensity (sphereVolume n) (fun y=>‖sideGradientL2 (unitSphere n) (p' j).val y‖^2) ≤ (η' j).map Subtype.val := by
    dsimp only [p',η']
    simp only [dif_pos hj]
    exact normal_chain_physical_weak_energy M hM A.c A.hc r (fun i=>a i j) (fun i=>a i (j+1))
      (fun i=>A.pair i ⟨j,hj⟩) _ (hG ⟨j,hj⟩) _ (hη ⟨j,hj⟩)
  have hRad (j:ℤ) (hj:j ∈ normalChainWindow n 1) (x:S) :
      BesselTraceRadialBound (η' j)
        (normalChainSphericalMeasure (normalChainLimitDivergence
          (normalChainFullValue (p' (j+1)) (d' (j+1))) (sideGradientL2 (unitSphere n) (p' (j-1)).val))) n x := by
    have h0 := normal_chain_window_subset n 0 1 (by omega) hj
    obtain ⟨hPrev,hNext⟩ := (normal_chain_window_neighbors n 0 j).mp hj
    let jm:I := ⟨j-1,hPrev⟩
    let j0:I := ⟨j,h0⟩
    let jp:I := ⟨j+1,hNext⟩
    simp only [p',d',η',dif_pos h0,dif_pos hPrev,dif_pos hNext]
    have hPrevEq : j-1+1=j := by omega
    have hPrevP := hG jm
    have hPrevH := A.hessian_small hn hD jm
    have hPrevB := fun i=>A.gradientBound i jm
    simp only [jm,hPrevEq] at hPrevP hPrevH hPrevB
    have h := normal_chain_actual_radial_limit M hM A.c A.hc r hr
      (fun i=>a i (j-1)) (fun i=>a i j) (fun i=>a i (j+1)) (fun i=>a i (j+1+1))
    have h := h (fun i=>by simpa only [jm,hPrevEq] using A.pair i jm) (fun i=>A.pair i j0) (fun i=>A.pair i jp)
      (normalChainFullValue (p jp) (d jp)) (sideGradientL2 (unitSphere n) (p jm).val)
      (hFull jp) hPrevP hPrevH A.K A.K A.Knonneg A.Knonneg hPrevB (fun i=>A.valueBound i jp)
      (A.divergence_volume_small hn hr hPair hD K hK hNorm j0) _ (hη j0) x
    exact h
  have hAll := normal_chain_actual_growth_induction p' d' η' hEn hRad
  intro j hj
  obtain ⟨B,hB,hGrow⟩ := hAll n le_rfl j.val hj
  have hE := hEn j.val j.property
  dsimp only [p',η'] at hE
  simp only [dif_pos j.property] at hE
  have hGrow' : ∀ x:S,∀r:ℝ,0<r → r ≤ 1/4 → (η j:Measure S).real (ball x r) ≤ B*r^n := by
    simpa only [η',dif_pos j.property] using hGrow
  obtain ⟨W,hW,hRep⟩ := normal_chain_actual_continuous_limit (p j) (d j) (η j:Measure S) hE B hB hGrow'
  exact ⟨W,hW,hRep,hE⟩

end NormalChainFamily

end YauGap.Spectral
