module

public import YauGap.Spectral.NormalChainFamilyFinish

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff NNReal ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ}

/-- The exact original finite normal chain (Lemma 3.1). The physical
value has been centered by subtracting its round volume mean. Both
neighbor normal relations and the uniform norm apply to the full
literal printed index range J=n+4, not a shortened chain. -/
theorem normal_chain_finite_bulk_zero (hn:0<n)
    (M:ℕ → Set (E (n+2))) (hM:∀ i,Hypersurface (M i))
    (r:ℕ → ℝ) (hr:∀ i,0<r i) (a:∀ i,ℤ → testSpace (hM i))
    (hPair:∀ i j,-((n:ℤ)+4) ≤ j → j<(n:ℤ)+4 → IsNormalPair (hM i)
      (embed (hM i) (a i j)).val (r i • (embed (hM i) (a i (j+1))).val))
    (K:ℝ) (hK:0 ≤ K)
    (hNorm:∀ i j,-((n:ℤ)+4) ≤ j → j ≤ (n:ℤ)+4 → ‖embed (hM i) (a i j)‖ ≤ K)
    (hD:∀ j,Tendsto (fun i=>B (hM i) (a i j) (a i j)) atTop (𝓝 0)) :
    Tendsto (fun i=>sphereValueL2 n (normalChainBulkJet (hM i) (r i) (a i 1)).val) atTop (𝓝 0) := by
  apply normal_chain_tendsto_of_further_subsequences
  intro σ hσ
  let J : Finset ℤ := Finset.Icc (-((n:ℤ)+4)) ((n:ℤ)+4)
  have he (j:ℤ) : ∀ᶠ i in atTop,B (hM (σ i)) (a (σ i) j) (a (σ i) j) ≤ 1 :=
    ((hD j).comp hσ.tendsto_atTop).eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1))
  have hAll := (eventually_all_finset J).mpr (fun j _=>he j)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hAll
  let τ i := σ (i+N)
  have hτ : StrictMono τ := hσ.comp (fun i j hij=>Nat.add_lt_add_right hij _)
  let M' i := M (τ i)
  let hM' i := hM (τ i)
  let r' i := r (τ i)
  let a' i := a (τ i)
  have hr' (i:ℕ) : 0<r' i := hr _
  have hp' (i:ℕ) (j:ℤ) (hj₁:-((n:ℤ)+4) ≤ j) (hj₂:j<(n:ℤ)+4) :
      IsNormalPair (hM' i) (embed (hM' i) (a' i j)).val (r' i • (embed (hM' i) (a' i (j+1))).val) :=
    hPair _ _ hj₁ hj₂
  have hn' (i:ℕ) (j:ℤ) (hj₁:-((n:ℤ)+4) ≤ j) (hj₂:j ≤ (n:ℤ)+4) : ‖embed (hM' i) (a' i j)‖ ≤ max K 1 :=
    (hNorm _ _ hj₁ hj₂).trans (le_max_left _ _)
  have hd' (i:ℕ) (j:ℤ) (hj₁:-((n:ℤ)+4) ≤ j) (hj₂:j ≤ (n:ℤ)+4) : B (hM' i) (a' i j) (a' i j) ≤ max K 1 :=
    (hN (i+N) (by omega) j (Finset.mem_Icc.mpr ⟨hj₁,hj₂⟩)).trans (le_max_right _ _)
  obtain ⟨A⟩ := normal_chain_family_exists hn M' hM' r' hr' a' hp' (max K 1) (le_max_of_le_left hK) hn' hd'
  obtain ⟨γ,hγ,p,d,η,z,om,m,hP,hF,hd,hη,hz,ho,hm⟩ := A.extract
  let A' := A.reindex γ
  have hD' (j:ℤ) : Tendsto (fun i=>B (hM' (γ i)) (a' (γ i) j) (a' (γ i) j)) atTop (𝓝 0) :=
    (hD j).comp (hτ.comp hγ).tendsto_atTop
  have hE := A'.eliminate hn (fun i=>hr' (γ i)) (fun i=>hp' (γ i)) hD' (max K 1) (le_max_of_le_left hK)
    (fun i=>hn' (γ i)) p d η z om m hP hF hd hη hz ho hm
  let j0 : NormalChainIndex n := ⟨0,normal_chain_index_zero n⟩
  have hFull := normal_chain_full_value_tendsto _ (p j0) _ (d j0) (hF j0) (hd j0)
  have hZero : normalChainFullValue (p j0) (d j0)=0 := tendsto_nhds_unique hFull hE
  have hRep : (fun _ : E (n+2)=>0)=ᵐ[sphereVolume n] normalChainFullValue (p j0) (d j0) := by
    rw [hZero]
    exact ((Lp.coeFn_zero ℝ 2 (sideMeasure (unitSphere n))).symm.filter_mono
      (ae_mono (le_of_eq (sideMeasure_unitSphere n).symm)))
  obtain ⟨hp₀,_⟩ := normal_chain_constant_centered_zero (p j0) (d j0) 0 (fun _=>0) hRep (fun _=>rfl)
  refine ⟨fun i=>γ i+N,(fun i j hij=>Nat.add_lt_add_right (hγ hij) _),?_⟩
  have h := hF j0
  rw [hp₀] at h
  exact h


/-- Literal uncentered harmonic Dirichlet value from the printed
Lemma 3.1: P.v is exactly W_{a_0}/sqrt(r) on the round sphere and
P.vTrace is exactly a_0/sqrt(r) on the actual moving interface.
The offset is not discarded; moving area centering makes it vanish. -/
theorem normal_chain_finite_full_bulk_zero (hn:0<n)
    (M:ℕ → Set (E (n+2))) (hM:∀ i,Hypersurface (M i))
    (r:ℕ → ℝ) (hr:∀ i,0<r i) (a:∀ i,ℤ → testSpace (hM i))
    (hPair:∀ i j,-((n:ℤ)+4) ≤ j → j<(n:ℤ)+4 → IsNormalPair (hM i)
      (embed (hM i) (a i j)).val (r i • (embed (hM i) (a i (j+1))).val))
    (K:ℝ) (hK:0 ≤ K)
    (hNorm:∀ i j,-((n:ℤ)+4) ≤ j → j ≤ (n:ℤ)+4 → ‖embed (hM i) (a i j)‖ ≤ K)
    (hD:∀ j,Tendsto (fun i=>B (hM i) (a i j) (a i j)) atTop (𝓝 0))
    (c : ∀ i,Separation.Round n → Bool) (hc : ∀ i,Separation.GlobalSides (Separation.wall (M i)) (c i))
    (P:∀ i,NormalChainPhysicalPair (hM i) (hc i) (r i) (a i 0) (a i 1)) :
    Tendsto (fun i=>normalChainFullValue (normalChainBulkJet (hM i) (r i) (a i 1)) (P i).d) atTop (𝓝 0) :=
by
  have hClose := normal_chain_finite_bulk_zero hn M hM r hr a hPair K hK hNorm hD
  obtain ⟨C,hC,hJ⟩ := normal_chain_bulk_jet_norm_uniform n
  let J := Real.sqrt (C*K^2)
  have hBound (i:ℕ) : ‖normalChainBulkJet (hM i) (r i) (a i 1)‖ ≤ J := by
    apply Real.le_sqrt_of_sq_le
    refine (hJ (hM i) (hr i) (a i 0) (a i 1) (hPair i 0 (by omega) (by omega))).trans ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hNorm i 0 (by omega) (by omega)) (hNorm i 1 (by omega) (by omega))
      (norm_nonneg _) hK) hC.le
  have hOff := normal_chain_offset_tendsto_zero hn M hM r (fun i=>a i 0)
    (fun i=>normalChainBulkJet (hM i) (r i) (a i 1))
    (fun i=>(P i).a) (fun i=>(P i).v) (fun i=>(P i).w)
    (fun i=>(P i).ha.continuous) (fun i=>(P i).vContinuous) (fun i=>(P i).wContinuous)
    (fun i=>(P i).d) (fun i=>(P i).aRep) (fun i=>(P i).vEq) (fun i=>(P i).vTrace)
    (fun i=>(P i).wRep) J hBound hClose
  let : IsFiniteMeasure (sideMeasure (unitSphere n)) := finite_sideMeasure _
  have hT := ((Lp.constL 2 (sideMeasure (unitSphere n)) ℝ).continuous.tendsto 0).comp hOff
  have hT' := hClose.add hT
  rw [map_zero,zero_add] at hT'
  apply hT'.congr
  intro i
  rfl

theorem normal_chain_finite_physical_L2_zero (hn:0<n)
    (M:ℕ → Set (E (n+2))) (hM:∀ i,Hypersurface (M i))
    (r:ℕ → ℝ) (hr:∀ i,0<r i) (a:∀ i,ℤ → testSpace (hM i))
    (hPair:∀ i j,-((n:ℤ)+4) ≤ j → j<(n:ℤ)+4 → IsNormalPair (hM i)
      (embed (hM i) (a i j)).val (r i • (embed (hM i) (a i (j+1))).val))
    (K:ℝ) (hK:0 ≤ K)
    (hNorm:∀ i j,-((n:ℤ)+4) ≤ j → j ≤ (n:ℤ)+4 → ‖embed (hM i) (a i j)‖ ≤ K)
    (hD:∀ j,Tendsto (fun i=>B (hM i) (a i j) (a i j)) atTop (𝓝 0))
    (c : ∀ i,Separation.Round n → Bool) (hc : ∀ i,Separation.GlobalSides (Separation.wall (M i)) (c i))
    (P:∀ i,NormalChainPhysicalPair (hM i) (hc i) (r i) (a i 0) (a i 1)) :
    Tendsto (fun i=>∫ y,((P i).v y)^2 ∂sphereVolume n) atTop (𝓝 0) := by
  have h := normal_chain_finite_full_bulk_zero hn M hM r hr a hPair K hK hNorm hD c hc P
  have hL := h.norm.pow 2
  have he (i:ℕ) : ‖normalChainFullValue (normalChainBulkJet (hM i) (r i) (a i 1)) (P i).d‖^2 =
      ∫ y,((P i).v y)^2 ∂sphereVolume n := by
    rw [← normal_chain_full_value_energy]
    exact integral_congr_ae ((normal_chain_physical_full_value_ae (P i)).mono fun y hy=>congrArg (fun t:ℝ=>t^2) hy)
  simpa only [norm_zero,zero_pow (by norm_num:2≠0),he] using hL

end YauGap.Spectral
