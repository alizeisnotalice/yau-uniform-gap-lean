module

public import YauGap.Spectral.NormalChainFiniteBulk
public import YauGap.Limit.PhysicalNormalData

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ}

/-- The printed finite-index scope: no conditions on data outside
[-J,J] are used; the harmless extension is exactly zero there. -/
theorem normal_chain_finite_bulk_zero_on_range (hn:0<n)
    (M:ℕ → Set (E (n+2))) (hM:∀ i,Hypersurface (M i))
    (r:ℕ → ℝ) (hr:∀ i,0<r i) (a:∀ i,ℤ → testSpace (hM i))
    (hPair:∀ i j,-((n:ℤ)+4) ≤ j → j<(n:ℤ)+4 → IsNormalPair (hM i)
      (embed (hM i) (a i j)).val (r i • (embed (hM i) (a i (j+1))).val))
    (K:ℝ) (hK:0 ≤ K)
    (hNorm:∀ i j,-((n:ℤ)+4) ≤ j → j ≤ (n:ℤ)+4 → ‖embed (hM i) (a i j)‖ ≤ K)
    (hD:∀ j,-((n:ℤ)+4) ≤ j → j ≤ (n:ℤ)+4 → Tendsto (fun i=>B (hM i) (a i j) (a i j)) atTop (𝓝 0)) :
    Tendsto (fun i=>sphereValueL2 n (normalChainBulkJet (hM i) (r i) (a i 1)).val) atTop (𝓝 0) := by
  classical
  let J := Icc (-((n:ℤ)+4)) ((n:ℤ)+4)
  let a' i (j:ℤ) := if j ∈ J then a i j else 0
  have hp' (i:ℕ) (j:ℤ) (h₁:-((n:ℤ)+4) ≤ j) (h₂:j<(n:ℤ)+4) :
      IsNormalPair (hM i) (embed (hM i) (a' i j)).val (r i • (embed (hM i) (a' i (j+1))).val) := by
    have hj : j ∈ J := ⟨h₁,h₂.le⟩
    have hj' : j+1 ∈ J := ⟨by omega,by omega⟩
    simpa only [a',if_pos hj,if_pos hj'] using hPair i j h₁ h₂
  have hN' (i:ℕ) (j:ℤ) (h₁:-((n:ℤ)+4) ≤ j) (h₂:j ≤ (n:ℤ)+4) :
      ‖embed (hM i) (a' i j)‖ ≤ K := by
    have hj : j ∈ J := ⟨h₁,h₂⟩
    simpa only [a',if_pos hj] using hNorm i j h₁ h₂
  have hD' (j:ℤ) : Tendsto (fun i=>B (hM i) (a' i j) (a' i j)) atTop (𝓝 0) := by
    by_cases hj:j ∈ J
    · exact (hD j hj.1 hj.2).congr (fun i=>by simp only [a',if_pos hj])
    · simpa [a',hj,B_apply] using tendsto_const_nhds (x:=(0:ℝ))
  have h := normal_chain_finite_bulk_zero hn M hM r hr a' hp' K hK hN' hD'
  have h1 : (1:ℤ) ∈ J := ⟨by omega,by omega⟩
  simpa only [a',if_pos h1] using h

/-- Original smooth centered traces and the graph of the project's
actual self-adjoint normal operator. No existence of a normalized
physical pair is postulated. The conclusion holds for *every* actual
two-sided variational Dirichlet extension of the central trace,
with its full (not volume-centered) scalar value. -/
theorem normal_chain_original_smooth (hn:0<n)
    (M:ℕ → Set (E (n+2))) (hM:∀ i,Hypersurface (M i))
    (r:ℕ → ℝ) (hr:∀ i,0<r i)
    (f:ℕ → ℤ → E (n+2) → ℝ) (hf:∀ i j,ContDiff ℝ ∞ (f i j))
    (hMean:∀ i j,(∫ y,f i j y ∂surfaceMeasure (M i))=0)
    (hGraph:∀ i j,-((n:ℤ)+4) ≤ j → j<(n:ℤ)+4 → 
      ∃ hx:surfaceL2 (hM i) (f i j) (hf i j).continuous ∈ (N (hM i)).domain,
       N (hM i) ⟨surfaceL2 (hM i) (f i j) (hf i j).continuous,hx⟩ =
        r i • surfaceL2 (hM i) (f i (j+1)) (hf i (j+1)).continuous)
    (K:ℝ) (hK:0 ≤ K)
    (hNorm:∀ i j,-((n:ℤ)+4) ≤ j → j ≤ (n:ℤ)+4 → 
      ‖surfaceL2 (hM i) (f i j) (hf i j).continuous‖ ≤ K)
    (hD:∀ j,-((n:ℤ)+4) ≤ j → j ≤ (n:ℤ)+4 → 
      Tendsto (fun i=>thresholdForm (M i) (f i j) (f i j)) atTop (𝓝 0)) :
    ∀ (c : ∀ i,Separation.Round n → Bool) (hc : ∀ i,Separation.GlobalSides (Separation.wall (M i)) (c i)),
      ∀ A : ∀ i,ActualChamberExtension (hM i) (hc i) (f i 0) (hf i 0),
      Tendsto (fun i=>∫ y,((Real.sqrt (r i))⁻¹*(A i).value y)^2 ∂sphereVolume n) atTop (𝓝 0) := by
  let a i j := ofMeanZero (hM i) (hf i j) (hMean i j)
  have hRep (i:ℕ) (j:ℤ) : (embed (hM i) (a i j)).val=surfaceL2 (hM i) (f i j) (hf i j).continuous := rfl
  have hp (i:ℕ) (j:ℤ) (h₁:-((n:ℤ)+4) ≤ j) (h₂:j<(n:ℤ)+4) :
      IsNormalPair (hM i) (embed (hM i) (a i j)).val (r i • (embed (hM i) (a i (j+1))).val) := by
    rw [hRep,hRep,N_graph]
    exact hGraph i j h₁ h₂
  have hN (i:ℕ) (j:ℤ) (h₁:-((n:ℤ)+4) ≤ j) (h₂:j ≤ (n:ℤ)+4) : ‖embed (hM i) (a i j)‖ ≤ K := hNorm i j h₁ h₂
  have hd (j:ℤ) (h₁:-((n:ℤ)+4) ≤ j) (h₂:j ≤ (n:ℤ)+4) :
      Tendsto (fun i=>B (hM i) (a i j) (a i j)) atTop (𝓝 0) := by
    apply (hD j h₁ h₂).congr
    intro i
    exact (B_eq (hM i) (hb:=hf i j) (show (a i j).val=smoothPair (hM i) (f i j) (hf i j) from rfl) rfl).symm
  have hSmall := normal_chain_finite_bulk_zero_on_range hn M hM r hr a hp K hK hN hd
  intro c hc A
  let b i y := r i*f i 1 y
  have hb (i:ℕ) : ContDiff ℝ ∞ (b i) := contDiff_const.mul (hf i 1)
  have hbR (i:ℕ) : surfaceL2 (hM i) (b i) (hb i).continuous=r i • (embed (hM i) (a i 1)).val := by
    rw [hRep,surfaceL2_mul (hM i) (hf i 1).continuous]
  have hNPair (i:ℕ) : IsNormalPair (hM i) (surfaceL2 (hM i) (f i 0) (hf i 0).continuous)
      (surfaceL2 (hM i) (b i) (hb i).continuous) := by
    rw [← hRep,hbR]
    exact hp i 0 (by omega) (by omega)
  choose G hG hGs hGv hGt using fun i=>normal_chain_centered_continuous_value (hM i) (hc i) (hb i) (A i) (hNPair i)
  let w i y := (Real.sqrt (r i))⁻¹*G i y
  let d i := (Real.sqrt (r i))⁻¹*sphereJetAverage n (gluedHarmonicSideJet (hM i) (hc i) (f i 0) (hf i 0))
  let v i y := w i y+d i
  have hw (i:ℕ) : Continuous (w i) := continuous_const.mul (hG i)
  have hv (i:ℕ) : Continuous (v i) := (hw i).add continuous_const
  have hSphere (i:ℕ) : EqOn (v i) (fun y=>(Real.sqrt (r i))⁻¹*(A i).value y) (unitSphere n) := by
    intro y hy
    change (Real.sqrt (r i))⁻¹*G i y+d i=_
    rw [hGs i hy]
    dsimp only [d]
    ring
  have hTrace (i:ℕ) : EqOn (v i) (fun y=>(Real.sqrt (r i))⁻¹*f i 0 y) (M i) := by
    intro y hy
    change (Real.sqrt (r i))⁻¹*G i y+d i=_
    rw [hGt i hy]
    dsimp only [d]
    ring
  have hVol (i:ℕ) : (sphereValueL2 n (normalChainBulkJet (hM i) (r i) (a i 1)).val:E (n+2) → ℝ)=ᵐ[sphereVolume n] w i := by
    have hScale : normalChainBulkJet (hM i) (r i) (a i 1)=
        (Real.sqrt (r i))⁻¹ • spherePoissonJet (hM i) (surfaceL2 (hM i) (b i) (hb i).continuous) := by
      rw [normalChainBulkJet,hbR,map_smul,map_smul,smul_smul]
      congr 1
      field_simp [(Real.sqrt_pos.mpr (hr i)).ne']
      nlinarith [Real.sq_sqrt (hr i).le]
    rw [hScale]
    change (sphereValueL2 n ((Real.sqrt (r i))⁻¹ • (spherePoissonJet (hM i) (surfaceL2 (hM i) (b i) (hb i).continuous)).val):E (n+2) → ℝ)=ᵐ[sphereVolume n] _
    rw [map_smul]
    have h := (Lp.coeFn_smul (Real.sqrt (r i))⁻¹
      (sphereValueL2 n (spherePoissonJet (hM i) (surfaceL2 (hM i) (b i) (hb i).continuous)).val)).filter_mono
      (ae_mono (le_of_eq (sideMeasure_unitSphere n).symm))
    filter_upwards [h,hGv i] with y hy hz
    rw [hy,Pi.smul_apply,hz]
    rfl
  obtain ⟨C,hC,hBound⟩ := normal_chain_bulk_jet_norm_uniform n
  let J := Real.sqrt (C*K^2)
  have hJ (i:ℕ) : ‖normalChainBulkJet (hM i) (r i) (a i 1)‖ ≤ J := by
    apply Real.le_sqrt_of_sq_le
    refine (hBound (hM i) (hr i) (a i 0) (a i 1) (hp i 0 (by omega) (by omega))).trans ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hN i 0 (by omega) (by omega)) (hN i 1 (by omega) (by omega))
      (norm_nonneg _) hK) hC.le
  have hOff := normal_chain_offset_tendsto_zero hn M hM r (fun i=>a i 0)
    (fun i=>normalChainBulkJet (hM i) (r i) (a i 1))
    (fun i=>f i 0) v w (fun i=>(hf i 0).continuous) hv hw d (fun i=>hRep i 0)
    (fun _ _=>rfl) hTrace hVol J hJ hSmall
  let : IsFiniteMeasure (sideMeasure (unitSphere n)) := finite_sideMeasure _
  have hT := ((Lp.constL 2 (sideMeasure (unitSphere n)) ℝ).continuous.tendsto 0).comp hOff
  have hT' := hSmall.add hT
  rw [map_zero,zero_add] at hT'
  have hT'' : Tendsto (fun i=>normalChainFullValue (normalChainBulkJet (hM i) (r i) (a i 1)) (d i)) atTop (𝓝 0) :=
    hT'.congr (fun i=>rfl)
  have hSq := hT''.norm.pow 2
  have hE (i:ℕ) : ‖normalChainFullValue (normalChainBulkJet (hM i) (r i) (a i 1)) (d i)‖^2 =
      ∫ y,((Real.sqrt (r i))⁻¹*(A i).value y)^2 ∂sphereVolume n := by
    rw [← normal_chain_full_value_energy]
    have hA : ∀ᵐ y ∂sphereVolume n,y ∈ unitSphere n := ae_restrict_mem (isCompact_unitSphere n).measurableSet
    apply integral_congr_ae
    filter_upwards [normal_chain_full_value_ae (normalChainBulkJet (hM i) (r i) (a i 1)) (d i),hVol i,hA] with y hy hz ht
    rw [hy,hz]
    exact congrArg (fun x:ℝ=>x^2) (hSphere i ht)
  simpa only [norm_zero,zero_pow (by norm_num:2≠0),hE] using hSq


/-- The original index set of Lemma 2.3. A finite family is enough. -/
abbrev normalChainIndices (n:ℕ) := {j:ℤ // j ∈ Icc (-((n:ℤ)+4)) ((n:ℤ)+4)}

def normalChainCentralIndex (n:ℕ) : normalChainIndices n :=
  ⟨0,⟨by omega,by omega⟩⟩

/-- Literal Lemma 2.3, with only the stated finite family and actual
operator graph. The existence of both Dirichlet chamber extensions
is supplied by the established smooth-extension theorem, while the
convergence conclusion is independent of those choices. -/
theorem normal_chain_lemma23 (hn:0<n)
    (M:ℕ → Set (E (n+2))) (hM:∀ i,Hypersurface (M i))
    (r:ℕ → ℝ) (hr:∀ i,0<r i)
    (f:ℕ → normalChainIndices n → E (n+2) → ℝ)
    (hf:∀ i j,ContDiff ℝ ∞ (f i j))
    (hMean:∀ i j,(∫ y,f i j y ∂surfaceMeasure (M i))=0)
    (hGraph:∀ i (j k:normalChainIndices n), k.val=j.val+1 →
      ∃ hx:surfaceL2 (hM i) (f i j) (hf i j).continuous ∈ (N (hM i)).domain,
       N (hM i) ⟨surfaceL2 (hM i) (f i j) (hf i j).continuous,hx⟩ =
        r i • surfaceL2 (hM i) (f i k) (hf i k).continuous)
    (K:ℝ) (hK:0 ≤ K)
    (hNorm:∀ i j, ‖surfaceL2 (hM i) (f i j) (hf i j).continuous‖ ≤ K)
    (hD:∀ j,Tendsto (fun i=>thresholdForm (M i) (f i j) (f i j)) atTop (𝓝 0)) :
    (∃ (c : ∀ i,Separation.Round n → Bool) (hc : ∀ i,Separation.GlobalSides (Separation.wall (M i)) (c i)),
      ∀ i,Nonempty (ActualChamberExtension (hM i) (hc i) (f i (normalChainCentralIndex n)) (hf i _))) ∧
    (∀ (c : ∀ i,Separation.Round n → Bool) (hc : ∀ i,Separation.GlobalSides (Separation.wall (M i)) (c i)),
      ∀ A : ∀ i,ActualChamberExtension (hM i) (hc i) (f i (normalChainCentralIndex n)) (hf i _),
      Tendsto (fun i=>∫ y,((Real.sqrt (r i))⁻¹*(A i).value y)^2 ∂sphereVolume n) atTop (𝓝 0)) := by
  constructor
  · choose c hc using fun i=>Separation.exists_global_sides (hM i) hn
    exact ⟨c,hc,fun i=>exists_actualChamberExtension (hM i) (hc i) (hf i _)⟩
  · let F (i:ℕ) (j:ℤ) : E (n+2) → ℝ := if j=0 then f i (normalChainCentralIndex n) else if hj:j ∈ Icc (-((n:ℤ)+4)) ((n:ℤ)+4) then f i ⟨j,hj⟩ else (fun _=>0)
    have hFRep (i:ℕ) (j:ℤ) (hj:j ∈ Icc (-((n:ℤ)+4)) ((n:ℤ)+4)) : F i j=f i ⟨j,hj⟩ := by
      by_cases h:j=0
      · subst j; exact if_pos rfl
      · simp only [F,if_neg h,dif_pos hj]
    have hF (i:ℕ) (j:ℤ) : ContDiff ℝ ∞ (F i j) := by
      by_cases hj:j ∈ Icc (-((n:ℤ)+4)) ((n:ℤ)+4)
      · rw [hFRep i j hj]; exact hf i ⟨j,hj⟩
      · have hj0 : j ≠ 0 := fun e=>hj (e.symm ▸ (normalChainCentralIndex n).2)
        simpa only [F,if_neg hj0,dif_neg hj] using (contDiff_const:ContDiff ℝ ∞ (fun _ : E (n+2)=> (0:ℝ)))
    have hFM (i:ℕ) (j:ℤ) : (∫ y,F i j y ∂surfaceMeasure (M i))=0 := by
      by_cases hj:j ∈ Icc (-((n:ℤ)+4)) ((n:ℤ)+4)
      · rw [hFRep i j hj]; exact hMean i ⟨j,hj⟩
      · have hj0 : j ≠ 0 := fun e=>hj (e.symm ▸ (normalChainCentralIndex n).2)
        simp only [F,if_neg hj0,dif_neg hj,integral_zero]
    have hG' (i:ℕ) (j:ℤ) (h₁:-((n:ℤ)+4)≤j) (h₂:j<(n:ℤ)+4) :
        ∃ hx:surfaceL2 (hM i) (F i j) (hF i j).continuous ∈ (N (hM i)).domain,
          N (hM i) ⟨surfaceL2 (hM i) (F i j) (hF i j).continuous,hx⟩ =
            r i • surfaceL2 (hM i) (F i (j+1)) (hF i (j+1)).continuous := by
      have hj : j ∈ Icc (-((n:ℤ)+4)) ((n:ℤ)+4) := ⟨h₁,h₂.le⟩
      have hk : j+1 ∈ Icc (-((n:ℤ)+4)) ((n:ℤ)+4) := ⟨by omega,by omega⟩
      simpa only [hFRep i j hj,hFRep i (j+1) hk] using hGraph i ⟨j,hj⟩ ⟨j+1,hk⟩ rfl
    have hN' (i:ℕ) (j:ℤ) (h₁:-((n:ℤ)+4)≤j) (h₂:j≤(n:ℤ)+4) :
        ‖surfaceL2 (hM i) (F i j) (hF i j).continuous‖ ≤ K := by
      have hj : j ∈ Icc (-((n:ℤ)+4)) ((n:ℤ)+4) := ⟨h₁,h₂⟩
      simpa only [hFRep i j hj] using hNorm i ⟨j,hj⟩
    have hd' (j:ℤ) (h₁:-((n:ℤ)+4)≤j) (h₂:j≤(n:ℤ)+4) :
        Tendsto (fun i=>thresholdForm (M i) (F i j) (F i j)) atTop (𝓝 0) := by
      have hj : j ∈ Icc (-((n:ℤ)+4)) ((n:ℤ)+4) := ⟨h₁,h₂⟩
      simpa only [hFRep _ j hj] using hD ⟨j,hj⟩
    intro c hc
    exact normal_chain_original_smooth hn M hM r hr F hF hFM hG' K hK hN' hd' c hc


end YauGap.Spectral
