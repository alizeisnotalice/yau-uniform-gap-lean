module

public import YauGap.Frequency.PhysicalMaskedBulk
public import YauGap.Spectral.NormalChainFiniteBulk

/-! # Actual full finite spectral chains of the same polynomial filters -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ENNReal InnerProductSpace

namespace YauGap.Frequency

open YauGap.Normal Resolvent Intrinsic Normalization Hodge Geometry Harmonic Limit Spectral

variable {n : ℕ} {M : Set (E (n+2))}

theorem physicalFilter_vec_scale_input (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) (p a b : ℕ) (u : SmoothPhysicalTrace n) (s : ℝ) :
    (physicalFilter hM hn ht p a b (u.scale s)).vec hM =
      s • (physicalFilter hM hn ht p a b u).vec hM := by
  rw [physicalFilter_vec,physicalFilter_vec,SmoothPhysicalTrace.vec_scale]
  unfold physicalFilterVec
  rw [linear_iterate_smul,linear_iterate_smul,smul_comm]

theorem physicalFilter_vec_uniform_norm (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) (p a b : ℕ) (u : SmoothPhysicalTrace n) :
    ‖(physicalFilter hM hn ht p a b u).vec hM‖≤(4:ℝ)^p*‖u.vec hM‖ := by
  have hP (k : ℕ) (x : ScalarL2 M) : ‖(fullP hM t)^[k] x‖≤‖x‖ := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact (fullP_contract hM ht _).trans ih
  have hR (k : ℕ) (x : ScalarL2 M) : ‖(fullR hM t)^[k] x‖≤‖x‖ := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact (fullR_contraction hM ht _).trans ih
  rw [physicalFilter_vec,physicalFilterVec,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(4:ℝ)^p)]
  exact mul_le_mul_of_nonneg_left ((hP a _).trans (hR b _)) (by positivity)

def normalizedFilterChain (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) (u : SmoothPhysicalTrace n) (shift j : ℤ) : testSpace hM :=
  centeredPhysicalTest hM (physicalFilter hM hn ht (n+8)
    (((n:ℤ)+8+shift-j).toNat) (((n:ℤ)+8-shift+j).toNat) u)

theorem normalizedFilterChain_embed (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) (u : SmoothPhysicalTrace n) {shift j : ℤ}
    (hs₁ : -2≤shift) (hs₂ : shift≤2) (hj : -((n:ℤ)+4)≤j) :
    (embed hM (normalizedFilterChain hM hn ht u shift j)).val=
      (physicalFilter hM hn ht (n+8) (((n:ℤ)+8+shift-j).toNat)
        (((n:ℤ)+8-shift+j).toNat) u).vec hM := by
  exact actual_filtered_embed_val hM hn ht _ _ (by omega) u

theorem normalizedFilterChain_pair (hM : Hypersurface M) (hn : 0<n)
    {κ σ : ℝ} (hκ : 0<κ) (hσ : 0<σ)
    (u : SmoothPhysicalTrace n) {shift j : ℤ}
    (hs₁ : -2≤shift) (hs₂ : shift≤2) (hj₁ : -((n:ℤ)+4)≤j) (hj₂ : j<(n:ℤ)+4) :
    IsNormalPair hM (embed hM (normalizedFilterChain hM hn (div_pos hσ hκ) u shift j)).val
      ((κ/σ) • (embed hM (normalizedFilterChain hM hn (div_pos hσ hκ) u shift (j+1))).val) := by
  rw [normalizedFilterChain_embed hM hn _ u hs₁ hs₂ hj₁,
    normalizedFilterChain_embed hM hn _ u hs₁ hs₂ (by omega : -((n:ℤ)+4)≤j+1)]
  let a := ((n:ℤ)+8+shift-(j+1)).toNat
  let b := ((n:ℤ)+8-shift+j).toNat
  have hA : ((n:ℤ)+8+shift-j).toNat=a+1 := by dsimp [a];omega
  have hB : ((n:ℤ)+8-shift+(j+1)).toNat=b+1 := by dsimp [b];omega
  rw [hA,hB]
  exact physicalFilter_normalPair hM hn hκ hσ (n+8) a b u

theorem normalizedFilterChain_norm (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) (u : SmoothPhysicalTrace n) {shift j : ℤ}
    (hs₁ : -2≤shift) (hs₂ : shift≤2) (hj₁ : -((n:ℤ)+4)≤j) :
    ‖embed hM (normalizedFilterChain hM hn ht u shift j)‖≤(4:ℝ)^(n+8)*‖u.vec hM‖ := by
  change ‖(embed hM (normalizedFilterChain hM hn ht u shift j)).val‖≤_
  rw [normalizedFilterChain_embed hM hn ht u hs₁ hs₂ hj₁]
  exact physicalFilter_vec_uniform_norm hM hn ht _ _ _ u

theorem normalizedFilterChain_defect (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) (u : SmoothPhysicalTrace n) (shift j : ℤ) :
    B hM (normalizedFilterChain hM hn ht u shift j) (normalizedFilterChain hM hn ht u shift j)≤
      ((4:ℝ)^(n+8))^2*B hM (centeredPhysicalTest hM u) (centeredPhysicalTest hM u) :=
  physicalFilter_defect_contract hM hn ht _ _ _ u

/-- True normalized finite chains in the unmasked case. The input used
by the fixed-sphere lemma is the actual trace scaled by √κ, so neither
total surface area nor the normal parameter must be bounded. -/
theorem normalizedFilterChain_bulk_zero (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (u : ℕ→SmoothPhysicalTrace n) (κ σ : ℕ→ℝ)
    (hκ : ∀ i,0<κ i) (hσ : ∀ i,0<σ i)
    {K : ℝ} (hK : 0≤K) (hNorm : ∀ i,Real.sqrt (κ i)*‖(u i).vec (hM i)‖≤K)
    (hDef : Tendsto (fun i=>centeredIntrinsicDefect (M i)
      (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) ((n:ℝ)/2) (u i).value) atTop (𝓝 0))
    {shift : ℤ} (hs₁ : -2≤shift) (hs₂ : shift≤2) :
    let j i := physicalFilter (hM i) hn (div_pos (hσ i) (hκ i)) (n+8)
      (((n:ℤ)+8+shift-1).toNat) (((n:ℤ)+8-shift+1).toNat) (u i)
    Tendsto (fun i=>(κ i/Real.sqrt (σ i))*‖sphereValueL2 n
      (spherePoissonJet (hM i) ((j i).vec (hM i))).val‖) atTop (𝓝 0) := by
  let v i := (u i).scale (Real.sqrt (κ i))
  let a i := normalizedFilterChain (hM i) hn (div_pos (hσ i) (hκ i)) (v i) shift
  let r i := κ i/σ i
  have hr (i : ℕ) : 0<r i := div_pos (hκ i) (hσ i)
  have hPair (i : ℕ) (j : ℤ) (hj₁ : -((n:ℤ)+4)≤j) (hj₂ : j<(n:ℤ)+4) :
      IsNormalPair (hM i) (embed (hM i) (a i j)).val (r i • (embed (hM i) (a i (j+1))).val) :=
    normalizedFilterChain_pair (hM i) hn (hκ i) (hσ i) (v i) hs₁ hs₂ hj₁ hj₂
  have hN (i : ℕ) (j : ℤ) (hj₁ : -((n:ℤ)+4)≤j) (_hj₂ : j≤(n:ℤ)+4) :
      ‖embed (hM i) (a i j)‖≤(4:ℝ)^(n+8)*K := by
    apply (normalizedFilterChain_norm (hM i) hn _ (v i) hs₁ hs₂ hj₁).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show (v i).vec (hM i)=Real.sqrt (κ i) • (u i).vec (hM i) from SmoothPhysicalTrace.vec_scale _ _ _,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hNorm i
  have hDv : Tendsto (fun i=>B (hM i) (centeredPhysicalTest (hM i) (v i))
      (centeredPhysicalTest (hM i) (v i))) atTop (𝓝 0) := by
    apply hDef.congr
    intro i
    rw [←centeredPhysicalTest_scaled_defect (hM i) (hκ i)]
    change _=B (hM i) (centeredPhysicalTest (hM i) ((u i).scale (Real.sqrt (κ i))))
      (centeredPhysicalTest (hM i) ((u i).scale (Real.sqrt (κ i))))
    rw [centeredPhysicalTest_scale_defect,Real.sq_sqrt (hκ i).le]
  have hD (j : ℤ) : Tendsto (fun i=>B (hM i) (a i j) (a i j)) atTop (𝓝 0) := by
    apply squeeze_zero (fun i=>B_nonneg (hM i) hn _)
      (fun i=>normalizedFilterChain_defect (hM i) hn _ (v i) shift j)
    simpa only [mul_zero] using hDv.const_mul (((4:ℝ)^(n+8))^2)
  have h := (normal_chain_finite_bulk_zero hn M hM r hr a hPair ((4:ℝ)^(n+8)*K) (by positivity) hN hD).norm
  rw [norm_zero] at h
  apply h.congr
  intro i
  have he : (embed (hM i) (a i 1)).val=Real.sqrt (κ i) •
      (physicalFilter (hM i) hn (div_pos (hσ i) (hκ i)) (n+8)
        (((n:ℤ)+8+shift-1).toNat) (((n:ℤ)+8-shift+1).toNat) (u i)).vec (hM i) := by
    rw [show (embed (hM i) (a i 1)).val =
      (physicalFilter (hM i) hn (div_pos (hσ i) (hκ i)) (n+8)
        (((n:ℤ)+8+shift-1).toNat) (((n:ℤ)+8-shift+1).toNat) (v i)).vec (hM i) from
        normalizedFilterChain_embed (hM i) hn _ (v i) hs₁ hs₂ (by omega)]
    exact physicalFilter_vec_scale_input (hM i) hn _ _ _ _ (u i) _
  dsimp only [normalChainBulkJet]
  rw [he,smul_smul]
  have hScale : Real.sqrt (r i)*Real.sqrt (κ i)=κ i/Real.sqrt (σ i) := by
    dsimp only [r]
    rw [Real.sqrt_div (hκ i).le]
    calc
      _=(Real.sqrt (κ i))^2/Real.sqrt (σ i):=by ring
      _=_:=by rw [Real.sq_sqrt (hκ i).le]
  rw [hScale,map_smul]
  change ‖sphereValueL2 n ((κ i/Real.sqrt (σ i)) • _)‖=_
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (hκ i) (Real.sqrt_pos.mpr (hσ i)))]

end YauGap.Frequency
