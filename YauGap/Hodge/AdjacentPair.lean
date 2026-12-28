module

public import YauGap.Hodge.ScaledBudget
public import YauGap.Spectral.NormalChainBulkPair

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter Function Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Resolvent YauGap.Normal YauGap.Spectral

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)}

/-- Any true centered adjacent pair is the exact P/R split of its sum in
the actual closed intrinsic graph, not an independent decomposition. -/
theorem adjacent_normal_graph_split (hM : Hypersurface M) (hn : 0<n)
    {s : ℝ} (hs : 0<s) (k j : testSpace hM)
    (hPair : IsNormalPair hM (embed hM k).val (s⁻¹ • (embed hM j).val)) :
    let Q := inClosure hM k+inClosure hM j
    (graphFullP hM hn hs Q = inClosure hM k) ∧ (graphFullR hM hn hs Q = inClosure hM j) := by
  let Q := inClosure hM k+inClosure hM j
  let T := inverseNormal hM
  let u := embed hM k+embed hM j
  let y := s⁻¹ • embed hM j
  have hy : T.op y=embed hM k := by
    obtain ⟨p,hp,hT⟩ := hPair
    have hp' : p=y := Subtype.ext hp
    rw [hp',(centered hM).orthogonalProjectionOnto_mem_subspace_eq_self] at hT
    exact hT
  have hFlux : T.flux s u=y := (T.flux_iff hs u y).mpr (by
    rw [hy]; dsimp [u,y]; rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul])
  have hF : Q.val.fst=u.val := rfl
  have hFull : fullFlux hM s Q.val.fst=y.val := by
    unfold fullFlux
    change (T.flux s ((centered hM).orthogonalProjectionOnto Q.val.fst)).val=y.val
    rw [hF,(centered hM).orthogonalProjectionOnto_mem_subspace_eq_self,hFlux]
  have hR : graphFullR hM hn hs Q=inClosure hM j := by
    apply injective_Jambient hM
    change (graphFullR hM hn hs Q).val.fst=(embed hM j).val
    rw [graphFullR_spec]
    change s • fullFlux hM s Q.val.fst=(embed hM j).val
    rw [hFull]
    change s • (s⁻¹ • (embed hM j).val)=_
    rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  have hP : graphFullP hM hn hs Q=inClosure hM k := by
    apply injective_Jambient hM
    change (graphFullP hM hn hs Q).val.fst=(embed hM k).val
    rw [graphFullP_spec]
    change Q.val.fst - s • fullFlux hM s Q.val.fst=(embed hM k).val
    rw [hFull,hF]
    change (embed hM k).val+(embed hM j).val-s • (s⁻¹ • (embed hM j).val)=_
    rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul,add_sub_cancel_right]
  exact ⟨hP,hR⟩

/-- Adjacent physical pairs subtract in the genuine unbounded normal graph. -/
theorem adjacent_normal_pair_sub (hM : Hypersurface M) {r : ℝ}
    (k j f : testSpace hM)
    (h₁ : IsNormalPair hM (embed hM k).val (r • (embed hM j).val))
    (h₂ : IsNormalPair hM (embed hM j).val (r • (embed hM f).val)) :
    IsNormalPair hM (embed hM (k-j)).val (r • (embed hM (j-f)).val) := by
  obtain ⟨u,hu,hTu⟩ := h₁
  obtain ⟨v,hv,hTv⟩ := h₂
  refine ⟨u-v,?_,?_⟩
  · change u.val-v.val=r • ((embed hM (j-f)).val)
    rw [hu,hv,map_sub]
    change r • (embed hM j).val-r • (embed hM f).val=
      r • ((embed hM j).val-(embed hM f).val)
    rw [smul_sub]
  · rw [map_sub,hTu,hTv,map_sub]
    change _=(centered hM).orthogonalProjectionOnto ((embed hM k).val-(embed hM j).val)
    rw [map_sub]

/-- The two adjacent harmonic potentials' scaled gradient difference is
controlled by the two actual surface L² differences. The ambient normal
scale here is r=κ/σ, not the probability area parameter. -/
theorem adjacent_normal_bulk_difference_scaled (hM : Hypersurface M)
    {κ σ : ℝ} (hκ : 0<κ) (hσ : 0<σ) (k j f : testSpace hM)
    (h₁ : IsNormalPair hM (embed hM k).val ((κ/σ) • (embed hM j).val))
    (h₂ : IsNormalPair hM (embed hM j).val ((κ/σ) • (embed hM f).val)) :
    σ*‖sphereGradientVolume n
      (spherePoissonJet hM ((κ/σ) • (embed hM j).val)-
       spherePoissonJet hM ((κ/σ) • (embed hM f).val))‖^2 ≤
    κ*‖embed hM (k-j)‖*‖embed hM (j-f)‖ := by
  let r := κ/σ
  have hr : 0<r := div_pos hκ hσ
  have hSub := adjacent_normal_pair_sub hM k j f h₁ h₂
  have hEn := normal_chain_bulk_gradient_bound hM hr (k-j) (j-f) hSub
  have hN : ‖sphereGradientVolume n (normalChainBulkJet hM r (j-f))‖^2≤
      ‖embed hM (k-j)‖*‖embed hM (j-f)‖ := by
    change ‖vectorLpVolumeIso n (sideGradientL2 (unitSphere n) (normalChainBulkJet hM r (j-f)).val)‖^2≤_
    rwa [LinearIsometryEquiv.norm_map]
  have hEq : spherePoissonJet hM (r • (embed hM j).val)-spherePoissonJet hM (r • (embed hM f).val)=
      Real.sqrt r • normalChainBulkJet hM r (j-f) := by
    rw [← map_sub,← smul_sub,normalChainBulkJet,map_smul,map_smul,smul_smul,Real.mul_self_sqrt hr.le]
    rfl
  change σ*‖sphereGradientVolume n (spherePoissonJet hM (r • (embed hM j).val)-
    spherePoissonJet hM (r • (embed hM f).val))‖^2≤_
  rw [hEq,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hr.le,
    ← mul_assoc,show σ*r=κ by dsimp [r]; field_simp]
  exact (mul_le_mul_of_nonneg_left hN hκ.le).trans_eq (by ring)

end YauGap.Hodge
