module

public import YauGap.Resolvent.Closability
public import YauGap.Resolvent.FullL2

@[expose] public noncomputable section

namespace YauGap.Sampling

open YauGap.Resolvent
open Filter MeasureTheory
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

variable {n : ℕ} {M : Set (E (n + 2))}

/-- The scalar resolvent eigenbasis lifts to the first-order graph by
applying the adjoint of the scalar embedding. -/
def volumeGraphMode (hM : Hypersurface M) (i : SpectralIndex hM) : graphClosure hM :=
  (Real.sqrt i.1)⁻¹ • (Jambient hM).adjoint (fullSpectralBasis hM i)

private theorem volumeGraphMode_inner (hM : Hypersurface M) (i : SpectralIndex hM)
    (p : graphClosure hM) :
    ⟪volumeGraphMode hM i, p⟫_ℝ = (Real.sqrt i.1)⁻¹ * ⟪fullSpectralBasis hM i, Jambient hM p⟫_ℝ := by
  exact (real_inner_smul_left ((Jambient hM).adjoint (fullSpectralBasis hM i)) p
    (Real.sqrt i.1)⁻¹).trans (congrArg ((Real.sqrt i.1)⁻¹ * ·)
      ((Jambient hM).adjoint_inner_left p (fullSpectralBasis hM i)))

theorem volumeGraphMode_orthonormal (hM : Hypersurface M) :
    Orthonormal ℝ (volumeGraphMode hM) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [volumeGraphMode_inner, volumeGraphMode, map_smul]
  change (Real.sqrt i.1)⁻¹ * ⟪fullSpectralBasis hM i,
    (Real.sqrt j.1)⁻¹ • Rambient hM (fullSpectralBasis hM j)⟫_ℝ = _
  rw [Rambient_fullSpectralBasis, real_inner_smul_right, real_inner_smul_right,
    orthonormal_iff_ite.mp (fullSpectralBasis hM).orthonormal i j]
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte, mul_one]
    have hi := spectralValue_pos hM i
    have hs := Real.sqrt_pos.2 hi
    calc
      _ = (Real.sqrt i.1) ^ 2 * (Real.sqrt i.1)⁻¹ ^ 2 := by rw [Real.sq_sqrt hi.le]; ring
      _ = 1 := by field_simp [hs.ne']
  · simp [hij]

theorem volumeGraphMode_span_orthogonal_eq_bot (hM : Hypersurface M) :
    (Submodule.span ℝ (Set.range (volumeGraphMode hM)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro p hp
  have h_coeff (i : SpectralIndex hM) :
      ⟪fullSpectralBasis hM i, Jambient hM p⟫_ℝ = 0 := by
    have h := (Submodule.mem_orthogonal _ _).1 hp (volumeGraphMode hM i)
      (Submodule.subset_span ⟨i, rfl⟩)
    rw [volumeGraphMode_inner] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (Real.sqrt_pos.2 (spectralValue_pos hM i)).ne')
  have h_zero : Jambient hM p = 0 := by
    let e := fullSpectralBasis hM
    apply e.repr.injective
    apply lp.ext
    funext i
    change e.repr (Jambient hM p) i = e.repr 0 i
    rw [e.repr_apply_apply, map_zero, FunLike.coe_zero, Pi.zero_apply]
    exact h_coeff i
  exact (Submodule.mem_bot ℝ).2 ((injective_Jambient hM) (by simpa using h_zero))

/-- Completeness in the graph norm follows from closability of the
tangential derivative and completeness of the scalar modes. -/
def volumeGraphBasis (hM : Hypersurface M) : HilbertBasis (SpectralIndex hM) ℝ (graphClosure hM) :=
  HilbertBasis.mkOfOrthogonalEqBot (volumeGraphMode_orthonormal hM)
    (volumeGraphMode_span_orthogonal_eq_bot hM)

private theorem volumeGraphBasis_apply (hM : Hypersurface M) (i : SpectralIndex hM) :
    volumeGraphBasis hM i = volumeGraphMode hM i := by
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (volumeGraphMode_orthonormal hM)
    (volumeGraphMode_span_orthogonal_eq_bot hM)) i

theorem volumeGraphBasis_repr (hM : Hypersurface M) (p : graphClosure hM) (i : SpectralIndex hM) :
    (volumeGraphBasis hM).repr p i =
      (Real.sqrt i.1)⁻¹ * (fullSpectralBasis hM).repr (Jambient hM p) i := by
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    volumeGraphBasis_apply, volumeGraphMode_inner]

/-- Parseval in the graph and scalar Hilbert spaces identifies the exact
Dirichlet energy of every graph trace. -/
theorem hasSum_volumeTraceEnergy (hM : Hypersurface M) (p : graphClosure hM) :
    HasSum (fun i : SpectralIndex hM =>
      (i.1⁻¹ - 1) * ⟪fullSpectralBasis hM i, Jambient hM p⟫_ℝ ^ 2) (‖p.val.snd‖ ^ 2) := by
  have h_graph := (volumeGraphBasis hM).hasSum_norm_inner_sq p
  have h_scalar := (fullSpectralBasis hM).hasSum_norm_inner_sq (Jambient hM p)
  have h_sq :
      ‖p‖ ^ 2 - ‖Jambient hM p‖ ^ 2 = ‖p.val.snd‖ ^ 2 := by
    have h := graph_inner hM p p
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at h
    change ‖p‖ ^ 2 = ‖Jambient hM p‖ ^ 2 + ‖p.val.snd‖ ^ 2 at h
    linarith only [h]
  rw [← h_sq]
  convert h_graph.sub h_scalar using 1
  funext i
  change (i.1⁻¹ - 1) * ⟪fullSpectralBasis hM i, Jambient hM p⟫_ℝ ^ 2 =
    ‖⟪volumeGraphBasis hM i, p⟫_ℝ‖ ^ 2 - ‖⟪fullSpectralBasis hM i, Jambient hM p⟫_ℝ‖ ^ 2
  rw [volumeGraphBasis_apply, volumeGraphMode_inner, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt (spectralValue_pos hM i).le]
  ring

/-- The energy identity for a smooth trace and any finite scaling of
surface area. The weighted coefficients are the ordinary scalar
Parseval coefficients squared, each multiplied by the area scaling. -/
theorem hasSum_volumeSmoothTraceEnergy_scaled (hM : Hypersurface M)
    (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) (c : ℝ≥0∞) :
    HasSum (fun i : SpectralIndex hM => (i.1⁻¹ - 1) *
      (c.toReal * ⟪fullSpectralBasis hM i, surfaceL2 hM f hf.continuous⟫_ℝ ^ 2))
      (∫ x, ‖surfaceGradient M f x‖ ^ 2 ∂(c • surfaceMeasure M)) := by
  have h := hasSum_volumeTraceEnergy hM (smoothGraphVector hM f hf)
  change HasSum (fun i : SpectralIndex hM => (i.1⁻¹ - 1) *
    ⟪fullSpectralBasis hM i, surfaceL2 hM f hf.continuous⟫_ℝ ^ 2)
    (‖surfaceGradientL2 hM f (hf.of_le (by simp))‖ ^ 2) at h
  rw [surfaceGradientL2_norm_sq] at h
  rw [integral_smul_measure, smul_eq_mul]
  convert h.mul_left c.toReal using 1
  · funext i
    ring
  · rfl

/-- Scalar convergence with bounded tangential energy stays in the
closed surface gradient graph. The graph Hilbert basis gives the
lower bound on the limit energy directly from finite sums. -/
theorem exists_surfaceGraph_of_tendsto_with_energy_bound (hM : Hypersurface M)
    (p : ℕ → graphClosure hM) (u : ScalarL2 M) (Bₖ : ℕ → ℝ) (B : ℝ)
    (h_u : Tendsto (fun k => Jambient hM (p k)) atTop (𝓝 u))
    (h_Blim : Tendsto Bₖ atTop (𝓝 B)) (h_B : ∀ᶠ k in atTop, ‖(p k).val.snd‖ ^ 2 ≤ Bₖ k) :
    ∃ q : graphClosure hM, Jambient hM q = u ∧ ‖q.val.snd‖ ^ 2 ≤ B := by
  let e := fullSpectralBasis hM
  let E₁ := volumeGraphBasis hM
  let a (i : SpectralIndex hM) := (Real.sqrt i.1)⁻¹ * ⟪e i, u⟫_ℝ
  have h_graph (q : graphClosure hM) : ‖q‖ ^ 2 = ‖Jambient hM q‖ ^ 2 + ‖q.val.snd‖ ^ 2 := by
    have h := graph_inner hM q q
    simp only [real_inner_self_eq_norm_sq] at h
    exact h
  have h_coeff (i : SpectralIndex hM) :
      Tendsto (fun k => ⟪E₁ i, p k⟫_ℝ) atTop (𝓝 (a i)) := by
    change Tendsto (fun k => ⟪volumeGraphBasis hM i, p k⟫_ℝ) atTop (𝓝 (a i))
    simp_rw [volumeGraphBasis_apply, volumeGraphMode_inner]
    exact (tendsto_const_nhds.inner h_u).const_mul _
  have h_fin (s : Finset (SpectralIndex hM)) : ∑ i ∈ s, ‖a i‖ ^ 2 ≤ ‖u‖ ^ 2 + B := by
    have h_fin_lim : Tendsto (fun k => ∑ i ∈ s, ‖⟪E₁ i, p k⟫_ℝ‖ ^ 2) atTop
        (𝓝 (∑ i ∈ s, ‖a i‖ ^ 2)) :=
      tendsto_finsetSum _ (fun i _ => (h_coeff i).norm.pow 2)
    have h_bound_lim : Tendsto (fun k => ‖Jambient hM (p k)‖ ^ 2 + Bₖ k) atTop (𝓝 (‖u‖ ^ 2 + B)) :=
      (h_u.norm.pow 2).add h_Blim
    apply le_of_tendsto_of_tendsto h_fin_lim h_bound_lim
    filter_upwards [h_B] with k hk
    have h_parseval := E₁.hasSum_norm_inner_sq (p k)
    calc
      _ ≤ ‖p k‖ ^ 2 := by
        rw [← h_parseval.tsum_eq]
        exact h_parseval.summable.sum_le_tsum s (fun i _ => sq_nonneg _)
      _ ≤ _ := by rw [h_graph]; exact add_le_add_right hk _
  have h_a : Memℓp a (2 : ℝ≥0∞) := by
    refine memℓp_gen' (C := ‖u‖ ^ 2 + B) (fun s => ?_)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h_fin s
  let v : lp (fun _ : SpectralIndex hM => ℝ) 2 := ⟨a, h_a⟩
  let q := E₁.repr.symm v
  have h_repr : E₁.repr q = v := E₁.repr.apply_symm_apply v
  have h_val : Jambient hM q = u := by
    apply e.repr.injective
    apply lp.ext
    funext i
    change e.repr (Jambient hM q) i = e.repr u i
    rw [e.repr_apply_apply, e.repr_apply_apply]
    have h_i := congrArg (fun b : lp (fun _ : SpectralIndex hM => ℝ) 2 => b i) h_repr
    change E₁.repr q i = a i at h_i
    rw [E₁.repr_apply_apply] at h_i
    change ⟪volumeGraphBasis hM i, q⟫_ℝ = _ at h_i
    rw [volumeGraphBasis_apply, volumeGraphMode_inner] at h_i
    exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.2 (spectralValue_pos hM i)).ne') h_i
  have h_q : ‖q‖ ^ 2 ≤ ‖u‖ ^ 2 + B := by
    let s := E₁.hasSum_norm_inner_sq q
    rw [← s.tsum_eq]
    apply s.summable.tsum_le_of_sum_le
    intro t
    calc
      _ = ∑ i ∈ t, ‖a i‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← E₁.repr_apply_apply, h_repr]
        rfl
      _ ≤ _ := h_fin t
  rw [h_graph, h_val] at h_q
  exact ⟨q, h_val, le_of_add_le_add_left h_q⟩

end YauGap.Sampling
