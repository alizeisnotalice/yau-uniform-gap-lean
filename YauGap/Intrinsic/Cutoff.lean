module

public import YauGap.Intrinsic.GraphSpectrum

/-! # Real smooth representatives of finite intrinsic spectral projections -/

@[expose] public noncomputable section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory
open Filter MeasureTheory Set

namespace YauGap.Intrinsic

open Resolvent

variable {n : ℕ} {M : Set (E (n+2))} (hM : Hypersurface M) (hn : 0 < n)

/-- A smooth ambient representative of an actual surface eigenspace basis vector. -/
def modeFunction (i : SpectralIndex hM) : E (n+2) → ℝ :=
  (classical_basis hM hn i).choose

theorem modeFunction_smooth (i : SpectralIndex hM) : ContDiff ℝ ∞ (modeFunction hM hn i) :=
  (classical_basis hM hn i).choose_spec.choose

theorem surfaceL2_modeFunction (i : SpectralIndex hM) :
    surfaceL2 hM (modeFunction hM hn i) (modeFunction_smooth hM hn i).continuous =
      fullSpectralBasis hM i :=
  (classical_basis hM hn i).choose_spec.choose_spec.1

theorem modeFunction_laplacian (i : SpectralIndex hM) :
    Green.IsLaplacian M (modeFunction hM hn i) (fun x => -(eigenvalue i * modeFunction hM hn i x)) :=
  (classical_basis hM hn i).choose_spec.choose_spec.2

def modeGraph (i : SpectralIndex hM) : graphClosure hM :=
  smoothGraphVector hM (modeFunction hM hn i) (modeFunction_smooth hM hn i)

theorem Jambient_modeGraph (i : SpectralIndex hM) :
    Jambient hM (modeGraph hM hn i) = fullSpectralBasis hM i :=
  surfaceL2_modeFunction hM hn i

theorem modeGraph_weak (i : SpectralIndex hM) :
    IsWeakEigenvector hM (eigenvalue i) (modeGraph hM hn i) := by
  obtain ⟨p, hp, he⟩ := exists_weakEigenvector_of_fullSpectralBasis hM i
  have heq : modeGraph hM hn i = p := injective_Jambient hM ((Jambient_modeGraph hM hn i).trans hp.symm)
  rw [heq]
  exact he

/-- Synthesis using finitely many genuine smooth ambient eigenfunction representatives. -/
def synthesize (S : Finset (SpectralIndex hM)) (c : SpectralIndex hM → ℝ) : E (n+2) → ℝ :=
  fun x => ∑ i ∈ S, c i * modeFunction hM hn i x

theorem synthesize_smooth (S : Finset (SpectralIndex hM)) (c : SpectralIndex hM → ℝ) :
    ContDiff ℝ ∞ (synthesize hM hn S c) :=
  ContDiff.sum (fun i _ => contDiff_const.mul (modeFunction_smooth hM hn i))

private theorem smoothPair_congr (hM : Hypersurface M) {f g : E (n+2) → ℝ} (hfg : f = g)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : smoothPair hM f hf = smoothPair hM g hg := by
  subst g
  rfl

theorem smoothGraphVector_synthesize (S : Finset (SpectralIndex hM)) (c : SpectralIndex hM → ℝ) :
    smoothGraphVector hM (synthesize hM hn S c) (synthesize_smooth hM hn S c) =
      ∑ i ∈ S, c i • modeGraph hM hn i := by
  classical
  apply Subtype.ext
  have he : (∑ i ∈ S, c i • modeGraph hM hn i : graphClosure hM).val =
      ∑ i ∈ S, c i • smoothPair hM (modeFunction hM hn i) (modeFunction_smooth hM hn i) := by
    change (graphClosure hM).subtype (∑ i ∈ S, c i • modeGraph hM hn i) = _
    rw [map_sum]
    simp only [map_smul]
    rfl
  rw [he]
  clear he
  change smoothPair hM (synthesize hM hn S c) (synthesize_smooth hM hn S c) =
    ∑ i ∈ S, c i • smoothPair hM (modeFunction hM hn i) (modeFunction_smooth hM hn i)
  induction S using Finset.induction_on with
  | empty =>
    have hz : synthesize hM hn ∅ c = (fun _ => 0) := by funext x; simp [synthesize]
    simp only [Finset.sum_empty]
    refine (smoothPair_congr hM hz _ contDiff_const).trans ?_
    simpa only [zero_smul, zero_mul] using
      smoothPair_mul hM (f := fun _ => 0) contDiff_const 0
  | @insert i S hi ih =>
    have he : synthesize hM hn (insert i S) c =
        fun x => c i * modeFunction hM hn i x + synthesize hM hn S c x := by
      funext x
      simp [synthesize, Finset.sum_insert hi]
    refine (smoothPair_congr hM he _
      ((contDiff_const.mul (modeFunction_smooth hM hn i)).add (synthesize_smooth hM hn S c))).trans ?_
    rw [Finset.sum_insert hi, smoothPair_add hM
      (contDiff_const.mul (modeFunction_smooth hM hn i)) (synthesize_smooth hM hn S c),
      smoothPair_mul, ih]

theorem surfaceL2_synthesize (S : Finset (SpectralIndex hM)) (c : SpectralIndex hM → ℝ) :
    surfaceL2 hM (synthesize hM hn S c) (synthesize_smooth hM hn S c).continuous =
      ∑ i ∈ S, c i • fullSpectralBasis hM i := by
  have he := congrArg (Jambient hM) (smoothGraphVector_synthesize hM hn S c)
  rw [map_sum] at he
  simp only [map_smul, Jambient_modeGraph] at he
  exact he

theorem surfaceGradientL2_synthesize (S : Finset (SpectralIndex hM)) (c : SpectralIndex hM → ℝ) :
    surfaceGradientL2 hM (synthesize hM hn S c) ((synthesize_smooth hM hn S c).of_le (by simp)) =
      ∑ i ∈ S, c i • surfaceGradientL2 hM (modeFunction hM hn i)
        ((modeFunction_smooth hM hn i).of_le (by simp)) := by
  let G := (WithLp.sndL 2 ℝ _ _).comp (graphClosure hM).subtypeL
  change G (smoothGraphVector hM (synthesize hM hn S c) (synthesize_smooth hM hn S c)) =
    ∑ i ∈ S, c i • G (modeGraph hM hn i)
  rw [smoothGraphVector_synthesize, map_sum]
  simp only [map_smul]

theorem coefficient_synthesize (S : Finset (SpectralIndex hM)) (c : SpectralIndex hM → ℝ)
    (i : SpectralIndex hM) [Decidable (i ∈ S)] :
    graphCoefficient hM (smoothGraphVector hM (synthesize hM hn S c)
      (synthesize_smooth hM hn S c)) i = if i ∈ S then c i else 0 := by
  classical
  change ⟪fullSpectralBasis hM i, surfaceL2 hM (synthesize hM hn S c)
    (synthesize_smooth hM hn S c).continuous⟫_ℝ = _
  rw [surfaceL2_synthesize, inner_sum]
  simp only [real_inner_smul_right, orthonormal_iff_ite.mp (fullSpectralBasis hM).orthonormal]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split <;> rfl

theorem modeGraph_weak_ambient (i : SpectralIndex hM) (q : graphClosure hM) :
    ⟪(modeGraph hM hn i).val.snd, q.val.snd⟫_ℝ =
      eigenvalue i * ⟪Jambient hM (modeGraph hM hn i), Jambient hM q⟫_ℝ := by
  rw [Jambient_eq_comp hM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change _ = eigenvalue i * ⟪scalarClosureEquiv hM (J hM (modeGraph hM hn i)),
    scalarClosureEquiv hM (J hM q)⟫_ℝ
  rw [LinearIsometryEquiv.inner_map_map]
  exact (modeGraph_weak hM hn i).2 q

theorem synthesize_weak_laplacian (S : Finset (SpectralIndex hM)) (c : SpectralIndex hM → ℝ)
    {g : E (n+2) → ℝ} (hg : ContDiff ℝ ∞ g) :
    dirichletForm M (synthesize hM hn S c) g =
      surfaceInner M (synthesize hM hn S (fun i => eigenvalue i * c i)) g := by
  rw [← inner_surfaceGradientL2 hM ((synthesize_smooth hM hn S c).of_le (by simp)) (hg.of_le (by simp)),
    ← inner_surfaceL2 hM (synthesize_smooth hM hn S _).continuous hg.continuous,
    surfaceGradientL2_synthesize, surfaceL2_synthesize, sum_inner, sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [real_inner_smul_left]
  have h := modeGraph_weak_ambient hM hn i (smoothGraphVector hM g hg)
  rw [Jambient_modeGraph] at h
  change ⟪surfaceGradientL2 hM (modeFunction hM hn i) ((modeFunction_smooth hM hn i).of_le (by simp)),
      surfaceGradientL2 hM g (hg.of_le (by simp))⟫_ℝ =
    eigenvalue i * ⟪fullSpectralBasis hM i, surfaceL2 hM g hg.continuous⟫_ℝ at h
  rw [h]
  ring

private theorem isLaplacian_of_smooth_pair (hM : Hypersurface M) {f L : E (n+2) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hL : ContDiff ℝ ∞ L)
    (h : ∀ g, ContDiff ℝ ∞ g → dirichletForm M f g = surfaceInner M L g) :
    Green.IsLaplacian M f (fun x => -L x) := by
  obtain ⟨A,hA,hΔ⟩ := Green.exists_smooth_laplacian hM hf
  let z (x : E (n+2)) := A x+L x
  have hz : ContDiff ℝ ∞ z := hA.add hL
  have he := (h z hz).symm.trans (Green.green_first hM hf hA.continuous.continuousOn hΔ hz)
  have hmass : surfaceMass M z = 0 := by
    have hI : Integrable (fun x => z x * A x) (surfaceMeasure M) :=
      surface_integrable_of_continuousOn hM (hz.continuous.mul hA.continuous).continuousOn
    have hJ : Integrable (fun x => L x * z x) (surfaceMeasure M) :=
      surface_integrable_of_continuousOn hM (hL.continuous.mul hz.continuous).continuousOn
    calc
      _ = ∫ x, L x * z x + z x * A x ∂surfaceMeasure M := by
        apply integral_congr_ae
        filter_upwards [] with x
        change (A x+L x)^2 = _
        dsimp [z]
        ring
      _ = 0 := by rw [integral_add hJ hI, ← surfaceInner, he, neg_add_cancel]
  intro V Y hY x hx
  rw [hΔ V Y hY x hx]
  have hmem := Area.patch_image_subset hY (Subset.refl V) (mem_image_of_mem Y hx)
  have hzero : z (Y x) = 0 := by
    by_contra hz0
    exact (surfaceMass_pos hM hz.continuous hmem hz0).ne' hmass
  exact eq_neg_of_add_eq_zero_left hzero

theorem synthesize_laplacian (S : Finset (SpectralIndex hM)) (c : SpectralIndex hM → ℝ) :
    Green.IsLaplacian M (synthesize hM hn S c)
      (fun x => -synthesize hM hn S (fun i => eigenvalue i * c i) x) :=
  isLaplacian_of_smooth_pair hM (synthesize_smooth hM hn S c) (synthesize_smooth hM hn S _)
    (fun _ hg => synthesize_weak_laplacian hM hn S c hg)

/-- Indices in the finite positive spectral band. -/
def bandIndices (B : ℝ) : Finset (SpectralIndex hM) :=
  ((finite_bounded_modes hM B).subset
    (show {i : SpectralIndex hM | 0 < eigenvalue i ∧ eigenvalue i ≤ B} ⊆ _ from fun _ hi => hi.2)).toFinset

@[simp] theorem mem_bandIndices (B : ℝ) (i : SpectralIndex hM) :
    i ∈ bandIndices hM B ↔ 0 < eigenvalue i ∧ eigenvalue i ≤ B :=
  Set.Finite.mem_toFinset _

/-- The actual smooth spectral projection onto the finite positive intrinsic band. -/
def bandFunction (B : ℝ) (p : graphClosure hM) : E (n+2) → ℝ :=
  synthesize hM hn (bandIndices hM B) (graphCoefficient hM p)

theorem bandFunction_smooth (B : ℝ) (p : graphClosure hM) :
    ContDiff ℝ ∞ (bandFunction hM hn B p) :=
  synthesize_smooth hM hn _ _

/-- The smooth residual `(-Δ - ℓ)` applied to the projected function. -/
def bandResidual (B ℓ : ℝ) (p : graphClosure hM) : E (n+2) → ℝ :=
  synthesize hM hn (bandIndices hM B) (fun i => (eigenvalue i-ℓ)*graphCoefficient hM p i)

theorem bandResidual_smooth (B ℓ : ℝ) (p : graphClosure hM) :
    ContDiff ℝ ∞ (bandResidual hM hn B ℓ p) :=
  synthesize_smooth hM hn _ _

theorem bandFunction_laplacian (B ℓ : ℝ) (p : graphClosure hM) :
    Green.IsLaplacian M (bandFunction hM hn B p)
      (fun x => -(bandResidual hM hn B ℓ p x + ℓ * bandFunction hM hn B p x)) := by
  have hl := synthesize_laplacian hM hn (bandIndices hM B) (graphCoefficient hM p)
  have he (x : E (n+2)) :
      synthesize hM hn (bandIndices hM B) (fun i => eigenvalue i * graphCoefficient hM p i) x =
        bandResidual hM hn B ℓ p x + ℓ * bandFunction hM hn B p x := by
    simp only [synthesize, bandResidual, bandFunction, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simpa only [bandFunction, he] using hl

end YauGap.Intrinsic
