module

public import YauGap.Frequency.Statement
public import YauGap.Normal.Selection

/-! # Matching the chart Laplacian and finite intrinsic spectral band -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Frequency

open Geometry Resolvent Intrinsic

variable {n : ℕ} {M : Set (E (n+2))}

theorem laplacian_iff {u b : E (n+2) → ℝ} :
    Laplacian M u b ↔ Green.IsLaplacian M u b := by
  constructor
  · intro h U X hX y hy
    obtain ⟨v,hv,hb⟩ := h U X hX y hy
    have he : v = tangentCoordinate X y (contract X y X) :=
      hX.2.2.1 y hy (hv.trans (fderiv_tangentCoordinate X y _).symm)
    subst v
    exact hb
  · intro h U X hX y hy
    exact ⟨tangentCoordinate X y (contract X y X),fderiv_tangentCoordinate X y _,h U X hX y hy⟩

theorem inBand_synthesize (hM : Hypersurface M) (hn : 0 < n)
    (b : ℝ) (c : SpectralIndex hM → ℝ) :
    InBand M b (synthesize hM hn (bandIndices hM b) c) := by
  classical
  refine ⟨_,?_,Set.eqOn_refl _ _⟩
  have he : synthesize hM hn (bandIndices hM b) c =
      ∑ i ∈ bandIndices hM b, c i • modeFunction hM hn i := by
    funext x
    simp only [synthesize,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨modeFunction_smooth hM hn i,eigenvalue i,(mem_bandIndices hM b i).mp hi,
    laplacian_iff.mpr (modeFunction_laplacian hM hn i)⟩

theorem inBand_of_cutoff (hM : Hypersurface M) (hn : 0 < n)
    {u : E (n+2) → ℝ} (hu : ContDiff ℝ ∞ u) {b : ℝ}
    (hcut : ∀ i, i ∉ bandIndices hM b →
      graphCoefficient hM (smoothGraphVector hM u hu) i = 0) :
    InBand M b u := by
  classical
  let p := smoothGraphVector hM u hu
  let a := bandFunction hM hn b p
  have ha := bandFunction_smooth hM hn b p
  have he : surfaceL2 hM a ha.continuous = surfaceL2 hM u hu.continuous := by
    apply (fullSpectralBasis hM).repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
    change graphCoefficient hM (bandGraph hM hn b p) i = graphCoefficient hM p i
    rw [coefficient_bandGraph]
    split
    · rfl
    · exact (hcut i ‹_›).symm
  obtain ⟨f,hf,hfa⟩ := inBand_synthesize hM hn b (graphCoefficient hM p)
  exact ⟨f,hf,hfa.trans (eqOn_of_surfaceL2_eq hM ha.continuous hu.continuous he)⟩

theorem defect_pairing (hM : Hypersurface M) {u v : E (n+2) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (he : Green.IsLaplacian M u (fun x => -(v x + (n:ℝ)/2*u x))) :
    (∫ x, u x * v x ∂probability M) =
      (dirichletEnergy M u - (n:ℝ)/2 * surfaceMass M u) / area M := by
  change (∫ x, u x * v x ∂areaProbability M) = _
  rw [integral_areaProbability hM, ← dirichletForm_self,
    Green.green_first hM hu (hv.continuous.add (continuous_const.mul hu.continuous)
      |>.neg |>.continuousOn) he hu,surfaceMass, ← integral_const_mul, ← integral_neg]
  have huc := hu.continuous
  have hvc := hv.continuous
  rw [← integral_sub]
  · apply congrArg (· / area M)
    exact integral_congr_ae (Eventually.of_forall fun x => by
      change u x * v x = -(u x * -(v x + (n : ℝ)/2 * u x)) - (n : ℝ)/2 * u x ^ 2
      ring)
  · apply surface_integrable_of_continuousOn hM
    fun_prop
  · apply surface_integrable_of_continuousOn hM
    fun_prop

end YauGap.Frequency
