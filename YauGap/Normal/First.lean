module

public import YauGap.Normal.SmoothGraph

/-! # Unit smooth inputs coming from the actual first Rayleigh values -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ContDiff

namespace YauGap.Normal

open Resolvent Geometry

variable {n : ℕ} {M : Set (E (n+2))}

def ofMeanZero (hM : Hypersurface M) {f : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f)
    (h₀ : (∫ x, f x ∂surfaceMeasure M) = 0) : testSpace hM :=
  ⟨smoothPair hM f hf, ⟨f,hf,rfl⟩,
    (centered_iff hM _).mpr ((inner_surfaceL2_one hM hf.continuous).trans h₀)⟩

theorem exists_first_unit (hM : Hypersurface M) (hn : 0 < n) :
    ∃ x : testSpace hM, ‖embed hM x‖ = 1 ∧ B hM x x = firstRayleighValue M - (n : ℝ) / 2 := by
  obtain ⟨f,hf,he⟩ := firstRayleighValue_attained hM hn
  obtain ⟨g,hg,hm,hd⟩ := exists_rayleigh_normalization hM hf
  let x := ofMeanZero hM hg.1 hg.2.1
  refine ⟨x,?_,?_⟩
  · change ‖surfaceL2 hM g hg.1.continuous‖ = 1
    have hh := (surfaceL2_norm_sq hM hg.1.continuous).trans hm
    nlinarith only [hh, norm_nonneg (surfaceL2 hM g hg.1.continuous)]
  · have hx : x.val = smoothPair hM g hg.1 := rfl
    rw [B_eq hM hx hx, thresholdForm, dirichletForm_self, surfaceInner_self, hd, he, hm, mul_one]

theorem first_unit_sequence (hn : 0 < n) {S : ℕ → Set (E (n+2))}
    (hS : ∀ i, Hypersurface (S i))
    (hlim : Tendsto (fun i => firstRayleighValue (S i)) atTop (𝓝 ((n:ℝ)/2))) :
    ∃ x : ∀ i, testSpace (hS i), (∀ i, ‖embed (hS i) (x i)‖ = 1) ∧
      Tendsto (fun i => B (hS i) (x i) (x i)) atTop (𝓝 0) := by
  choose x hx he using fun i => exists_first_unit (hS i) hn
  refine ⟨x,hx,?_⟩
  have ht := hlim.sub_const ((n:ℝ)/2)
  rw [sub_self] at ht
  exact ht.congr fun i => (he i).symm

end YauGap.Normal
