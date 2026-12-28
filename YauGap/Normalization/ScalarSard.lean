module

public import YauGap.Normalization.ScalarSardInduction
public import YauGap.Rayleigh

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Function TopologicalSpace
open scoped ContDiff Topology ENNReal NNReal InnerProductSpace

namespace YauGap.Normalization

/-- Critical values of the actual restricted scalar on a smooth embedded
hypersurface in the manuscript's definition have zero Lebesgue measure. -/
theorem hypersurface_scalar_critical_values_null {n : ℕ} {M : Set (E (n+2))}
    (hM : Hypersurface M) {f : E (n+2)→ℝ} (hf : ContDiff ℝ ∞ f) :
    volume {t:ℝ | ∃ x∈M, f x=t ∧ surfaceGradient M f x=0}=0 := by
  classical
  choose! U X hPatch hCover using hM.2.2.2.1
  have hN (x : E (n+2)) (hx : x∈M) : X x '' U x∈𝓝[M] x := by
    obtain ⟨V,hV,hEq⟩ := (hPatch x hx).2.2.2.2
    have hxV : x∈V := by
      have h := hCover x hx
      rw [hEq] at h
      exact h.2
    rw [hEq]
    exact inter_mem_nhdsWithin _ (hV.mem_nhds hxV)
  obtain ⟨B,hB,hBc,hcover⟩ := countable_cover_nhdsWithin hN
  let C (x : E (n+2)) := (f ∘ X x) '' scalarCriticalSet (f∘X x) (U x)
  have hC (x : E (n+2)) (hx : x∈B) : volume (C x)=0 := by
    have hX := (hPatch x (hB hx)).2.1
    have hF := hf.comp_contDiffOn hX
    have hn : Module.finrank ℝ (E n)=n := by simp
    exact scalar_sard_finite n (E n) hn (f∘X x) (U x) (hPatch x (hB hx)).1
      (hF.of_le (by simp))
  refine measure_mono_null ?_ ((measure_biUnion_null_iff hBc).mpr hC)
  rintro t ⟨x,hx,he,hgrad⟩
  obtain ⟨b,hb,u,hu,hux⟩ := mem_iUnion₂.mp (hcover hx)
  have hp := hPatch b (hB hb)
  have hcrit : fderiv ℝ (f∘X b) u=0 := by
    ext a
    rw [← inner_surfaceGradient_chartDiff hp hu (hf.differentiable (by simp) _),hux,hgrad]
    simp
  exact mem_iUnion₂.mpr ⟨b,hb,⟨u,⟨hu,hcrit⟩,by simpa [Function.comp_apply,hux] using he⟩⟩

/-- Every nonempty open real interval contains an actual regular value;
no genericity witness or extra geometric hypothesis is assumed. -/
theorem exists_hypersurface_regular_value {n : ℕ} {M : Set (E (n+2))}
    (hM : Hypersurface M) {f : E (n+2)→ℝ} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a<b) :
    ∃ t∈Ioo a b, ∀ x∈M, f x=t→surfaceGradient M f x≠0 := by
  classical
  by_contra! h
  have hsub : Ioo a b ⊆ {t:ℝ | ∃ x∈M,f x=t ∧ surfaceGradient M f x=0} := by
    intro t ht
    exact h t ht
  have hz := measure_mono_null hsub (hypersurface_scalar_critical_values_null hM hf)
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hz
  linarith

end YauGap.Normalization
