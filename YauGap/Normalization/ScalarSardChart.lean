module

public import YauGap.Normalization.ScalarSardFlat
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Function
open scoped ContDiff Topology ENNReal NNReal

namespace YauGap.Normalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A noncritical scalar equation has a genuine local smooth parametrization
by the kernel of its derivative. Every neighboring point on the given
level belongs to the chart even after arbitrarily shrinking its parameter
neighborhood. -/
theorem scalar_level_chart {g : E → ℝ} {x : E} {k : ℕ} (hk : 0<k)
    (hg : ContDiffAt ℝ (k:ℕ∞ω) g x) (hL : fderiv ℝ g x≠0) :
    ∃ ψ : (fderiv ℝ g x).ker→E,
      ψ 0=x ∧ ContDiffAt ℝ (k:ℕ∞ω) ψ 0 ∧
      ∀ V∈𝓝 (0:(fderiv ℝ g x).ker), ∀ᶠ y in 𝓝 x,
        g y=g x → ∃ z∈V, ψ z=y := by
  letI := FiniteDimensional.completeSpace ℝ E
  let L := fderiv ℝ g x
  have hL' : L.toLinearMap ≠ 0 := by
    intro h
    apply hL
    ext z
    exact DFunLike.congr_fun h z
  have hsurj : L.range=⊤ := Module.Dual.range_eq_top_of_ne_zero hL'
  have hnonzero : (k:ℕ∞ω)≠0 := by exact_mod_cast hk.ne'
  have hd : HasStrictFDerivAt g L x := hg.hasStrictFDerivAt_fderiv hnonzero
  let H := L.ker_closedComplemented_of_finiteDimensional_range
  let φ : ImplicitFunctionData ℝ E ℝ L.ker :=
    { leftFun := g
      leftDeriv := L
      rightFun := fun y => Classical.choose H (y-x)
      rightDeriv := Classical.choose H
      pt := x
      hasStrictFDerivAt_leftFun := hd
      hasStrictFDerivAt_rightFun := (Classical.choose H).comp_hasStrictFDerivAt ((hasStrictFDerivAt_id x).sub_const x)
      range_leftDeriv := hsurj
      range_rightDeriv := LinearMap.range_eq_of_proj (Classical.choose_spec H)
      isCompl_ker := LinearMap.isCompl_of_proj (Classical.choose_spec H) }
  let ψ : L.ker→E := φ.implicitFunction (g x)
  have h0 : φ.prodFun φ.pt=(g x,(0:L.ker)) := by
    rw [ImplicitFunctionData.prodFun_apply]
    change (g x,Classical.choose H (x-x))=_
    simp
  have hψ : ψ 0=x := by
    change φ.implicitFunction (g x) 0=x
    rw [ImplicitFunctionData.implicitFunction_apply,← h0]
    have he : φ.toOpenPartialHomeomorph x=φ.prodFun φ.pt := by
      rw [ImplicitFunctionData.toOpenPartialHomeomorph_apply,ImplicitFunctionData.prodFun_apply]
    rw [← he]
    exact φ.toOpenPartialHomeomorph.left_inv φ.pt_mem_toOpenPartialHomeomorph_source
  have hRight : ContDiffAt ℝ (k:ℕ∞ω) φ.rightFun φ.pt := by
    change ContDiffAt ℝ (k:ℕ∞ω) (fun y => Classical.choose H (y-x)) x
    fun_prop
  have hLeft : ContDiffAt ℝ (k:ℕ∞ω) φ.leftFun φ.pt := hg
  have hφ := φ.contDiffAt_implicitFunction hLeft hRight hnonzero
  rw [h0] at hφ
  have hψ' : ContDiffAt ℝ (k:ℕ∞ω) ψ 0 := by
    have hι : ContDiffAt ℝ (k:ℕ∞ω) (fun z : L.ker => (g x,z)) 0 := by fun_prop
    exact hφ.comp 0 hι
  refine ⟨ψ,hψ,hψ',?_⟩
  intro V hV
  let e := φ.toOpenPartialHomeomorph
  have he : e x=(g x,(0:L.ker)) := by
    rw [ImplicitFunctionData.toOpenPartialHomeomorph_apply]
    change (g x,Classical.choose H (x-x))=_
    simp
  have hsrc : x∈e.source := φ.pt_mem_toOpenPartialHomeomorph_source
  have hcont : ContinuousAt (fun y => (e y).2) x := (e.continuousAt hsrc).snd
  have ht : Tendsto (fun y => (e y).2) (𝓝 x) (𝓝 (0:L.ker)) := by
    simpa only [he] using hcont.tendsto
  filter_upwards [ht hV,e.open_source.mem_nhds hsrc] with y hy hye hgy
  refine ⟨(e y).2,hy,?_⟩
  change φ.implicitFunction (g x) (e y).2=y
  rw [← hgy,ImplicitFunctionData.implicitFunction_apply]
  have he' : (g y,(e y).2)=e y := by
    apply Prod.ext
    · rw [ImplicitFunctionData.toOpenPartialHomeomorph_apply]
    · rfl
  rw [he']
  exact e.left_inv hye

end YauGap.Normalization
