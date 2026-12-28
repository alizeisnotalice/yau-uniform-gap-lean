module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.ContinuousOn

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace YauGap.Limit

/-- A derivative bound on the active branches of a closed two-piece
cover is sufficient, even if the switching set is infinite. -/
theorem gluedSegment_upper {a b C : ℝ} (hab : a ≤ b) (S : Bool → Set ℝ)
    (hS : ∀ s, IsClosed (S s)) (hCover : Icc a b ⊆ S false ∪ S true)
    (f : ℝ → ℝ) (g g' : Bool → ℝ → ℝ)
    (hEq : ∀ s, EqOn f (g s) (S s ∩ Icc a b))
    (hCont : ∀ s, ContinuousOn (g s) (S s ∩ Icc a b))
    (hDeriv : ∀ s x, x ∈ S s ∩ Ico a b → HasDerivAt (g s) (g' s x) x)
    (hBound : ∀ s x, x ∈ S s ∩ Ico a b → g' s x ≤ C) :
    f b - f a ≤ C*(b-a) := by
  let U := Icc a b
  have hCoverEq : U = (S false ∩ U) ∪ (S true ∩ U) := by
    ext x; constructor
    · intro hx
      exact (hCover hx).elim (fun h=>Or.inl ⟨h,hx⟩) (fun h=>Or.inr ⟨h,hx⟩)
    · rintro (⟨_,hx⟩|⟨_,hx⟩) <;> exact hx
  have hF : ContinuousOn f U := by
    rw [hCoverEq]
    have h0 : ContinuousOn f (S false ∩ U) := (hCont false).congr (hEq false)
    have h1 : ContinuousOn f (S true ∩ U) := (hCont true).congr (hEq true)
    exact h0.union_of_isClosed h1 ((hS false).inter isClosed_Icc) ((hS true).inter isClosed_Icc)
  have hLoc : ∀ x ∈ Ico a b, ∀ r : ℝ, C < r →
      ∃ᶠ z in 𝓝[>] x, slope f x z < r := by
    intro x hx r hr
    have hxx : x ∈ U := ⟨hx.1,hx.2.le⟩
    have hU : ∀ᶠ z in 𝓝[>] x, z ∈ U := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)] with z hz hz'
      exact ⟨hx.1.trans hz.le,hz'.le⟩
    have hEach (s : Bool) : ∀ᶠ z in 𝓝[>] x, z ∈ S s → slope f x z < r := by
      by_cases hs : x ∈ S s
      · have hd := hDeriv s x ⟨hs,hx⟩
        have hSl := hd.hasDerivWithinAt (s:=Ioi x)
        have hEv := hSl.limsup_slope_le' (lt_irrefl x) ((hBound s x ⟨hs,hx⟩).trans_lt hr)
        filter_upwards [hEv,hU] with z hz hzU hzs
        simpa only [slope, hEq s ⟨hs,hxx⟩, hEq s ⟨hzs,hzU⟩] using hz
      · have hOff : ∀ᶠ z in 𝓝[>] x, z ∉ S s :=
          mem_nhdsWithin_of_mem_nhds ((hS s).isOpen_compl.mem_nhds hs)
        exact hOff.mono fun _ hz h => (hz h).elim
    apply Eventually.frequently
    filter_upwards [hU,hEach false,hEach true] with z hz h0 h1
    exact (hCover hz).elim h0 h1
  have hUpper := image_le_of_liminf_slope_right_le_deriv_boundary (f:=f) (B:=fun t=>f a+C*(t-a))
    (B':=fun _=>C) hF (by simp)
    (by fun_prop)
    (fun x _=>by
      have hd := ((hasDerivAt_const x (c:=f a)).add (((hasDerivAt_id x).sub_const a).const_mul C)).hasDerivWithinAt (s:=Ici x)
      convert hd using 1
      · funext t; rfl
      · simp)
    hLoc (x:=b) ⟨hab,le_rfl⟩
  linarith

theorem gluedSegment_abs {a b C : ℝ} (hab : a ≤ b) (S : Bool → Set ℝ)
    (hS : ∀ s, IsClosed (S s)) (hCover : Icc a b ⊆ S false ∪ S true)
    (f : ℝ → ℝ) (g g' : Bool → ℝ → ℝ)
    (hEq : ∀ s, EqOn f (g s) (S s ∩ Icc a b))
    (hCont : ∀ s, ContinuousOn (g s) (S s ∩ Icc a b))
    (hDeriv : ∀ s x, x ∈ S s ∩ Ico a b → HasDerivAt (g s) (g' s x) x)
    (hBound : ∀ s x, x ∈ S s ∩ Ico a b → |g' s x| ≤ C) :
    |f b-f a| ≤ C*(b-a) := by
  have hUpper := gluedSegment_upper hab S hS hCover f g g' hEq hCont hDeriv
    (fun s x hx => (abs_le.mp (hBound s x hx)).2)
  have hLower := gluedSegment_upper hab S hS hCover (-f) (fun s => -(g s)) (fun s=> -(g' s))
    (fun s x hx => congrArg Neg.neg (hEq s hx)) (fun s=>(hCont s).neg)
    (fun s x hx=>(hDeriv s x hx).neg)
    (fun s x hx=>by have hh: -C≤g' s x:=(abs_le.mp (hBound s x hx)).1;change -(g' s x)≤C;linarith)
  apply abs_le.mpr
  exact ⟨by change -f b - -f a ≤ _ at hLower;linarith,hUpper⟩

end YauGap.Limit
