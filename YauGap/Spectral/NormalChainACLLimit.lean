module

public import YauGap.Spectral.NormalChainACL
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Interval Topology

namespace YauGap.Spectral

/-- A continuous representative of an L¹ limit of real primitives with
L¹-convergent derivatives is absolutely continuous and has the asserted
derivative almost everywhere on the entire closed interval. -/
theorem normal_chain_acl_line_of_L1 (a b : ℝ) (hab : a < b) (f g : ℝ → ℝ)
    (hF : ContinuousOn f (Icc a b)) (hG : IntegrableOn g (Icc a b))
    (fseq gseq : ℕ → ℝ → ℝ)
    (hGseq : ∀ i, IntegrableOn (gseq i) (Icc a b))
    (hPrimitive : ∀ i x, x ∈ Icc a b → fseq i x - fseq i a = ∫ t in a..x, gseq i t)
    (hFseq : Tendsto (fun i => eLpNorm (fseq i - f) 1 (volume.restrict (Icc a b))) atTop (𝓝 0))
    (hL1 : Tendsto (fun i => ∫ t in Icc a b, ‖gseq i t - g t‖) atTop (𝓝 0)) :
    AbsolutelyContinuousOnInterval f a b ∧
      deriv f =ᵐ[volume.restrict (Icc a b)] g := by
  let I := Icc a b
  let P (x : ℝ) := ∫ t in a..x, g t
  let Pseq (i : ℕ) (x : ℝ) := ∫ t in a..x, gseq i t
  have hIP : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 hG
  have hAC : AbsolutelyContinuousOnInterval P a b :=
    hIP.absolutelyContinuousOnInterval_intervalIntegral (by rw [uIcc_of_le hab.le]; exact left_mem_Icc.mpr hab.le)
  have hPC : ContinuousOn P I := by
    simpa only [I, uIcc_of_le hab.le] using hAC.continuousOn
  have hPL (x : ℝ) (hx : x ∈ I) : Tendsto (fun i => Pseq i x) atTop (𝓝 (P x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hL1
    have hSub : Icc a x ⊆ I := Icc_subset_Icc_right hx.2
    have hInt₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).2 ((hGseq i).mono_set hSub)
    have hInt₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).2 (hG.mono_set hSub)
    dsimp only [P, Pseq]
    rw [← intervalIntegral.integral_sub hInt₁ hInt₂]
    refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
    rw [intervalIntegral.integral_of_le hx.1]
    apply integral_mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans hSub))
    · exact ae_of_all _ fun _ => norm_nonneg _
    · exact ((hGseq i).sub hG).norm
  have hMeasure : TendstoInMeasure (volume.restrict I) fseq atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm (by simp : (1 : ℝ≥0∞) ≠ 0) hFseq
  obtain ⟨σ, hσ, hσF⟩ := hMeasure.exists_seq_tendsto_ae
  have hA : ∀ᵐ x ∂volume.restrict I, x ∈ I ∧
      Tendsto (fun i => fseq (σ i) x - Pseq (σ i) x) atTop (𝓝 (f x - P x)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc, hσF] with x hx hxF
    exact ⟨hx, hxF.sub ((hPL x hx).comp hσ.tendsto_atTop)⟩
  let : NeBot (ae ((volume : Measure ℝ).restrict I)) := ae_neBot.mpr (by
    intro h
    have h' := congrArg (fun μ : Measure ℝ => μ univ) h
    rw [Measure.restrict_apply_univ] at h'
    change volume (Icc a b) = 0 at h'
    rw [Real.volume_Icc] at h'
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' h')
  obtain ⟨z, hz, hzL⟩ := hA.exists
  let c := f z - P z
  have hAeq : (fun x => f x - P x) =ᵐ[volume.restrict I] fun _ => c := by
    filter_upwards [hA] with x hx
    apply tendsto_nhds_unique hx.2
    refine hzL.congr fun i => ?_
    have hxE := hPrimitive (σ i) x hx.1
    have hzE := hPrimitive (σ i) z hz
    change fseq (σ i) x - fseq (σ i) a = Pseq (σ i) x at hxE
    change fseq (σ i) z - fseq (σ i) a = Pseq (σ i) z at hzE
    linarith
  have hOpen : EqOn (fun x => f x - P x) (fun _ => c) (Ioo a b) := by
    exact Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℝ))
      (hAeq.filter_mono (ae_mono (Measure.restrict_mono_set _ Ioo_subset_Icc_self)))
      isOpen_Ioo ((hF.sub hPC).mono Ioo_subset_Icc_self) continuousOn_const
  have hClosed : EqOn f (fun x => P x + c) I := by
    have hAll := hOpen.of_subset_closure (hF.sub hPC) continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
    exact fun x hx => by have h := hAll hx; dsimp at h ⊢; linarith
  have hConst : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b := by
    have h : LipschitzOnWith 0 (fun _ : ℝ => c) (uIcc a b) :=
      LipschitzOnWith.of_dist_le_mul (fun _ _ _ _ => by simp)
    exact h.absolutelyContinuousOnInterval
  refine ⟨(hAC.fun_add hConst).congr (by rw [uIcc_of_le hab.le]; exact hClosed.symm), ?_⟩
  have hGdev : ∀ᵐ x ∂volume.restrict I, x ∈ I ∧ HasDerivAt P (g x) x := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc,
      ae_restrict_of_ae hIP.ae_hasDerivAt_integral] with x hx hp
    have hAI : a ∈ uIcc a b := left_mem_uIcc
    exact ⟨hx, hp (by simpa only [uIcc_of_le hab.le] using hx) a hAI⟩
  have hnEnd (x : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, t ≠ x :=
    ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [hGdev, hnEnd a, hnEnd b] with x hx hxa hxb
  have hInterior : x ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hx.1.1 hxa.symm, lt_of_le_of_ne hx.1.2 hxb⟩
  have hEq : f =ᶠ[𝓝 x] fun y => P y + c := by
    have hMem : ∀ᶠ y in 𝓝 x, y ∈ Ioo a b := Ioo_mem_nhds hInterior.1 hInterior.2
    exact hMem.mono fun y hy => hClosed (Ioo_subset_Icc_self hy)
  exact ((hx.2.add_const c).congr_of_eventuallyEq hEq).deriv

end YauGap.Spectral
