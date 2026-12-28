module

public import YauGap.Spectral.NormalChainSphereOscillation
public import YauGap.Separation.Global
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

/-- A continuous function is constant if its square vanishes against
the controlling energy measure and local Poincare holds. This direct
local argument avoids invoking an unproved nonlinear weak chain rule. -/
theorem normal_chain_zero_energy_constant {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [PreconnectedSpace X]
    (μ η : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure η] [IsOpenPosMeasure μ]
    (W : X→ℝ) (hW : Continuous W) (hInt : Integrable (fun y=>(W y)^2) η)
    (hZero : ∫ y,(W y)^2 ∂η=0)
    (hOsc : ∀ x r,0 < r → r ≤ 1/2 → η (ball x (2*r))=0→
      ∃ A:ℝ, Integrable (fun y=>(W y-A)^2) (μ.restrict (ball x r)) ∧
        (∫ y in ball x r,(W y-A)^2 ∂μ)=0) :
    ∃ C:ℝ,∀ x,W x=C := by
  by_cases hz : ∀ x,W x=0
  · exact ⟨0,hz⟩
  push Not at hz
  obtain ⟨x,hx⟩ := hz
  have hAE : ∀ᵐ y ∂η,W y=0 := by
    have h := (integral_eq_zero_iff_of_nonneg (fun y=>sq_nonneg (W y)) hInt).mp hZero
    exact h.mono fun y hy=>sq_eq_zero_iff.mp hy
  let C := W x
  let F := {y:X|W y=C}
  have hFclosed : IsClosed F := isClosed_eq hW continuous_const
  have hFopen : IsOpen F := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hy₀ : W y≠0 := (show W y=C from hy) ▸ hx
    have hN : {z:X|W z≠0} ∈ 𝓝 y := (isOpen_ne.preimage hW).mem_nhds hy₀
    obtain ⟨δ,hδ,hδB⟩ := Metric.mem_nhds_iff.mp hN
    let r := min (δ/2) (1/2)
    have hr : 0<r := lt_min (by positivity) (by norm_num)
    have hr₁ : r≤1/2 := min_le_right _ _
    have hSub : ball y (2*r)⊆{z:X|W z≠0} :=
      (ball_subset_ball (by dsimp [r];linarith [min_le_left (δ/2) (1/2:ℝ)])).trans hδB
    have hη : η (ball y (2*r))=0 := measure_mono_null hSub (by simpa only [ae_iff] using hAE)
    obtain ⟨A,hI,hZ⟩ := hOsc y r hr hr₁ hη
    have hZA := (integral_eq_zero_iff_of_nonneg (fun z=>sq_nonneg (W z-A)) hI).mp hZ
    have he : W=ᵐ[μ.restrict (ball y r)] (fun _=>A) :=
      hZA.mono fun z hz=>sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    have hEq := eqOn_open_of_ae_eq he isOpen_ball hW.continuousOn continuous_const.continuousOn
    have hAy : W y=A := hEq (mem_ball_self hr)
    have hB : ball y r⊆F := fun z hz=>(hEq hz).trans (hAy.symm.trans hy)
    exact mem_of_superset (ball_mem_nhds y hr) hB
  have hAll : F=univ := IsClopen.eq_univ ⟨hFclosed,hFopen⟩ ⟨x,rfl⟩
  exact ⟨C,fun y=>(show y∈F from hAll.symm ▸ mem_univ y)⟩

variable {n : ℕ}
local notation "S" => BesselTraceSphere (E (n+2))

theorem normal_chain_sphereVolume_open_pos (n : ℕ) : IsOpenPosMeasure (normalChainSphereVolume n) := by
  obtain ⟨c,U,hc,hU,hV⟩ := normal_chain_sphereVolume_bounds n
  refine ⟨fun A hA hNE=>?_⟩
  obtain ⟨x,hx⟩ := hNE
  obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds hx)
  let s := min r (1/2:ℝ)
  have hs : 0<s := lt_min hr (by norm_num)
  have hB : 0<(normalChainSphereVolume n).real (ball x s) :=
    (mul_pos hc (pow_pos hs _)).trans_le (hV x s hs (min_le_right _ _)).1
  intro hZero
  have he : normalChainSphereVolume n (ball x s)=0 :=
    measure_mono_null ((ball_subset_ball (min_le_left _ _)).trans hSub) hZero
  simp only [measureReal_def,he,ENNReal.toReal_zero,lt_irrefl] at hB

/-- Actual full weak jet with vanishing weighted energy has constant
continuous representative on the sphere, including a possible shift. -/
theorem normal_chain_actual_zero_bulk (p : sphereMeanZeroSpace n) (d : ℝ)
    (η : Measure S) [IsFiniteMeasure η]
    (hη : normalChainDensity (sphereVolume n)
      (fun y=>‖sideGradientL2 (unitSphere n) p.val y‖^2) ≤ η.map Subtype.val)
    (W : E (n+2)→ℝ) (hW : Continuous W)
    (hRep : W=ᵐ[sphereVolume n] normalChainFullValue p d)
    (hZero : ∫ y:S,(W y.val)^2 ∂η=0) :
    ∃ C:ℝ,∀ y:S,W y.val=C := by
  let μ := normalChainSphereVolume n
  let : IsOpenPosMeasure μ := normal_chain_sphereVolume_open_pos n
  let : PreconnectedSpace S := ⟨Separation.round_preconnected n⟩
  have hW' : Continuous (fun y:S=>W y.val) := hW.comp continuous_subtypeVal
  have hAE : (fun y:S=>W y.val)=ᵐ[μ] (fun y:S=>normalChainFullValue p d y.val) := by
    rw [← normal_chain_sphereVolume_map n] at hRep
    exact ae_eq_comp measurable_subtypeVal.aemeasurable hRep
  have hf := normal_chain_sphereValue_subtype_memLp p d
  have hWF : MemLp (fun y:S=>W y.val) 2 μ := hf.ae_eq hAE.symm
  have hInt : Integrable (fun y:S=>(W y.val)^2) η :=
    (hW'.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply normal_chain_zero_energy_constant μ η _ hW' hInt hZero
  intro x r hr hr₁ hZ
  let f : S→ℝ := fun y=>normalChainFullValue p d y.val
  let A := normalChainMean μ f x r
  have h := normal_chain_sphere_full_oscillation p d η hη x hr hr₁
  change Poincare.errorSq μ (ball x r) f A≤_ at h
  rw [measureReal_def,hZ,ENNReal.toReal_zero,mul_zero] at h
  let ν := μ.restrict (ball x r)
  have hE : ∀ᵐ y ∂ν,(W y.val-A)^2=(f y-A)^2 :=
    (hAE.filter_mono (ae_mono Measure.restrict_le_self)).mono fun y hy=>by change W y.val=normalChainFullValue p d y.val at hy;dsimp [f];rw [hy]
  have hEq : (∫ y in ball x r,(W y.val-A)^2 ∂μ)=Poincare.errorSq μ (ball x r) f A :=
    integral_congr_ae hE
  exact ⟨A,((hWF.sub (memLp_const A)).integrable_sq).restrict,
    le_antisymm (hEq.trans_le h) (integral_nonneg fun _=>sq_nonneg _)⟩

end YauGap.Spectral
