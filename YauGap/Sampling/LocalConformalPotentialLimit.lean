module

public import YauGap.Sampling.LocalSphereConformalFundamental
public import YauGap.Sampling.LocalAbsorptionMeanDefect
public import YauGap.Sampling.LocalRieszPower
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace YauGap.Sampling
set_option maxHeartbeats 1000000

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ}

noncomputable def localConformalGreen (n : ℕ) (p y : E (n+2)) : ℝ :=
  (dist y p)^(-((n:ℝ)-1))

theorem localConformalGreen_eq_chord (n : ℕ) (p y : E (n+2)) (hp : ‖p‖=1)
    (hy : ‖y‖=1) (hne : y≠p) :
    localConformalGreen n p y=(localChordCoordinate p y)^(-localConformalExponent n) := by
  rw [localChordCoordinate_eq p y hp hy,volumeSquaredChord,←dist_eq_norm]
  unfold localConformalGreen localConformalExponent
  rw [←Real.rpow_natCast _ 2,←Real.rpow_mul dist_nonneg]
  congr 1
  push_cast
  ring

theorem measurable_localConformalGreen (n : ℕ) (p : E (n+2)) :
    Measurable (localConformalGreen n p) := by
  have hC : ContinuousOn (localConformalGreen n p) ({p}ᶜ : Set (E (n+2))) := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    have hD : ContinuousAt (fun z : E (n+2)=>dist z p) y :=
      continuousAt_id.dist continuousAt_const
    have hR : ContinuousAt (fun t:ℝ=>t^(-((n:ℝ)-1))) (dist y p) :=
      Real.continuousAt_rpow_const (dist y p) _ (Or.inl (dist_ne_zero.mpr (show y≠p from hy)))
    change ContinuousAt ((fun t:ℝ=>t^(-((n:ℝ)-1))) ∘ (fun z:E (n+2)=>dist z p)) y
    exact hR.comp (f:=fun z : E (n+2)=>dist z p) (x:=y) hD
  exact hC.measurable_of_countable_compl (by simp)

theorem localConformalGreen_truncated_bound (n : ℕ) (hn : 2≤n) (p : E (n+2))
    {R : ℝ} (hR : 0<R) (y : E (n+2)) :
    ENNReal.ofReal (localConformalGreen n p y)≤
      localInversePower ((n:ℝ)-1) R p y+ENNReal.ofReal (R^(-((n:ℝ)-1))) := by
  have hnn : (2:ℝ)≤n := by exact_mod_cast hn
  by_cases hDist : dist y p < R
  · by_cases hp : y=p
    · subst y
      rw [localConformalGreen,dist_self,Real.zero_rpow (show -((n:ℝ)-1)≠0 by linarith),ENNReal.ofReal_zero]
      exact bot_le
    · have hPos : 0<dist y p := dist_pos.mpr hp
      unfold localConformalGreen localInversePower
      rw [indicator_of_mem (show (p,y)∈{z:E (n+2)×E (n+2)|0<dist z.2 z.1∧dist z.2 z.1<2*R} from ⟨hPos,by linarith⟩)]
      exact le_self_add
  · have h' := Real.rpow_le_rpow_of_nonpos hR (le_of_not_gt hDist) (show -((n:ℝ)-1)≤0 by linarith)
    exact (ENNReal.ofReal_le_ofReal h').trans le_add_self

theorem local_lintegral_le_row_const {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F K : X→ℝ≥0∞) (e B : ℝ≥0∞)
    (hPoint : ∀ y,F y≤K y+e) (hRow : (∫⁻ y,K y ∂μ)≤B) :
    (∫⁻ y,F y ∂μ)≤B+e*μ univ := by
  calc
    _≤∫⁻ y,K y+e ∂μ := lintegral_mono hPoint
    _=(∫⁻ y,K y ∂μ)+e*μ univ := by simp_rw [add_comm (K _) e];rw [lintegral_add_left measurable_const,lintegral_const,add_comm]
    _≤_ := add_le_add hRow le_rfl

theorem localConformalGreen_lintegral_of_row (n : ℕ) (hn : 2≤n)
    (μ : Measure (E (n+2))) [IsFiniteMeasure μ] (p : E (n+2))
    {R : ℝ} (hR : 0<R) (B : ℝ≥0∞)
    (hRow : (∫⁻ y,localInversePower ((n:ℝ)-1) R p y ∂μ)≤B) :
    (∫⁻ y,ENNReal.ofReal (localConformalGreen n p y) ∂μ)≤
      B+ENNReal.ofReal (R^(-((n:ℝ)-1)))*μ univ := by
  let a : ℝ := (n:ℝ)-1
  let e : ℝ≥0∞ := ENNReal.ofReal (R^(-a))
  let K : E (n+2)→ℝ≥0∞ := localInversePower a R p
  let F : E (n+2)→ℝ≥0∞ := fun y=>ENNReal.ofReal (localConformalGreen n p y)
  have hPoint : ∀ y,F y≤K y+e := localConformalGreen_truncated_bound n hn p hR
  have hRowK : (∫⁻ y,K y ∂μ)≤B := hRow
  have h := local_lintegral_le_row_const μ F K e B hPoint hRowK
  change (∫⁻ y,F y ∂μ)≤B+e*μ univ
  exact h


theorem localConformalGreen_lintegral_bound (n m : ℕ) (hn : 2≤n) (hm : (n:ℝ)-1<m)
    (μ : Measure (E (n+2))) [IsFiniteMeasure μ]
    {R C : ℝ} (hR : 0<R) (hC : 0≤C)
    (hGrowth : ∀ x (s : ℝ),0<s→s≤2*R→μ (ball x s)≤ENNReal.ofReal (C*s^m)) :
    ∃ D : ℝ≥0∞,D≠⊤∧∀ p : E (n+2),(∫⁻ y,ENNReal.ofReal (localConformalGreen n p y) ∂μ)≤D := by
  have hnn : (2:ℝ)≤n := by exact_mod_cast hn
  obtain ⟨B,hB,h⟩ := localInversePower_integral_uniform μ m
    (show 0≤(n:ℝ)-1 by linarith) hm hR hC hGrowth
  let e:=ENNReal.ofReal (R^(-((n:ℝ)-1)))
  let D:=B+e*μ univ
  have hD : D≠⊤ := ENNReal.add_ne_top.mpr ⟨hB,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
  exact ⟨D,hD,fun p=>localConformalGreen_lintegral_of_row n hn μ p hR B (h p)⟩

/-- Any positive-dimensional local polynomial growth stronger than the
kernel's order makes the genuine chord potential integrable at a fixed
pole. No global smoothness or density of the measure is assumed. -/
theorem localConformalGreen_integrable (n m : ℕ) (hn : 2≤n) (hm : (n:ℝ)-1<m)
    (μ : Measure (E (n+2))) [IsFiniteMeasure μ]
    (p : E (n+2)) {R C : ℝ} (hR : 0<R) (hC : 0≤C)
    (hGrowth : ∀ x (s : ℝ),0<s→s≤2*R→μ (ball x s)≤ENNReal.ofReal (C*s^m)) :
    Integrable (localConformalGreen n p) μ := by
  obtain ⟨D,hD,h⟩:=localConformalGreen_lintegral_bound n m hn hm μ hR hC hGrowth
  have hNonneg : 0≤ᵐ[μ] localConformalGreen n p :=
    ae_of_all _ (fun y=>Real.rpow_nonneg dist_nonneg _)
  refine ⟨(measurable_localConformalGreen n p).aestronglyMeasurable,?_⟩
  exact (hasFiniteIntegral_iff_ofReal hNonneg).2 ((h p).trans_lt hD.lt_top)

noncomputable def localConformalRegularScale (j : ℕ) : ℝ := ((j:ℝ)+1)⁻¹

theorem localConformalRegularScale_pos (j : ℕ) : 0<localConformalRegularScale j := by
  unfold localConformalRegularScale;positivity

theorem localConformalRegularScale_tendsto :
    Tendsto localConformalRegularScale atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)

/-- Actual continuous weighted source potentials converge from the
globally smooth conformal regularizations to the singular chord
kernel. Both measures use their literal values at every support point. -/
theorem localConformalPotential_tendsto_bounded (n : ℕ) (hn : 2≤n)
    (μ : Measure (E (n+2))) [IsFiniteMeasure μ]
    (p : E (n+2)) (hp : ‖p‖=1) (hμ : ∀ᵐ y ∂μ,y∈unitSphere n)
    (hAtom : μ {p}=0) (hI : Integrable (localConformalGreen n p) μ)
    (f : E (n+2)→ℝ) (hfMeas : AEStronglyMeasurable f μ)
    (C : ℝ) (hC : ∀ y∈unitSphere n,‖f y‖≤C) :
    Tendsto (fun j=>∫ y,localConformalRegularGreen n (localConformalRegularScale j) p y*f y ∂μ) atTop
      (𝓝 (∫ y,localConformalGreen n p y*f y ∂μ)) := by
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hNonzero : ∀ᵐ y ∂μ,y≠p := by rw [ae_iff];simpa using hAtom
  refine tendsto_integral_of_dominated_convergence (fun y=>C*localConformalGreen n p y)
    (fun j=>((localConformalRegularGreen_contDiff n (localConformalRegularScale_pos j) p).continuous.aestronglyMeasurable).mul hfMeas)
    (hI.const_mul C) ?_ ?_
  · intro j
    filter_upwards [hμ,hNonzero] with y hy hne
    have hq : 0<localChordCoordinate p y := by
      rw [localChordCoordinate_eq p y hp hy,volumeSquaredChord,←dist_eq_norm]
      exact sq_pos_of_pos (dist_pos.mpr hne)
    have hε := localConformalRegularScale_pos j
    have hG := (localConformalRegularProfile_derivs n hε hq.le).1
    unfold localConformalRegularGreen
    rw [hG,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    rw [localConformalGreen_eq_chord n p y hp hy hne]
    have h' := Real.rpow_le_rpow_of_nonpos hq (by linarith : localChordCoordinate p y≤localChordCoordinate p y+localConformalRegularScale j)
      (show -localConformalExponent n≤0 by unfold localConformalExponent;linarith)
    exact (mul_le_mul h' (hC y hy) (norm_nonneg _) (Real.rpow_nonneg hq.le _)).trans_eq (mul_comm _ _)
  · filter_upwards [hμ,hNonzero] with y hy hne
    have hq : 0<localChordCoordinate p y := by
      rw [localChordCoordinate_eq p y hp hy,volumeSquaredChord,←dist_eq_norm]
      exact sq_pos_of_pos (dist_pos.mpr hne)
    have h' : Tendsto (fun j=>localChordCoordinate p y+localConformalRegularScale j) atTop
        (𝓝 (localChordCoordinate p y)) := by
      simpa only [add_zero] using tendsto_const_nhds.add localConformalRegularScale_tendsto
    have hR := ((Real.continuousAt_rpow_const (localChordCoordinate p y) (-localConformalExponent n) (Or.inl hq.ne')).tendsto.comp h').mul_const (f y)
    rw [localConformalGreen_eq_chord n p y hp hy hne]
    refine hR.congr (fun j=>?_ )
    exact congrArg (fun t=>t*f y) ((localConformalRegularProfile_derivs n (localConformalRegularScale_pos j) hq.le).1).symm


theorem localConformalPotential_tendsto (n : ℕ) (hn : 2≤n)
    (μ : Measure (E (n+2))) [IsFiniteMeasure μ]
    (p : E (n+2)) (hp : ‖p‖=1) (hμ : ∀ᵐ y ∂μ,y∈unitSphere n)
    (hAtom : μ {p}=0) (hI : Integrable (localConformalGreen n p) μ)
    (f : E (n+2)→ℝ) (hf : ContinuousOn f (unitSphere n)) :
    Tendsto (fun j=>∫ y,localConformalRegularGreen n (localConformalRegularScale j) p y*f y ∂μ) atTop
      (𝓝 (∫ y,localConformalGreen n p y*f y ∂μ)) := by
  obtain ⟨C,hC⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hf
  exact localConformalPotential_tendsto_bounded n hn μ p hp hμ hAtom hI f
    (local_integrable_continuousOn_sphere μ hμ f hf).1 C hC

end YauGap.Sampling
