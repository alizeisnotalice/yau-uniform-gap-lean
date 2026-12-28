module

public import YauGap.Sampling.LocalConformalPotentialLimit

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ}

noncomputable def localConformalRegularDifference (n : ℕ) (ε A : ℝ) (p w y : E (n+2)) : ℝ :=
  localConformalRegularGreen n ε p y-A*localConformalRegularGreen n ε w y

noncomputable def localConformalDifference (n : ℕ) (A : ℝ) (p w y : E (n+2)) : ℝ :=
  localConformalGreen n p y-A*localConformalGreen n w y

theorem localConformalRegularDifference_contDiff (n : ℕ) {ε : ℝ} (hε : 0<ε)
    (A : ℝ) (p w : E (n+2)) : ContDiff ℝ ∞ (localConformalRegularDifference n ε A p w) :=
  (localConformalRegularGreen_contDiff n hε p).sub
    (contDiff_const.mul (localConformalRegularGreen_contDiff n hε w))

theorem localConformalRegularGreen_mul_bounded_integrable (n : ℕ) {ε : ℝ} (hε : 0<ε)
    (μ : Measure (E (n+2))) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ,y∈unitSphere n)
    (p : E (n+2)) (f : E (n+2)→ℝ) (hf : AEStronglyMeasurable f μ)
    (C : ℝ) (hC : ∀ y∈unitSphere n,‖f y‖≤C) :
    Integrable (fun y=>localConformalRegularGreen n ε p y*f y) μ := by
  have hG := local_integrable_continuousOn_sphere μ hμ _ (localConformalRegularGreen_contDiff n hε p).continuous.continuousOn
  exact hG.mul_bdd hf (hμ.mono hC)

theorem localConformalGreen_mul_bounded_integrable (n : ℕ)
    (μ : Measure (E (n+2))) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ,y∈unitSphere n)
    (p : E (n+2)) (hG : Integrable (localConformalGreen n p) μ)
    (f : E (n+2)→ℝ) (hf : AEStronglyMeasurable f μ)
    (C : ℝ) (hC : ∀ y∈unitSphere n,‖f y‖≤C) :
    Integrable (fun y=>localConformalGreen n p y*f y) μ :=
  hG.mul_bdd hf (hμ.mono hC)

theorem localConformalDifference_tendsto (n : ℕ) (hn : 2≤n)
    (μ : Measure (E (n+2))) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ,y∈unitSphere n)
    (p w : E (n+2)) (hp : ‖p‖=1) (hw : ‖w‖=1) (hAtomP : μ {p}=0) (hAtomW : μ {w}=0)
    (hIP : Integrable (localConformalGreen n p) μ) (hIW : Integrable (localConformalGreen n w) μ)
    (A : ℝ) (f : E (n+2)→ℝ) (hf : AEStronglyMeasurable f μ)
    (C : ℝ) (hC : ∀ y∈unitSphere n,‖f y‖≤C) :
    Tendsto (fun j=>∫ y,localConformalRegularDifference n (localConformalRegularScale j) A p w y*f y ∂μ)
      atTop (𝓝 (∫ y,localConformalDifference n A p w y*f y ∂μ)) := by
  have hP := localConformalPotential_tendsto_bounded n hn μ p hp hμ hAtomP hIP f hf C hC
  have hW := localConformalPotential_tendsto_bounded n hn μ w hw hμ hAtomW hIW f hf C hC
  have hEq (j : ℕ) :
      (∫ y,localConformalRegularGreen n (localConformalRegularScale j) p y*f y ∂μ)-
        A*(∫ y,localConformalRegularGreen n (localConformalRegularScale j) w y*f y ∂μ)=
      ∫ y,localConformalRegularDifference n (localConformalRegularScale j) A p w y*f y ∂μ := by
    have hε:=localConformalRegularScale_pos j
    have hP' := localConformalRegularGreen_mul_bounded_integrable n hε μ hμ p f hf C hC
    have hW' := localConformalRegularGreen_mul_bounded_integrable n hε μ hμ w f hf C hC
    rw [←integral_const_mul,←integral_sub hP' (hW'.const_mul A)]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by unfold localConformalRegularDifference;ring
  have hEqL :
      (∫ y,localConformalGreen n p y*f y ∂μ)-A*(∫ y,localConformalGreen n w y*f y ∂μ)=
        ∫ y,localConformalDifference n A p w y*f y ∂μ := by
    have hP' := localConformalGreen_mul_bounded_integrable n μ hμ p hIP f hf C hC
    have hW' := localConformalGreen_mul_bounded_integrable n μ hμ w hIW f hf C hC
    rw [←integral_const_mul,←integral_sub hP' (hW'.const_mul A)]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by unfold localConformalDifference;ring
  rw [←hEqL]
  exact (hP.sub (hW.const_mul A)).congr hEq

end YauGap.Sampling
