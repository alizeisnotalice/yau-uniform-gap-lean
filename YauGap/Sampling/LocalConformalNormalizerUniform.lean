module

public import YauGap.Sampling.LocalConformalSphereMass

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic
open MeasureTheory Set Metric
open scoped ENNReal

theorem localConformalNormalizer_upper (n : ℕ) (hn : 2≤n) :
    ∃ B : ℝ,0<B∧∀ p : E (n+2),localConformalNormalizer n p≤B := by
  let ν:=sphereVolume n
  let : IsFiniteMeasure ν:=finite_sphereVolume n
  obtain ⟨C,hC,hGrowth⟩:=localConformal_sphere_growth n
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  obtain ⟨D,hD,hBound⟩:=localConformalGreen_lintegral_bound n (n+1) hn
    (by push_cast;linarith) ν (by norm_num : 0<(1/8:ℝ)) hC.le
    (by simpa only [show 2*(1/8:ℝ)=1/4 by norm_num] using hGrowth)
  have hA : 0<localConformalMass n := by
    unfold localConformalMass localConformalExponent
    exact mul_pos (by linarith) (by linarith)
  refine ⟨1+localConformalMass n*D.toReal,by positivity,?_⟩
  intro p
  have hI := localConformal_sphere_integrable n hn p
  have hNonneg : 0≤ᵐ[ν] localConformalGreen n p := ae_of_all _ fun y=>Real.rpow_nonneg dist_nonneg _
  have h := ENNReal.toReal_mono hD (hBound p)
  rw [←ofReal_integral_eq_lintegral_ofReal hI hNonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hNonneg)] at h
  unfold localConformalNormalizer
  exact (mul_le_mul_of_nonneg_left h hA.le).trans (by linarith)

end YauGap.Sampling
