module

public import YauGap.Frequency.Band
public import YauGap.Sampling.VolumeWeightedMinimal
public import YauGap.Rotation.ProjectorVariance

/-! # Uniform growth for the actual low-band squared density

Instead of an infinite derivative envelope, invert the time-one heat
on the finite spectral band, and apply the actual symmetric Markov
transition and its sharp ball bound.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Metric ProbabilityTheory
open scoped ContDiff Topology ENNReal InnerProductSpace NNReal ProbabilityTheory

namespace YauGap.Frequency

open YauGap.Normal Resolvent Intrinsic Sampling Rotation

variable {n : ℕ} {M : Set (E (n+2))}

/-- Invert time-one heat on the exact finite low band and retain a
smooth representative whose squared L² norm is uniformly bounded. -/
theorem lowBand_heat_inverse (hM : Hypersurface M) (hn : 0<n)
    {u : E (n+2)→ℝ} (hu : ContDiff ℝ ∞ u) {B : ℝ}
    (hcut : ∀ i,i∉bandIndices hM B→graphCoefficient hM (smoothGraphVector hM u hu) i=0) :
    ∃ v : E (n+2)→ℝ,∃ hv : ContDiff ℝ ∞ v,
      volumeSurfaceSpectralHeat hM 1 (surfaceL2 hM v hv.continuous)=surfaceL2 hM u hu.continuous ∧
      ‖surfaceL2 hM v hv.continuous‖≤Real.exp B*‖surfaceL2 hM u hu.continuous‖ := by
  classical
  let S:=bandIndices hM B
  let w:=smoothGraphVector hM u hu
  let U:=surfaceL2 hM u hu.continuous
  let d (i:SpectralIndex hM):=Real.exp (eigenvalue i)*graphCoefficient hM w i
  let v:=synthesize hM hn S d
  have hv:=synthesize_smooth hM hn S d
  let V:=surfaceL2 hM v hv.continuous
  let e:=fullSpectralBasis hM
  have hU (i:SpectralIndex hM) : e.repr U i=graphCoefficient hM w i := by
    rw [HilbertBasis.repr_apply_apply]
    rfl
  have hV (i:SpectralIndex hM) : e.repr V i=if i∈S then d i else 0 := by
    rw [HilbertBasis.repr_apply_apply]
    exact coefficient_synthesize hM hn S d i
  refine ⟨v,hv,?_,?_⟩
  · apply e.repr.injective
    apply lp.ext
    funext i
    change e.repr (volumeSurfaceSpectralHeat hM 1 V) i=e.repr U i
    rw [show e.repr (volumeSurfaceSpectralHeat hM 1 V) i=
      Real.exp (-(eigenvalue i))*e.repr V i by
        simp [e,volumeSurfaceSpectralHeat_repr,eigenvalue],hV,hU]
    by_cases hi:i∈S
    · rw [if_pos hi]
      dsimp [d]
      rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
    · rw [if_neg hi,mul_zero,hcut i hi]
  · rw [←e.repr.norm_map V,←e.repr.norm_map U,←abs_of_pos (Real.exp_pos B),←Real.norm_eq_abs (Real.exp B),←norm_smul]
    refine lp.norm_mono (by norm_num) fun i=>?_
    change ‖e.repr V i‖≤‖((Real.exp B) • e.repr U) i‖
    rw [hV,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hU]
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos B)]
    split
    · rename_i hi
      rw [show d i=Real.exp (eigenvalue i)*graphCoefficient hM w i from rfl,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((mem_bandIndices hM B i).mp hi).2) (abs_nonneg _)
    · rw [abs_zero]; exact mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)

/-- The actual heat square is dominated by heat of the square, for the
same trace class, via the true stationary Markov law and variance. -/
theorem spectralHeat_square_le (hM : Hypersurface M) (t : ℝ≥0)
    {v : E (n+2)→ℝ} (hv : ContDiff ℝ ∞ v) :
    let V:=surfaceL2 hM v hv.continuous
    let VV:=surfaceL2 hM (fun y=>v y^2) (hv.continuous.pow 2)
    ∀ᵐ x∂surfaceMeasure M,(volumeSurfaceSpectralHeat hM t V x)^2≤volumeSurfaceSpectralHeat hM t VV x := by
  let V:=surfaceL2 hM v hv.continuous
  let VV:=surfaceL2 hM (fun y=>v y^2) (hv.continuous.pow 2)
  obtain ⟨κ,hMark,hStat,hRep⟩:=exists_volumeSurfaceSpectralHeat_kernel hM t
  let : IsMarkovKernel κ:=hMark
  have hV := hRep.ambient_test hStat V v (surfaceL2_ae hM v hv.continuous).symm
  have hVV := hRep.ambient_test hStat VV (fun y=>v y^2)
    (surfaceL2_ae hM (fun y=>v y^2) (hv.continuous.pow 2)).symm
  have hv₁ : Integrable v (surfaceMeasure M) := surface_integrable_of_continuousOn hM hv.continuous.continuousOn
  have hv₂ : Integrable (fun y=>v y^2) (surfaceMeasure M) :=
    surface_integrable_of_continuousOn hM (hv.continuous.pow 2).continuousOn
  rw [←hStat] at hv₁ hv₂
  have h₁ := ((Measure.integrable_comp_iff hv₁.1).mp hv₁).1
  have h₂ := ((Measure.integrable_comp_iff hv₂.1).mp hv₂).1
  change ∀ᵐ x∂surfaceMeasure M,(volumeSurfaceSpectralHeat hM t V x)^2≤volumeSurfaceSpectralHeat hM t VV x
  filter_upwards [hV,hVV,h₁,h₂] with x hx hx' hi hi₂
  rw [←hx,←hx']
  let z:=∫ y,v y∂κ x
  have hi₂' : Integrable (fun y=>‖v y‖^2) (κ x) := by
    simpa only [Real.norm_eq_abs,sq_abs] using hi₂
  have h := integral_sq_dist_center hi hi₂' z
  have h0 : 0≤∫ y,‖v y-z‖^2∂κ x:=integral_nonneg (fun _=>sq_nonneg _)
  rw [h,Real.inner_apply,Real.norm_eq_abs,sq_abs,show (κ x).real univ=1 by simp [measureReal_def]] at h0
  simp only [Real.norm_eq_abs,sq_abs,one_mul] at h0
  change 0≤(∫ y,v y^2∂κ x)-2*(z*z)+z^2 at h0
  change z^2≤_
  nlinarith

/-- Weighted ball growth in actual area probability, valid uniformly
over every actual selected hypersurface. No global area bound assumed. -/
theorem lowBand_square_growth (hM : Hypersurface M) (hn : 0<n)
    {u : E (n+2)→ℝ} (hu : ContDiff ℝ ∞ u)
    (hcut : ∀ i,i∉bandIndices hM (3*(n:ℝ)/4)→
      graphCoefficient hM (smoothGraphVector hM u hu) i=0)
    (p : E (n+2)) (hp : ‖p‖=1) {ρ : ℝ} (hρ : 0<ρ) :
    (∫ x in ball p ρ,u x^2∂areaProbability M)≤
      Real.exp (1/4+(n:ℝ)^2/2+3*(n:ℝ)/2)*ρ^n*
      (∫ x,u x^2∂areaProbability M) := by
  obtain ⟨v,hv,hHeat,hNorm⟩:=lowBand_heat_inverse hM hn hu hcut
  obtain ⟨χ,hχ,hχB⟩ := volumeSurfaceSpectralHeat_ball_upper hM hn p hp hρ
    (r:=1) (by norm_num) (by norm_num)
  let P:=volumeSurfaceSpectralHeat hM 1
  let U:=surfaceL2 hM u hu.continuous
  let V:=surfaceL2 hM v hv.continuous
  let VV:=surfaceL2 hM (fun y=>v y^2) (hv.continuous.pow 2)
  let C:=Real.exp (1/4+(n:ℝ)^2/2)*ρ^n
  have hC : 0≤C:=by dsimp [C];positivity
  have hχB' : ∀ᵐ x∂surfaceMeasure M,P χ x≤C := by
    simpa [P,C] using hχB
  have hSq : ∀ᵐ x∂surfaceMeasure M,u x^2≤P VV x := by
    have h:=spectralHeat_square_le hM 1 hv
    change ∀ᵐ x∂surfaceMeasure M,(P V x)^2≤P VV x at h
    rw [show P V=U from hHeat] at h
    filter_upwards [h,surfaceL2_ae hM u hu.continuous] with x hx he
    change U x=u x at he
    rwa [he] at hx
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hI : (∫ x in ball p ρ,u x^2∂surfaceMeasure M)≤⟪χ,P VV⟫_ℝ := by
    rw [L2.inner_def,←integral_indicator measurableSet_ball]
    apply integral_mono_ae
    · exact (surface_integrable_of_continuousOn hM (hu.continuous.pow 2).continuousOn).indicator measurableSet_ball
    · exact L2.integrable_inner (𝕜:=ℝ) χ (P VV)
    filter_upwards [hχ,hSq] with x hx hy
    rw [Real.inner_apply,hx]
    by_cases hb:x∈ball p ρ
    · rw [indicator_of_mem hb,indicator_of_mem hb,one_mul]
      exact hy
    · rw [indicator_of_notMem hb,indicator_of_notMem hb,zero_mul]
  have hII : ⟪χ,P VV⟫_ℝ ≤ C*(∫ x,v x^2∂surfaceMeasure M) := by
    rw [←volumeSurfaceSpectralHeat_inner hM 1 χ VV,L2.inner_def,←integral_const_mul]
    apply integral_mono_ae
    · exact L2.integrable_inner (𝕜:=ℝ) (P χ) VV
    · exact (surface_integrable_of_continuousOn hM (hv.continuous.pow 2).continuousOn).const_mul C
    filter_upwards [hχB',surfaceL2_ae hM (fun y=>v y^2) (hv.continuous.pow 2)] with x hx he
    change VV x=v x^2 at he
    rw [Real.inner_apply,he]
    simpa only [mul_comm] using (mul_le_mul_of_nonneg_right hx (sq_nonneg (v x)))
  have hNormSq : (∫ x,v x^2∂surfaceMeasure M)≤
      (Real.exp (3*(n:ℝ)/4))^2*(∫ x,u x^2∂surfaceMeasure M) := by
    change surfaceMass M v≤(Real.exp (3*(n:ℝ)/4))^2*surfaceMass M u
    rw [←surfaceL2_norm_sq hM hv.continuous,←surfaceL2_norm_sq hM hu.continuous,←mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hNorm
  have hResult := hI.trans (hII.trans (mul_le_mul_of_nonneg_left hNormSq hC))
  unfold areaProbability
  rw [Measure.restrict_smul,integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (area_pos hM).le),smul_eq_mul,smul_eq_mul]
  calc
    _≤(area M)⁻¹*(C*((Real.exp (3*(n:ℝ)/4))^2*(∫ x,u x^2∂surfaceMeasure M))) :=
      mul_le_mul_of_nonneg_left hResult (inv_nonneg.mpr (area_pos hM).le)
    _=_:=by
      have hExp : Real.exp (1/4+(n:ℝ)^2/2+3*(n:ℝ)/2)=
          Real.exp (1/4+(n:ℝ)^2/2)*(Real.exp (3*(n:ℝ)/4))^2 := by
        rw [show (1/4+(n:ℝ)^2/2+3*(n:ℝ)/2)=
          (1/4+(n:ℝ)^2/2)+(3*(n:ℝ)/4+3*(n:ℝ)/4) by ring,
          Real.exp_add (1/4+(n:ℝ)^2/2),Real.exp_add (3*(n:ℝ)/4),pow_two] <;> ring
      dsimp only [C]
      rw [hExp]
      ring

end YauGap.Frequency
