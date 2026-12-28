module

public import YauGap.Spectral.NormalChainStrongWeak
public import YauGap.Spectral.NormalChainMeanLimit

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ}

noncomputable def normalChainFullValue (p : sphereMeanZeroSpace n) (d : ℝ) :
    Lp ℝ 2 (sideMeasure (unitSphere n)) := by
  let : IsFiniteMeasure (sideMeasure (unitSphere n)) := finite_sideMeasure _
  exact sphereValueL2 n p.val + Lp.const 2 (sideMeasure (unitSphere n)) d

theorem normal_chain_full_value_ae (p : sphereMeanZeroSpace n) (d : ℝ) :
    (normalChainFullValue p d : E (n+2) → ℝ) =ᵐ[sphereVolume n]
      fun x => sphereValueL2 n p.val x+d := by
  let : IsFiniteMeasure (sideMeasure (unitSphere n)) := finite_sideMeasure _
  have h₁ := (Lp.coeFn_add (sphereValueL2 n p.val) (Lp.const 2 (sideMeasure (unitSphere n)) d)).filter_mono
    (ae_mono (le_of_eq (sideMeasure_unitSphere n).symm))
  have h₂ := (Lp.coeFn_const 2 (sideMeasure (unitSphere n)) d).filter_mono
    (ae_mono (le_of_eq (sideMeasure_unitSphere n).symm))
  filter_upwards [h₁,h₂] with x hx hy
  change (sphereValueL2 n p.val+Lp.const 2 (sideMeasure (unitSphere n)) d) x=_
  rw [hx,Pi.add_apply,hy]; rfl

theorem normal_chain_physical_full_value_ae
    {M : Set (E (n+2))} {c : Separation.Round n→Bool} {hM : Hypersurface M}
    {hc : Separation.GlobalSides (Separation.wall M) c}
    {r : ℝ} {g q : testSpace hM} (P : NormalChainPhysicalPair hM hc r g q) :
    (normalChainFullValue (normalChainBulkJet hM r q) P.d : E (n+2)→ℝ) =ᵐ[sphereVolume n] P.v := by
  filter_upwards [normal_chain_full_value_ae (normalChainBulkJet hM r q) P.d,P.wRep] with y hy hz
  rw [hy,hz,P.vEq]

theorem normal_chain_full_value_tendsto (p : ℕ → sphereMeanZeroSpace n) (P : sphereMeanZeroSpace n)
    (d : ℕ→ℝ) (D : ℝ)
    (hp : Tendsto (fun i=>sphereValueL2 n (p i).val) atTop (𝓝 (sphereValueL2 n P.val)))
    (hd : Tendsto d atTop (𝓝 D)) :
    Tendsto (fun i=>normalChainFullValue (p i) (d i)) atTop (𝓝 (normalChainFullValue P D)) := by
  let : IsFiniteMeasure (sideMeasure (unitSphere n)) := finite_sideMeasure _
  let L : ℝ →L[ℝ] Lp ℝ 2 (sideMeasure (unitSphere n)) := Lp.constL 2 (sideMeasure (unitSphere n)) ℝ
  have hL := (L.continuous.tendsto D).comp hd
  exact hp.add hL

theorem normal_chain_full_value_energy (p : sphereMeanZeroSpace n) (d : ℝ) :
    (∫ y,(normalChainFullValue p d y)^2 ∂sphereVolume n) = ‖normalChainFullValue p d‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  calc
    _ = ∫ y,(normalChainFullValue p d y)^2 ∂sideMeasure (unitSphere n) :=
      congrArg (fun μ=>∫ y,(normalChainFullValue p d y)^2 ∂μ) (sideMeasure_unitSphere n).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun y=>by
      change (normalChainFullValue p d y)^2=⟪normalChainFullValue p d y,normalChainFullValue p d y⟫_ℝ
      rw [RCLike.inner_apply',conj_trivial,pow_two])

/-- Uniform real bound on the genuine volume offsets, for bounded
centered Sobolev jets. This is the original moving area centering step. -/
theorem normal_chain_offset_uniform (n : ℕ) (hn : 0<n) (K : ℝ) (hK : 0≤K) :
    ∃ R : ℝ, 0≤R ∧ ∀ {M : Set (E (n+2))} (hM : Hypersurface M)
      (r : ℝ) (g : testSpace hM) (p : sphereMeanZeroSpace n)
      (a v w : E (n+2)→ℝ) (ha : Continuous a) (hv : Continuous v) (hw : Continuous w) (d : ℝ),
      (embed hM g).val=surfaceL2 hM a ha →
      (∀ x,v x=w x+d) →
      EqOn v (fun x=>(Real.sqrt r)⁻¹*a x) M →
      (sphereValueL2 n p.val : E (n+2)→ℝ)=ᵐ[sphereVolume n] w →
      ‖p‖≤K → |d|≤R := by
  obtain ⟨C,D,hC,hD,H⟩ := normal_chain_offset_interpolation n hn
  let A := ENNReal.ofReal ((‖sphereValueL2 n‖*K)^2)
  let B := ENNReal.ofReal ((K+1)^2)
  let L := C*A^(1-(3/4:ℝ))*(A+D*B)^(3/4:ℝ)
  have hL : L≠⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top⟩))
  refine ⟨Real.sqrt L.toReal,Real.sqrt_nonneg _,?_⟩
  intro M hM r g p a v w ha hv hw d hga hRel hTrace hRep hp
  have hA : ENNReal.ofReal (‖sphereValueL2 n p.val‖^2) ≤ A := by
    apply ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) _ 2)
    exact ((sphereValueL2 n).le_opNorm p.val).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  have hB : ENNReal.ofReal ((‖p‖+1)^2)≤B :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have h := H hM r g p a v w ha hv hw d hga hRel hTrace hRep
  have hBound : ENNReal.ofReal (d^2)≤L := by
    refine h.trans ?_
    exact mul_le_mul' (mul_le_mul_right (ENNReal.rpow_le_rpow hA (by norm_num)) C)
      (ENNReal.rpow_le_rpow (add_le_add hA (mul_le_mul_right hB D)) (by norm_num))
  have hd := ENNReal.toReal_mono hL hBound
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hd
  apply Real.le_sqrt_of_sq_le
  rwa [sq_abs]

end YauGap.Spectral
