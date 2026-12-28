module

public import YauGap.Frequency.PhysicalTailTransfer
public import YauGap.Frequency.PhysicalHodgeIntegral
public import YauGap.Limit.LowRegionZ
public import YauGap.Spectral.NormalChainContinuousValue

/-! # Actual masked branch volume decay, using the weak maximum principle -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ENNReal InnerProductSpace

namespace YauGap.Frequency

open YauGap.Normal Resolvent Intrinsic Normalization Hodge Geometry Harmonic Limit Separation Spectral

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n→Bool}

theorem fullR_abs_bound (hM : Hypersurface M) {t : ℝ} (ht : 0<t)
    {x : ScalarL2 M} {C : ℝ} (hC : 0≤C)
    (hx : ∀ᵐ q∂surfaceMeasure M,|x q|≤C) :
    ∀ᵐ q∂surfaceMeasure M,|fullR hM t x q|≤2*C := by
  have he : fullR hM t x=x-fullP hM t x:=eq_sub_of_add_eq (by simpa only [add_comm] using full_split hM t x)
  rw [he]
  filter_upwards [hx,fullP_abs_bound hM ht hC hx,Lp.coeFn_sub x (fullP hM t x)] with q h₁ h₂ hq
  rw [hq,Pi.sub_apply]
  linarith [abs_sub (x q) (fullP hM t x q)]

theorem fullP_iterate_abs_bound (hM : Hypersurface M) {t : ℝ} (ht : 0<t)
    (k : ℕ) {x : ScalarL2 M} {C : ℝ} (hC : 0≤C)
    (hx : ∀ᵐ q∂surfaceMeasure M,|x q|≤C) :
    ∀ᵐ q∂surfaceMeasure M,|(fullP hM t)^[k] x q|≤C := by
  induction k with
  | zero=>exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fullP_abs_bound hM ht hC ih

theorem fullR_iterate_abs_bound (hM : Hypersurface M) {t : ℝ} (ht : 0<t)
    (k : ℕ) {x : ScalarL2 M} {C : ℝ} (hC : 0≤C)
    (hx : ∀ᵐ q∂surfaceMeasure M,|x q|≤C) :
    ∀ᵐ q∂surfaceMeasure M,|(fullR hM t)^[k] x q|≤(2:ℝ)^k*C := by
  induction k with
  | zero=>simpa using hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    filter_upwards [fullR_abs_bound hM ht (show 0≤(2:ℝ)^k*C by positivity) ih] with q hq
    rw [pow_succ]
    linarith

theorem physicalFilter_abs_bound (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) (p a b : ℕ) (u : SmoothPhysicalTrace n)
    {C : ℝ} (hC : 0≤C) (hu : ∀q∈M,|u.value q|≤C) :
    ∀q∈M,|(physicalFilter hM hn ht p a b u).value q|≤(4:ℝ)^p*(2:ℝ)^b*C := by
  let v := physicalFilter hM hn ht p a b u
  have hU : ∀ᵐ q∂surfaceMeasure M,|u.vec hM q|≤C := by
    filter_upwards [surfaceL2_ae hM u.value u.smooth.continuous,
      ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet] with q hq hM'
    change u.vec hM q=u.value q at hq
    rw [hq]
    exact hu q hM'
  have hR := fullR_iterate_abs_bound hM ht b hC hU
  have hP := fullP_iterate_abs_bound hM ht a (show 0≤(2:ℝ)^b*C by positivity) hR
  have hV : ∀ᵐ q∂surfaceMeasure M,|v.vec hM q|≤(4:ℝ)^p*(2:ℝ)^b*C := by
    rw [physicalFilter_vec]
    unfold physicalFilterVec
    filter_upwards [hP,Lp.coeFn_smul ((4:ℝ)^p) ((fullP hM t)^[a] ((fullR hM t)^[b] (u.vec hM)))] with q hq hS
    rw [hS,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(4:ℝ)^p)]
    exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq (by ring)
  have hV' : ∀ᵐ q∂surfaceMeasure M,|v.value q|≤(4:ℝ)^p*(2:ℝ)^b*C := by
    filter_upwards [hV,surfaceL2_ae hM v.value v.smooth.continuous] with q hq hq'
    change v.vec hM q=v.value q at hq'
    simpa only [hq'] using hq
  exact continuous_trace_le_of_ae hM v.smooth.continuous.abs continuous_const hV'

/-- The actual volume-centered jet of a chamber potential bounded by C on
the prescribed surface has a fixed-sphere L² bound proportional to C.
The scalar offset is controlled by the exact average functional. -/
theorem centered_chamber_value_norm_le (n : ℕ) :
    ∃ D : ℝ,0≤D ∧ ∀ {M:Set (E (n+2))} (hM:Hypersurface M)
      {c:Round n→Bool} (hc:GlobalSides (wall M) c)
      {a b:E (n+2)→ℝ} (ha:ContDiff ℝ ∞ a) (hb:ContDiff ℝ ∞ b)
      (A:ActualChamberExtension hM hc a ha)
      (hPair:IsNormalPair hM (surfaceL2 hM a ha.continuous) (surfaceL2 hM b hb.continuous))
      {C:ℝ},0≤C→(∀q∈M,|a q|≤C)→
      ‖sphereValueL2 n (spherePoissonJet hM (surfaceL2 hM b hb.continuous)).val‖≤D*C := by
  let ν:=sideMeasure (unitSphere n)
  let : IsFiniteMeasure ν:=finite_sideMeasure _
  let D₀ : ℝ := (measureUnivNNReal ν : ℝ)^((2:ℝ≥0∞).toReal)⁻¹
  let one := Lp.const 2 ν (1:ℝ)
  let D₁ := |((sphereVolume n).real univ)⁻¹| *‖one‖*D₀
  refine ⟨D₀*(1+D₁),by dsimp [D₀,D₁];positivity,?_⟩
  intro M hM c hc a b ha hb A hPair C hC haC
  let p:=gluedHarmonicSideJet hM hc a ha
  let d:=sphereJetAverage n p
  have hA : ∀ q∈unitSphere n,|A.value q|≤C := by
    intro q hq
    exact abs_le.mpr (A.range_of_trace_range (lo:=-C) (hi:=C)
      (fun y hy=>abs_le.mp (haC y hy)) q hq)
  have hPae : (sphereValueL2 n p : E (n+2)→ℝ)=ᵐ[ν] A.value := by
    rw [show ν=sphereVolume n from sideMeasure_unitSphere n]
    exact normal_chain_glued_value_ae hM hc A
  have hB : ‖sphereValueL2 n p‖≤D₀*C := by
    apply Lp.norm_le_of_ae_bound hC
    filter_upwards [hPae,(show ∀ᵐ q∂ν,q∈unitSphere n from by
      rw [show ν=sphereVolume n from sideMeasure_unitSphere n]
      exact ae_restrict_mem (isCompact_unitSphere n).measurableSet)] with q hq hs
    rw [hq,Real.norm_eq_abs]
    exact hA q hs
  have hD : |d|≤D₁*C := by
    change |((sphereVolume n).real univ)⁻¹ * ⟪one,sphereValueL2 n p⟫_ℝ|≤_
    rw [abs_mul]
    calc
      _≤|((sphereVolume n).real univ)⁻¹| *(‖one‖*‖sphereValueL2 n p‖):=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _≤|((sphereVolume n).real univ)⁻¹| *(‖one‖*(D₀*C)):=by gcongr
      _=_:=by dsimp [D₁];ring
  have hSae : (sphereValueL2 n (spherePoissonJet hM (surfaceL2 hM b hb.continuous)).val :
      E (n+2)→ℝ)=ᵐ[ν] (fun y=>A.value y-d) := by
    rw [show ν=sphereVolume n from sideMeasure_unitSphere n]
    exact normal_chain_centered_value_ae hM hc hb A hPair
  calc
    _≤D₀*(C+D₁*C):=by
      apply Lp.norm_le_of_ae_bound (by positivity)
      filter_upwards [hSae,(show ∀ᵐ q∂ν,q∈unitSphere n from by
        rw [show ν=sphereVolume n from sideMeasure_unitSphere n]
        exact ae_restrict_mem (isCompact_unitSphere n).measurableSet)] with y hy hs
      rw [hy,Real.norm_eq_abs]
      linarith [abs_sub (A.value y) d,hA y hs]
    _=_:=by ring

/-- In the masked case the actual adjacent harmonic extension has
vanishing centered scalar bulk norm after the simultaneous scaling. The
assumption is precisely the elementary masked supremum decay, not a
spectral bulk estimate. -/
theorem physicalFilter_maskedBulk_centered (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (u : ℕ→SmoothPhysicalTrace n) (κ σ : ℕ→ℝ)
    (hκ : ∀ i,0<κ i) (hσ : ∀ i,0<σ i) (p a b : ℕ)
    (C : ℕ→ℝ) (hC : ∀ i,0≤C i) (hValue : ∀ i q,q∈M i→|(u i).value q|≤C i)
    (hDecay : Tendsto (fun i=>σ i*(C i)^2) atTop (𝓝 0)) :
    let j i := physicalFilter (hM i) hn (div_pos (hσ i) (hκ i)) p a (b+1) (u i)
    Tendsto (fun i=>(κ i/Real.sqrt (σ i))*‖sphereValueL2 n
      (spherePoissonJet (hM i) ((j i).vec (hM i))).val‖) atTop (𝓝 0) := by
  let k i := physicalFilter (hM i) hn (div_pos (hσ i) (hκ i)) p (a+1) b (u i)
  let j i := physicalFilter (hM i) hn (div_pos (hσ i) (hκ i)) p a (b+1) (u i)
  obtain ⟨D,hD,hBound⟩:=centered_chamber_value_norm_le n
  have hI (i : ℕ) : ‖sphereValueL2 n (spherePoissonJet (hM i) ((κ i/σ i) • (j i).vec (hM i))).val‖≤
      D*((4:ℝ)^p*(2:ℝ)^b*C i) := by
    obtain ⟨c,hc⟩:=exists_global_sides (hM i) hn
    obtain ⟨A⟩:=exists_actualChamberExtension (hM i) hc (k i).smooth
    let g (q:E (n+2)) := (κ i/σ i)*(j i).value q
    have hg : ContDiff ℝ ∞ g := contDiff_const.mul (j i).smooth
    have hG : surfaceL2 (hM i) g hg.continuous=(κ i/σ i) • (j i).vec (hM i) :=
      surfaceL2_mul (hM i) (j i).smooth.continuous (κ i/σ i)
    have hPair : IsNormalPair (hM i) (surfaceL2 (hM i) (k i).value (k i).smooth.continuous)
        (surfaceL2 (hM i) g hg.continuous) := by
      rw [hG]
      exact physicalFilter_normalPair (hM i) hn (hκ i) (hσ i) p a b (u i)
    rw [←hG]
    exact hBound (hM i) hc (k i).smooth hg A hPair (mul_nonneg (by positivity) (hC i))
      (physicalFilter_abs_bound (hM i) hn (div_pos (hσ i) (hκ i)) p (a+1) b (u i) (hC i) (hValue i))
  let R := D*(4:ℝ)^p*(2:ℝ)^b
  let N i := ‖sphereValueL2 n (spherePoissonJet (hM i) ((j i).vec (hM i))).val‖
  have hN (i : ℕ) : (κ i/Real.sqrt (σ i))*N i≤R*Real.sqrt (σ i*(C i)^2) := by
    have h := mul_le_mul_of_nonneg_left (hI i) (Real.sqrt_nonneg (σ i))
    rw [map_smul] at h
    change Real.sqrt (σ i)*‖sphereValueL2 n ((κ i/σ i) • (spherePoissonJet (hM i) ((j i).vec (hM i))).val)‖≤_ at h
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (hκ i) (hσ i))] at h
    change Real.sqrt (σ i)*((κ i/σ i)*N i)≤_ at h
    have he : Real.sqrt (σ i)*((κ i/σ i)*N i)=(κ i/Real.sqrt (σ i))*N i := by
      field_simp [(hσ i).ne',(Real.sqrt_pos.mpr (hσ i)).ne']
      nlinarith only [congrArg (fun v:ℝ=>v*κ i*N i) (Real.sq_sqrt (hσ i).le)]
    rw [he] at h
    rw [Real.sqrt_mul (hσ i).le,Real.sqrt_sq (hC i)]
    exact h.trans_eq (by dsimp [R];ring)
  have hLim : Tendsto (fun i=>R*Real.sqrt (σ i*(C i)^2)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hDecay).const_mul R
    simpa only [Real.sqrt_zero,mul_zero,Function.comp_def] using h
  exact squeeze_zero (fun i=>mul_nonneg (div_nonneg (hκ i).le (Real.sqrt_nonneg _)) (norm_nonneg _)) hN hLim

/-- The literal masked powers of V5 imply the required squared supremum
decay: σ·2^(5L)→0 with L≥0 and |h|≤2^(2L). -/
theorem masked_sigma_bound_decay (σ L : ℕ→ℝ) (hσ : ∀ i,0≤σ i) (hL : ∀ i,0≤L i)
    (h : Tendsto (fun i=>σ i*(2:ℝ)^(5*L i)) atTop (𝓝 0)) :
    Tendsto (fun i=>σ i*((2:ℝ)^(2*L i))^2) atTop (𝓝 0) := by
  apply squeeze_zero (fun i=>mul_nonneg (hσ i) (sq_nonneg _)) _ h
  intro i
  apply mul_le_mul_of_nonneg_left _ (hσ i)
  rw [←Real.rpow_natCast ((2:ℝ)^(2*L i)) 2,←Real.rpow_mul (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  norm_num
  linarith [hL i]

end YauGap.Frequency
