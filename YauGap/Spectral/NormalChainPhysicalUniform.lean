module

public import YauGap.Spectral.NormalChainCentralData
public import YauGap.Spectral.NormalChainFullValue
public import YauGap.Spectral.NormalChainEnergy

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ}

noncomputable def normalChainBilinear {M:Set (E (n+2))} (hM:Hypersurface M) :
    testSpace hM  →ₗ[ℝ] testSpace hM  →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y=>B hM x y) (fun x y z=>by simp) (fun k x y=>by simp)
    (fun x y z=>by simp) (fun k x y=>by simp)

theorem normal_chain_B_cauchy {M:Set (E (n+2))} (hM:Hypersurface M) (hn:0<n) (g q:testSpace hM) :
    |B hM g q| ≤ Real.sqrt (B hM g g)*Real.sqrt (B hM q q) :=
  normal_chain_defect_cauchy (normalChainBilinear hM) (B_symm hM) (B_nonneg hM hn) g q

/-- A single dimension-dependent bound on all true physical quantities
of a pair with bounded neighboring centered trace norms and defects. -/
theorem normal_chain_physical_uniform (n:ℕ) (hn:0<n) (A:ℝ) (hA:0 ≤ A) :
    ∃ K:ℝ,0 ≤ K ∧ ∀ {M:Set (E (n+2))} (hM:Hypersurface M)
      {c:Separation.Round n → Bool} (hc:Separation.GlobalSides (Separation.wall M) c)
      {r:ℝ} (hr:0<r) (g q:testSpace hM)
      (hPair:IsNormalPair hM (embed hM g).val (r • (embed hM q).val))
      (P:NormalChainPhysicalPair hM hc r g q),
      ‖embed hM g‖ ≤ A → ‖embed hM q‖ ≤ A → B hM g g ≤ A → B hM q q ≤ A → 
      ‖normalChainBulkJet hM r q‖ ≤ K ∧ |P.d| ≤ K ∧
      ‖sideGradientL2 (unitSphere n) (normalChainBulkJet hM r q).val‖ ≤ K ∧
      (∫ y,(P.v y)^2 ∂sphereVolume n)+P.bulkEnergy.real univ ≤ K ∧
      dirichletEnergy M P.a+(∫ y,(P.a y)^2 ∂surfaceMeasure M) ≤ K ∧
      P.bulkEnergy.real univ ≤ K ∧
      P.divergenceMass.real univ ≤ K ∧
      (normalChainAreaEnergy M P.a).real univ ≤ K ∧
      (normalChainAreaDivergence M P.a).real univ ≤ K := by
  obtain ⟨C,hC,hJet⟩ := normal_chain_bulk_jet_norm_uniform n
  let J := Real.sqrt (C*A^2)
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  obtain ⟨D,hD,hOff⟩ := normal_chain_offset_uniform n hn J hJ
  let V := ‖sphereValueL2 n‖*J + D*Real.sqrt ((sphereVolume n).real univ)
  let U := Real.sqrt (A+(n:ℝ)/2*A^2)
  have hE : 0 ≤ U := Real.sqrt_nonneg _
  let K := J+D+A+V^2+A^2+U^2+A^2+
      Real.sqrt (2*A)*A+A*U+2*A*U
  refine ⟨K,by dsimp [K];positivity,?_⟩
  intro M hM c hc r hr g q hp P hg hq hBg hBq
  have hj : ‖normalChainBulkJet hM r q‖ ≤ J := by
    apply Real.le_sqrt_of_sq_le
    exact (hJet hM hr g q hp).trans (mul_le_mul_of_nonneg_left
      (by rw [pow_two];exact mul_le_mul hg hq (norm_nonneg _) hA) hC.le)
  have hd := hOff hM r g _ P.a P.v P.w P.ha.continuous P.vContinuous P.wContinuous P.d
    P.aRep P.vEq P.vTrace P.wRep hj
  have hEnergy : P.bulkEnergy.real univ ≤ A^2 := by
    rw [P.bulkEnergy_eq_neighbor hr hp,pow_two]
    exact (real_inner_le_norm _ _).trans (mul_le_mul hg hq (norm_nonneg _) hA)
  have hGradient : ‖sideGradientL2 (unitSphere n) (normalChainBulkJet hM r q).val‖ ≤ A := by
    have he := normal_chain_bulk_gradient_bound hM hr g q hp
    have he' := he.trans (show ‖embed hM g‖*‖embed hM q‖ ≤ A^2 from by rw [pow_two];exact mul_le_mul hg hq (norm_nonneg _) hA)
    nlinarith only [he',norm_nonneg (sideGradientL2 (unitSphere n) (normalChainBulkJet hM r q).val),hA]
  have hAG : ‖grad hM g‖ ≤ U := by
    apply Real.le_sqrt_of_sq_le
    have h := B_apply hM g g
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    have hgsq := pow_le_pow_left₀ (norm_nonneg _) hg 2
    nlinarith only [h,hBg,mul_le_mul_of_nonneg_left hgsq (show 0 ≤ (n:ℝ)/2 from by positivity)]
  have hV : ‖normalChainFullValue (normalChainBulkJet hM r q) P.d‖ ≤ V := by
    let : IsFiniteMeasure (sideMeasure (unitSphere n)) := finite_sideMeasure _
    let p := normalChainBulkJet hM r q
    have hConst : ‖Lp.const 2 (sideMeasure (unitSphere n)) P.d‖ ≤ D*Real.sqrt ((sphereVolume n).real univ) := by
      -- the exact L² norm of a constant, proved by the inner integral
      have hs : ‖Lp.const 2 (sideMeasure (unitSphere n)) P.d‖^2 = (sphereVolume n).real univ*P.d^2 := by
        rw [← real_inner_self_eq_norm_sq,L2.inner_def]
        have he : (∫ y,⟪Lp.const 2 (sideMeasure (unitSphere n)) P.d y,Lp.const 2 (sideMeasure (unitSphere n)) P.d y⟫_ℝ ∂sideMeasure (unitSphere n))=
            ∫ _y:E (n+2),P.d^2 ∂sideMeasure (unitSphere n) := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_const 2 (sideMeasure (unitSphere n)) P.d] with y hy
          rw [hy,RCLike.inner_apply',conj_trivial,pow_two];rfl
        rw [he,integral_const,smul_eq_mul]
        congr 1
        exact congrArg (fun ν:Measure (E (n+2))=>ν.real univ) (sideMeasure_unitSphere n)
      have hPow : ‖Lp.const 2 (sideMeasure (unitSphere n)) P.d‖^2 ≤ (D*Real.sqrt ((sphereVolume n).real univ))^2 := by
        rw [hs,mul_pow,Real.sq_sqrt measureReal_nonneg,mul_comm (D^2)]
        exact mul_le_mul_of_nonneg_left (by rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hd 2) measureReal_nonneg
      nlinarith only [hPow,norm_nonneg (Lp.const 2 (sideMeasure (unitSphere n)) P.d),show 0≤D*Real.sqrt ((sphereVolume n).real univ) by positivity]
    change ‖sphereValueL2 n p.val + Lp.const 2 (sideMeasure (unitSphere n)) P.d‖ ≤ V
    refine (norm_add_le _ _).trans (add_le_add ?_ hConst)
    exact ((sphereValueL2 n).le_opNorm p.val).trans (mul_le_mul_of_nonneg_left hj (norm_nonneg _))
  have hVal : (∫ y,(P.v y)^2 ∂sphereVolume n) ≤ V^2 := by
    have he : (∫ y,(normalChainFullValue (normalChainBulkJet hM r q) P.d y)^2 ∂sphereVolume n)=∫ y,(P.v y)^2 ∂sphereVolume n :=
      integral_congr_ae ((normal_chain_physical_full_value_ae P).mono fun y hy=>congrArg (fun t:ℝ=>t^2) hy)
    rw [← he,normal_chain_full_value_energy]
    exact pow_le_pow_left₀ (norm_nonneg _) hV 2
  have hArea : dirichletEnergy M P.a+(∫ y,(P.a y)^2 ∂surfaceMeasure M) ≤ U^2+A^2 := by
    change (∫ y,‖surfaceGradient M P.a y‖^2 ∂surfaceMeasure M)+_ ≤ _
    rw [P.area_gradient_energy,P.area_value_energy]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hAG 2) (pow_le_pow_left₀ (norm_nonneg _) hg 2)
  have hBcross : B hM g q ≤ A := by
    refine (le_abs_self _).trans ((normal_chain_B_cauchy hM hn g q).trans ?_)
    calc
      _  ≤  Real.sqrt A*Real.sqrt A := mul_le_mul (Real.sqrt_le_sqrt hBg) (Real.sqrt_le_sqrt hBq) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt hA
  have hDVol : P.divergenceVolume.real univ ≤ Real.sqrt (2*A)*A := by
    refine (P.divergenceVolume_budget hr hp).trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (by
      rw [← Real.sqrt_sq hA]
      apply Real.sqrt_le_sqrt
      rw [pow_two];exact mul_le_mul hg hq (norm_nonneg _) hA)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hDB : P.divergenceBoundary.real univ ≤ A*U :=
    P.divergenceBoundary_budget.trans (mul_le_mul hq hAG (norm_nonneg _) hA)
  have hDiv : P.divergenceMass.real univ ≤ Real.sqrt (2*A)*A+A*U := by
    let : IsFiniteMeasure P.divergenceVolume := normal_chain_density_finite _ _ P.divergence_volume_integrable (ae_of_all _ fun _=>by positivity)
    let : IsFiniteMeasure P.divergenceBoundary := normal_chain_density_finite _ _ P.divergence_boundary_integrable (ae_of_all _ fun _=>by positivity)
    rw [NormalChainPhysicalPair.divergenceMass,measureReal_def,Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact add_le_add hDVol hDB
  have hZ : (normalChainAreaEnergy M P.a).real univ ≤ A^2 :=
    P.area_energy_mass.trans_le (pow_le_pow_left₀ (norm_nonneg _) hg 2)
  have hZD : (normalChainAreaDivergence M P.a).real univ ≤ 2*A*U := by
    change (normalChainDensity (surfaceMeasure M) (fun y=>2*|P.a y| *‖surfaceGradient M P.a y‖)).real univ ≤ _
    have hI : Integrable (fun y=>2*|P.a y| *‖surfaceGradient M P.a y‖) (surfaceMeasure M) := surface_integrable_of_continuousOn hM ((continuous_const.mul P.ha.continuous.abs).continuousOn.mul
      (continuousOn_surfaceGradient hM.2.2.2.1 (P.ha.of_le (by simp))).norm)
    rw [normal_chain_density_mass_real _ _ hI (ae_of_all _ fun _=>by positivity)]
    have h := normal_chain_local_cauchy (surfaceMeasure M) P.a (fun y=>‖surfaceGradient M P.a y‖)
      (memLp_surface hM P.ha.continuous) (memLp_surfaceGradient hM (P.ha.of_le (by simp))).norm
    -- use abs(a) because the divergence is nonnegative
    have h' := normal_chain_local_cauchy (surfaceMeasure M) (fun y=>|P.a y|) (fun y=>‖surfaceGradient M P.a y‖)
      (memLp_surface hM P.ha.continuous).norm (memLp_surfaceGradient hM (P.ha.of_le (by simp))).norm
    simp_rw [sq_abs] at h'
    rw [P.area_value_energy,P.area_gradient_energy,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at h'
    rw [show (fun y=>2*|P.a y| *‖surfaceGradient M P.a y‖) = fun y=>2*(|P.a y| *‖surfaceGradient M P.a y‖) by funext y;ring,
      integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h'.trans (mul_le_mul hg hAG (norm_nonneg _) hA))) (by norm_num)
  have h₁ : 0 ≤ Real.sqrt (2*A)*A := by positivity
  have h₂ : 0 ≤ A*U := by positivity
  have h₃ : 0 ≤ 2*A*U := by positivity
  refine ⟨hj.trans ?_,hd.trans ?_,hGradient.trans ?_,(add_le_add hVal hEnergy).trans ?_,
    hArea.trans ?_,hEnergy.trans ?_,hDiv.trans ?_,hZ.trans ?_,hZD.trans ?_⟩ <;>
    dsimp only [K] <;> linarith [sq_nonneg V,sq_nonneg A,sq_nonneg U]

end YauGap.Spectral
