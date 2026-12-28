module

public import YauGap.Frequency.PhysicalHodgeApproxBridge
public import YauGap.Limit.GluedGreenDistribution

/-! # Literal physical pairings of the actual chamber and surface fields -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ENNReal InnerProductSpace

namespace YauGap.Frequency

open YauGap.Normal Resolvent Intrinsic Normalization Hodge Geometry Harmonic Limit Separation

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n→Bool}

theorem actual_centered_surface_hodge_integral (hM : Hypersurface M) (u : SmoothPhysicalTrace n)
    (hu : u.vec hM∈centered hM) (α : VectorL2 M)
    (a : E (n+2)→E (n+2))
    (ha : (α : E (n+2)→E (n+2)) =ᵐ[surfaceMeasure M] a)
    {κ : ℝ} (hκ : 0≤κ) :
    κ*⟪(centeredPhysicalTest hM u).val.snd,α⟫_ℝ=
      ∫ q,⟪surfaceGradient M u.value q,a q⟫_ℝ∂(ENNReal.ofReal κ•surfaceMeasure M) := by
  rw [centeredPhysicalTest_repr_of_centered hM u hu,smoothPair_snd,L2.inner_def,
      integral_smul_measure,ENNReal.toReal_ofReal hκ,smul_eq_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [surfaceGradientL2_ae hM u.value (u.smooth.of_le (by simp)),ha] with q h₁ h₂
  rw [h₁,h₂]

theorem frequency_vectorLpVolumeIso_ae (p : Lp (LocalAmbient n) 2 (sideMeasure (unitSphere n))) :
    ((vectorLpVolumeIso n) p : LocalAmbient n→LocalAmbient n) =ᵐ[sphereVolume n]
      (p : LocalAmbient n→LocalAmbient n) := by
  have hEq (μ ν : Measure (LocalAmbient n)) (h : μ = ν) (p₀ : Lp (LocalAmbient n) 2 μ) :
      (vectorLpMeasureIso h p₀ : LocalAmbient n→LocalAmbient n) =ᵐ[ν] p₀ := by
    subst ν
    exact EventuallyEq.rfl
  exact hEq _ _ (sideMeasure_unitSphere n) p

theorem frequency_sphereGradientVolume_ae (p : sphereMeanZeroSpace n) :
    (sphereGradientVolume n p : LocalAmbient n→LocalAmbient n) =ᵐ[sphereVolume n]
      (sideGradientL2 (unitSphere n) p.val : LocalAmbient n→LocalAmbient n) :=
  frequency_vectorLpVolumeIso_ae _

/-- True physical gradient of the actual chosen chamber extension equals
the Poisson gradient appearing in the Hodge test. No change to the
chosen representative is made. -/
theorem actual_chamber_gradient_poisson_ae (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {a b : E (n+2)→ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (A : ActualChamberExtension hM hc a ha)
    {κ σ : ℝ} (hσ : 0<σ)
    (hPair : IsNormalPair hM (surfaceL2 hM a ha.continuous)
      ((κ/σ) • surfaceL2 hM b hb.continuous)) :
    (sphereGradientVolume n (spherePoissonJet hM ((κ/σ) • surfaceL2 hM b hb.continuous)) :
      E (n+2)→E (n+2)) =ᵐ[sphereVolume n]
      glueSphereRegions M c (roundGradient∘A.chambers) := by
  classical
  let g : E (n+2)→ℝ := fun q=>(κ/σ)*b q
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul hb
  have hG : surfaceL2 hM g hg.continuous=(κ/σ) • surfaceL2 hM b hb.continuous :=
    surfaceL2_mul hM hb.continuous (κ/σ)
  have hPairG : IsNormalPair hM (surfaceL2 hM a ha.continuous) (surfaceL2 hM g hg.continuous) :=
    hG.symm ▸ hPair
  have hCharge:=eqOn_sphereTraceCharge_of_normalPair hM hc ha hg A.smooth A.rep hPairG
  have hN:=normalPair_of_ae_valueSlot hM hc ha hg A.smooth A.rep hCharge
  refine (frequency_sphereGradientVolume_ae _).trans ?_
  rw [←hG]
  refine hN.2.trans ?_
  have hAE : ∀ᵐ q∂sphereVolume n,‖q‖=1 :=
    ae_restrict_mem (isCompact_unitSphere n).measurableSet
  filter_upwards [hAE] with q hq
  by_cases hs:q∈region M c false
  · simp only [glueSphereRegions,piecewise_eq_of_mem _ _ _ hs,Function.comp_apply]
    exact gradient_radialExtension_eq_sphereProjectedGradient hq
      ((A.smooth false).differentiable (by simp) q)
  · simp only [glueSphereRegions,piecewise_eq_of_notMem _ _ _ hs,Function.comp_apply]
    exact gradient_radialExtension_eq_sphereProjectedGradient hq
      ((A.smooth true).differentiable (by simp) q)

theorem actual_chamber_hodge_integral (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {a b : E (n+2)→ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (A : ActualChamberExtension hM hc a ha)
    {κ σ : ℝ} (hσ : 0<σ)
    (hPair : IsNormalPair hM (surfaceL2 hM a ha.continuous)
      ((κ/σ) • surfaceL2 hM b hb.continuous))
    (ζ : Lp (LocalAmbient n) 2 (sphereVolume n)) (z : LocalAmbient n→LocalAmbient n)
    (hz : (ζ : LocalAmbient n→LocalAmbient n) =ᵐ[sphereVolume n] z) :
    ⟪sphereGradientVolume n (spherePoissonJet hM ((κ/σ) • surfaceL2 hM b hb.continuous)),ζ⟫_ℝ=
      ∫ q,⟪glueSphereRegions M c (roundGradient∘A.chambers) q,z q⟫_ℝ∂sphereVolume n := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [actual_chamber_gradient_poisson_ae hM hc ha hb A hσ hPair,hz] with q h₁ h₂
  rw [h₁,h₂]

/-- Literal Hodge testing against the actual same selected w and j. -/
theorem filtered_physical_hodge_literal_integrals (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (u : ℕ→SmoothPhysicalTrace n) (κ σ : ℕ→ℝ)
    (hκ : ∀ i,0<κ i) (hσ : ∀ i,0<σ i)
    (α : (i:ℕ)→VectorL2 (M i)) (ζ : ℕ→Lp (LocalAmbient n) 2 (sphereVolume n))
    (αfield ζfield : ℕ→LocalAmbient n→LocalAmbient n)
    (ha : ∀ i,(α i : LocalAmbient n→LocalAmbient n)=ᵐ[surfaceMeasure (M i)] αfield i)
    (hz : ∀ i,(ζ i : LocalAmbient n→LocalAmbient n)=ᵐ[sphereVolume n] ζfield i)
    (V : ℕ→ℕ→LocalAmbient n→LocalAmbient n) (hV : ∀ i m,ContDiff ℝ ∞ (V i m))
    (hTrace : ∀ i,Tendsto (fun m=>surfaceTangentFieldL2 (hM i) (V i m) (hV i m)) atTop (𝓝 (α i)))
    (hVolume : ∀ i,Tendsto (fun m=>oneFormValueL2 n (oneFormJetL2 (V i m) (hV i m))) atTop (𝓝 (ζ i)))
    {C : ℝ} (hC : 0≤C)
    (hBudget : ∀ i,∀ᶠ m in atTop,physicalHodgeBudget (hM i) (κ i) (σ i) (hV i m)≤C)
    (hZ : ∀ i,∀ᶠ m in atTop,Real.sqrt (σ i*(∫ q,exteriorEnergy (V i m) q ∂sphereVolume n))≤C)
    (hBulk : ∀ i,∀ᶠ m in atTop,Real.sqrt (σ i)*‖oneFormValueL2 n (oneFormJetL2 (V i m) (hV i m))‖≤C)
    (hDef : Tendsto (fun i=>centeredIntrinsicDefect (M i)
      (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) ((n:ℝ)/2) (u i).value) atTop (𝓝 0))
    (hRef : Tendsto (fun i=>(ENNReal.ofReal (κ i)•surfaceMeasure (M i)).real univ *
      reflectionMass (hM i) (σ i/κ i) (u i).value (u i).smooth.continuous) atTop (𝓝 0))
    (hW : Tendsto (fun i=>(κ i/Real.sqrt (σ i))*‖sphereValueL2 n
      (spherePoissonJet (hM i) ((filterJ (hM i) hn (div_pos (hσ i) (hκ i)) (u i)).vec (hM i))).val‖) atTop (𝓝 0)) :
    let P := filteredPhysicalSequence hn M hM u κ σ hκ hσ
    Tendsto (fun i=>(∫ q,⟪surfaceGradient (M i) (P.a i) q,αfield i q⟫_ℝ∂P.area i)-
      ((n:ℝ)/2)*σ i*(∫ q,⟪glueSphereRegions (M i) (P.c i)
        (roundGradient∘(P.A i).chambers) q,ζfield i q⟫_ℝ∂sphereVolume n)) atTop (𝓝 0) := by
  let P := filteredPhysicalSequence hn M hM u κ σ hκ hσ
  let J i := filterJ (hM i) hn (div_pos (hσ i) (hκ i)) (u i)
  let F i := filterF (hM i) hn (div_pos (hσ i) (hκ i)) (u i)
  have h := filtered_physical_hodge_approx_sequence hn M hM u κ σ hκ hσ α ζ V hV
    hTrace hVolume hC hBudget hZ hBulk hDef hRef hW
  apply h.congr
  intro i
  dsimp only
  have hA : κ i*⟪(centeredPhysicalTest (hM i) (J i)).val.snd,α i⟫_ℝ=
      ∫ q,⟪surfaceGradient (M i) (P.a i) q,αfield i q⟫_ℝ∂P.area i :=
    actual_centered_surface_hodge_integral (hM i) (J i)
      (physicalFilter_centered (hM i) hn (div_pos (hσ i) (hκ i)) (n+8) (n+9)
        (by omega : 0<n+7) (u i)) (α i) (αfield i) (ha i) (hκ i).le
  have hB : ⟪sphereGradientVolume n (spherePoissonJet (hM i) ((κ i/σ i) • (F i).vec (hM i))),ζ i⟫_ℝ=
      ∫ q,⟪glueSphereRegions (M i) (P.c i) (roundGradient∘(P.A i).chambers) q,ζfield i q⟫_ℝ∂sphereVolume n :=
    actual_chamber_hodge_integral (P.hM i) (P.hc i) (P.ha i) (P.hf i) (P.A i)
      (P.hσ i) (P.pair i) (ζ i) (ζfield i) (hz i)
  change κ i*⟪(centeredPhysicalTest (hM i) (J i)).val.snd,α i⟫_ℝ-
    ((n:ℝ)/2)*σ i*⟪sphereGradientVolume n (spherePoissonJet (hM i) ((κ i/σ i) • (F i).vec (hM i))),ζ i⟫_ℝ=_
  rw [hA,hB]

end YauGap.Frequency
