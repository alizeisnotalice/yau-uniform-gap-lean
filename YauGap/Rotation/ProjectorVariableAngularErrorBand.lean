module
public import YauGap.Rotation.IncrementAngularPhysicalBridge
public import YauGap.Rotation.IncrementAngularCutoffGrowth
public import YauGap.Rotation.ProjectorVariableActualNestedEnergy

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation YauGap.Spectral
namespace YauGap.Rotation
set_option maxHeartbeats 3000000
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "W" => Measure.real (roundVolume n) univ
variable {M:ℕ → Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:2 ≤ n}

/-- True selected A-support carries only the original positive value band. -/
theorem projectorAngular_support_band (T:ActualSelectedSamplingFrame P hn)
    (i:ℕ)(j:ℤ)(hj:j ∈ T.F.I i){q:V}(hq:q ∈ angularActualSupport T i j):
    (P.filtered (show 0<n by omega)).f i q ∈ Icc (1/4:ℝ) 4 := by
  let Q:=P.filtered (show 0<n by omega)
  have hi:T.G.N ≤ i:=by by_contra h;simp [ActualSpatialCutoffFamily.I,h] at hj
  have hh:T.F.Aroot i j q ≠ 0:=hq.2
  unfold ActualSpatialCutoffFamily.Aroot at hh
  rw [dite_eq_left hi] at hh
  have hs:∀k,actualSpatialScores T.K T.δ ((Q.B i).value q) ((T.G.H i).A.value q)
          ((T.G.D i hi).Z.value q) k<1:=fun k=>((actualSpatialAroot_margin hh).1 k).trans (by norm_num)
  obtain ⟨h₁,h₂,_,_⟩:=(actualSpatialScores_outer T.Kpos T.δpos).mp hs
  rw [(Q.B i).eqOn_value hq.1] at h₁ h₂
  exact ⟨h₁.le,h₂.le⟩


/-- Uniform actual overlapping A-patch derivative budget. It uses the
intrinsic f-band estimate, not any angular pair estimate. -/
theorem projectorAngular_support_energy (T:ActualSelectedSamplingFrame P hn):
    let Q:=P.filtered (show 0<n by omega)
    ∃ F:ℝ,0 ≤ F∧∀i,(∑j ∈ T.F.I i,∫q in angularActualSupport T i j,
        ‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂Q.area i) ≤ F := by
  let Q:=P.filtered (show 0<n by omega)
  obtain ⟨F,hF,hBand⟩:=selectedF_intrinsic_bands P (show 0<n by omega)
  let d:ℝ:=1/(64*Real.exp T.Lc)
  have hd:0<d:=by dsimp[d];positivity
  have hs:8*d*Real.exp T.Lc ≤ 1/8:=by dsimp[d];field_simp [(Real.exp_pos T.Lc).ne'] <;> norm_num
  refine ⟨13*F,by positivity,fun i=>?_⟩
  let D:=(fun q:V=>Q.f i q) ⁻¹' Icc (1/4:ℝ) 4
  let G j:=angularActualSupport T i j
  have hD:MeasurableSet D:=isClosed_Icc.measurableSet.preimage (Q.hf i).continuous.measurable
  have hGD j (hj:j ∈ T.F.I i):G j ⊆ D:=fun q hq=>projectorAngular_support_band T i j hj hq
  have hGS j (hj:j ∈ T.F.I i):G j ⊆ angularIncrement_spatialS T d i j:=by
    intro q hq
    exact self_subset_cthickening _ ⟨(Q.hM i).2.2.1 q hq.1,hq.2⟩
  let J (_:ℤ):Finset Unit:={()}
  have hInt:Integrable (fun q=>‖surfaceGradient (Q.M i) (Q.f i) q‖^2) (Q.area i):=
    ((memLp_surfaceGradient (Q.hM i) ((Q.hf i).of_le (by simp))).smul_measure ENNReal.ofReal_ne_top).integrable_norm_pow (by decide)
  have h:=projectorVariable_nested_overlap_energy (T.F.I i) J (angularIncrement_spatialS T d i)
    (fun j _=>G j) hD _ hInt (ae_of_all _ fun _=>sq_nonneg _)
    (fun j _=>isClosed_cthickening.measurableSet) (fun j _ _ _=>(angularActual_measurable T i j).1)
    (fun j hj _ _ q hq=>⟨hGS j hj hq,hGD j hj hq⟩) 13 1 (angularIncrement_spatial_overlap T hd hs i)
    (fun j hj q=>(Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [J]))
  simp only [J,Finset.sum_singleton,Nat.cast_ofNat,Nat.cast_one,mul_one,G] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hBand i).2 (by norm_num))

end YauGap.Rotation
