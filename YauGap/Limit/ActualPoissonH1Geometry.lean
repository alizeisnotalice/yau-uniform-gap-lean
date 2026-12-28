module
public import YauGap.Limit.ActualPoissonH1Weak

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent

namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

/-- The actual tangential Hilbert-Schmidt field of a closed H¹ charge has
both radial slots zero and its genuine, charge-dependent constant trace. -/
theorem actualPoissonH1TN_geometry
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)(B:graphClosure hM):
    ∀ᵐ x:S ∂ρ,
      (∀ e:V,⟪(x:V),actualTensorColumnCLM e (actualPoissonH1TN hM hc hn B x)⟫_ℝ=0) ∧
      actualTensorColumnCLM (x:V) (actualPoissonH1TN hM hc hn B x)=0 ∧
      actualTensorTraceCLM n (actualPoissonH1TN hM hc hn B x)=
        spherePoissonCompensation B.val.fst:=by
  obtain ⟨b,hb,hv,hJ⟩:=actualH1_approximation hM B
  obtain ⟨hT,_,_⟩:=actualPoissonH1_fields_tendsto hM hc hn B hb hv hJ
  have hd:Tendsto (fun j=>spherePoissonCompensation (surfaceL2 hM (b j) (hb j).continuous)) atTop
      (𝓝 (spherePoissonCompensation B.val.fst)):=
    ((actualPoissonCompensation_continuous hM).tendsto _).comp hv
  obtain ⟨k,hk,hAE⟩:=(tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae
  have hGeom:∀ᵐ x:S ∂ρ,∀j,
      (∀ e:V,⟪(x:V),actualTensorColumnCLM e (actualCanonicalTensorN hM hc hn (b j) (hb j) x)⟫_ℝ=0) ∧
      actualTensorColumnCLM (x:V) (actualCanonicalTensorN hM hc hn (b j) (hb j) x)=0 ∧
      actualTensorTraceCLM n (actualCanonicalTensorN hM hc hn (b j) (hb j) x)=
        spherePoissonCompensation (surfaceL2 hM (b j) (hb j).continuous):=by
    apply ae_all_iff.mpr
    intro j
    rw [actualPoissonCompensation_smooth hM (hb j)]
    exact actualCanonicalTensorN_geometry hM hc hn (hb j)
  filter_upwards [hAE,hGeom] with x hx hR
  refine ⟨fun e=>?_,?_,?_⟩
  · have hC:Continuous (fun T:CovariantTensor n=>⟪(x:V),actualTensorColumnCLM e T⟫_ℝ):=
      continuous_const.inner (actualTensorColumnCLM e).continuous
    have h:=(hC.tendsto _).comp hx
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun j=>((hR (k j)).1 e).symm)
  · have h:=((actualTensorColumnCLM (x:V)).continuous.tendsto _).comp hx
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun j=>((hR (k j)).2.1).symm)
  · have h:=((actualTensorTraceCLM n).continuous.tendsto _).comp hx
    have hkT:Tendsto k atTop atTop:=hk.tendsto_atTop
    exact tendsto_nhds_unique h ((hd.comp hkT).congr fun j=>((hR (k j)).2.2).symm)

end YauGap.Limit
