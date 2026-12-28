module
public import YauGap.Limit.ActualRotationSamplingLimit
public import YauGap.Sampling.ActualSpatialCutoffFamilyExist
public import YauGap.Sampling.ActualSpatialCutoffFamilyMass

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators NNReal
open MeasureTheory Set Filter Metric Function Finset
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Contacts Normalization Rotation Hodge
  YauGap.Normal YauGap.Frequency
open MeasureTheory.Measure

/-- Specialize the actual (6.5)→(6.6)→(6.7) receiver to the checked
genuine finite spatial cutoff construction, on the same actual G.
The fixed neighborhood fraction is the one satisfying the actual
inner gate plateau. No new family of scales, cutoffs, or centers is
chosen. -/
theorem actual_selected_family_badSets_of_sampling
    {n:ℕ}{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}(hn:2≤n)
    {P:SelectedPhysicalData M hM}{K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
    (G:SelectedAccessibleGeometry P (show 0<n by omega) K Λ c₀ δ B cap θ L)
    {a C Lc ε:ℝ}(F:ActualSpatialCutoffFamily G a C Lc ε)
    (ha:0<a)(hC:0<C)(hLc:0<Lc)(hK:0<K)(hδ:0<δ)(hB:0≤B)
    (hcap:0<cap)(hcap1:cap≤1)(hθ:0<θ)(hθs:20*θ≤1/4)
    (hθb:θ≤actualSpatialThetaBound n K δ L)
    (hLower:∀i (hi : G.N ≤ i),∀x∈(G.D i hi).widerRegion (G.H i),
      a*(P.filtered (show 0<n by omega)).radius cap i x≤
        Contacts.distance ((P.filtered (show 0<n by omega)).M i) (G.D i hi).v Lc x)
    (hUpper:∀i (hi : G.N ≤ i),∀x∈(G.D i hi).widerRegion (G.H i),
      (P.filtered (show 0<n by omega)).radius cap i x<cap→
      (P.filtered (show 0<n by omega)).radius cap i x<ε→
        Contacts.distance ((P.filtered (show 0<n by omega)).M i) (G.D i hi).v Lc x≤
          C*(P.filtered (show 0<n by omega)).radius cap i x)
    (μ:Measure (orthogonalStabilizer (0:E (n+2))))
      [IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    (hShift:∃Cshift bshift:ℝ,0≤Cshift∧0<bshift∧∀b,0<b→b≤bshift→
      ∀ᶠ i in atTop,∀j∈F.I i,∀y∈(P.filtered (show 0<n by omega)).M i,
        F.chi i j y≠0→∀U∈shortRotationBall (E (n+2)) (b*F.r i j),
          F.chi i j (stabilizerValue 0 U y)≤F.chi i j y+Cshift*b)
    (hSampling:ActualProfileSamplingEstimate (P.filtered (show 0<n by omega)) μ F.I F.r F.chi):
    Nonempty (ActualRotationBadSets G.base):=by
  let Q:=P.filtered (show 0<n by omega)
  obtain ⟨A,hA,hMass⟩:=F.actualSpatial_family_mass hK hδ hB hLc
  obtain ⟨Cshift,bshift,hCshift,hbshift,hSH⟩:=hShift
  have hScale:∀ᶠ i in atTop,∀j∈F.I i,0<F.r i j∧F.r i j≤1:=
    Eventually.of_forall fun i j hj=>F.scale i j hj
  have hChi:∀ᶠ i in atTop,∀j∈F.I i,Measurable (F.chi i j)∧∀y,F.chi i j y∈Icc (0:ℝ) 1:=
    Eventually.of_forall fun i j _=>⟨F.chi_measurable i j hLc,F.chi_range i j⟩
  have hBand:∀ᶠ i in atTop,∀j∈F.I i,∀y∈Q.M i,F.chi i j y≠0→Q.f i y∈Icc (1/4:ℝ) 4:=
    hMass.mono fun i hi j hj y hy h=>⟨(hi.2 j hj y hy h).1.le,(hi.2 j hj y hy h).2.le⟩
  have hMis:=actualProfileSampling_to_mismatch Q μ F.I F.r F.chi hScale hChi hBand
    hA.le hCshift hbshift (hMass.mono fun _ h=>h.1) hSH hSampling
  have hPart:=F.actualSpatial_family_plateau hK hδ hcap hcap1 hθ hθs hθb hUpper hC
  obtain ⟨hKscale,hComp⟩:=F.actualSpatial_family_compare ha hC hK hδ hcap hcap1 hθ hθs hθb hLower hUpper
  exact actualRotationBadSets_of_sampleMismatch hn G hK hθ.le hcap hcap1 hKscale μ
    F.I F.r F.chi F.u F.tail hScale
    (hChi.mono fun i hi j hj=>⟨(hi j hj).1,fun y=>abs_le.mpr ⟨by linarith [(hi j hj).2 y |>.1],
      (hi j hj).2 y |>.2⟩⟩)
    hPart hComp hMis

end YauGap.Limit
