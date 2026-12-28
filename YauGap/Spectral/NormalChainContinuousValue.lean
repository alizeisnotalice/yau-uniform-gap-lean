module

public import YauGap.Limit.ChamberLipschitz
public import YauGap.Geometry.ReillyNormalInverse
public import Mathlib.Topology.TietzeExtension

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace MeasureTheory Topology
open YauGap.Harmonic YauGap.Limit YauGap.Geometry YauGap.Regularity YauGap.Normal

namespace YauGap.Spectral

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Separation.Round n → Bool}

/-- Uncentered actual glued value is identified in sphere volume,
not used as an almost-everywhere assertion on hypersurface area. -/
theorem normal_chain_glued_value_ae (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c)
    {a : LocalAmbient n → ℝ} {ha : ContDiff ℝ ∞ a}
    (A : ActualChamberExtension hM hc a ha) :
    (sphereValueL2 n (gluedHarmonicSideJet hM hc a ha) : LocalAmbient n → ℝ)
      =ᵐ[sphereVolume n] A.value := by
  rw [sphereVolume_eq_sideMeasure_add hM hc, Filter.EventuallyEq, ae_add_measure_iff]
  have hSide (s : Bool) :
      (sphereValueL2 n (gluedHarmonicSideJet hM hc a ha) : LocalAmbient n → ℝ)
        =ᵐ[sideMeasure (Separation.region M c s)] A.value := by
    let fst := WithLp.fstL 2 ℝ ℝ (LocalAmbient n)
    have hMono : sideMeasure (Separation.region M c s) ≤ sideMeasure (unitSphere n) := by
      rw [sideMeasure_unitSphere]
      exact Measure.restrict_le_self
    have hL := (fst.coeFn_compLpL (gluedHarmonicSideJet hM hc a ha)).filter_mono (ae_mono hMono)
    filter_upwards [hL, gluedHarmonicSideJet_ae hM hc s a ha, A.rep s,
      ae_restrict_mem (hc.region_measurable hM s)] with q hLq hJq hRq hq
    change sphereValueL2 n (gluedHarmonicSideJet hM hc a ha) q =
      fst (gluedHarmonicSideJet hM hc a ha q) at hLq
    rw [hLq, hJq]
    change valueSlot (harmonicSideJet (Separation.region M c s) a ha q) = A.value q
    rw [hRq]
    exact (eqOn_glueSphereRegions A.chambers s hq).symm
  exact ⟨hSide false, hSide true⟩

/-- The actual centered glued jet has the actual Poisson gradient
and therefore is precisely the unique volume-centered solution. -/
theorem normal_chain_centered_jet_eq_poisson (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c)
    {a b : LocalAmbient n → ℝ} {ha : ContDiff ℝ ∞ a} (hb : ContDiff ℝ ∞ b)
    (A : ActualChamberExtension hM hc a ha)
    (hPair : IsNormalPair hM (surfaceL2 hM a ha.continuous) (surfaceL2 hM b hb.continuous)) :
    (spherePoissonJet hM (surfaceL2 hM b hb.continuous)).val =
      centerSphereJet n (gluedHarmonicSideJet hM hc a ha) := by
  let u := radialExtension ∘ A.chambers
  let G := surfaceL2 hM b hb.continuous
  have hCharge := eqOn_sphereTraceCharge_of_normalPair hM hc ha hb A.smooth A.rep hPair
  have hOrig := (normalPair_of_ae_valueSlot hM hc ha hb A.smooth A.rep hCharge).2
  obtain ⟨p,hP,_⟩ := exists_centered_gluedHarmonicSideJet hM hc a ha
  have hGrad : (sideGradientL2 (unitSphere n) p.val : LocalAmbient n → LocalAmbient n)
      =ᵐ[sphereVolume n] glueSphereRegions M c (gradient ∘ u) := by
    rw [hP, sideGradientL2_centerSphereJet, sphereVolume_eq_sideMeasure_add hM hc,
      Filter.EventuallyEq, ae_add_measure_iff]
    have hOne (s : Bool) :
        (sideGradientL2 (unitSphere n) (gluedHarmonicSideJet hM hc a ha) : LocalAmbient n → LocalAmbient n)
        =ᵐ[sideMeasure (Separation.region M c s)] glueSphereRegions M c (gradient ∘ u) := by
      let D := Separation.region M c s
      let snd := WithLp.sndL 2 ℝ ℝ (LocalAmbient n)
      have hMono : sideMeasure D ≤ sideMeasure (unitSphere n) := by
        rw [sideMeasure_unitSphere]
        exact Measure.restrict_le_self
      have hL := (snd.coeFn_compLpL (gluedHarmonicSideJet hM hc a ha)).filter_mono (ae_mono hMono)
      filter_upwards [hL, gluedHarmonicSideJet_ae hM hc s a ha,
        snd.coeFn_compLpL (harmonicSideJet D a ha),
        sideGradientL2_ae_gradient_radialExtension_of_ae_valueSlot hM hc s ha (A.smooth s) (A.rep s),
        ae_restrict_mem (hc.region_measurable hM s)] with q hLq hJq hRq hEq hq
      change sideGradientL2 (unitSphere n) (gluedHarmonicSideJet hM hc a ha) q =
        snd (gluedHarmonicSideJet hM hc a ha q) at hLq
      rw [hLq, hJq, ← hRq]
      change sideGradientL2 (Separation.region M c s) (harmonicSideJet (Separation.region M c s) a ha) q = _
      rw [hEq, eqOn_glueSphereRegions (gradient ∘ u) s hq]
      rfl
    exact ⟨hOne false, hOne true⟩
  have hEq : (sideGradientL2 (unitSphere n) p.val : LocalAmbient n → LocalAmbient n)
      =ᵐ[sphereVolume n] sideGradientL2 (unitSphere n) (spherePoissonJet hM G).val :=
    hGrad.trans hOrig.symm
  have hP' : p = spherePoissonJet hM G := by
    apply spherePoissonJet_unique hM (trace_bound hM)
    intro f hf
    have H := spherePoissonJet_weak_of_hypersurface hM G f hf
    refine (integral_congr_ae ?_).trans H
    exact hEq.mono fun x hx => congrArg (fun z => ⟪z, roundGradient f x⟫_ℝ) hx
  rw [← hP']
  exact hP

/-- The exact normalized scalar value of the Poisson jet is the
continuous glued value up to one common volume offset. -/
theorem normal_chain_centered_value_ae (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c)
    {a b : LocalAmbient n → ℝ} {ha : ContDiff ℝ ∞ a} (hb : ContDiff ℝ ∞ b)
    (A : ActualChamberExtension hM hc a ha)
    (hPair : IsNormalPair hM (surfaceL2 hM a ha.continuous) (surfaceL2 hM b hb.continuous)) :
    (sphereValueL2 n (spherePoissonJet hM (surfaceL2 hM b hb.continuous)).val : LocalAmbient n → ℝ)
      =ᵐ[sphereVolume n]
        (fun x => A.value x-sphereJetAverage n (gluedHarmonicSideJet hM hc a ha)) := by
  rw [normal_chain_centered_jet_eq_poisson hM hc hb A hPair]
  let p := gluedHarmonicSideJet hM hc a ha
  let d := sphereJetAverage n p
  let one := sideJetL2 (unitSphere n) (fun _ => (1:ℝ)) contDiff_const
  have hE : sphereValueL2 n (centerSphereJet n p) =
      sphereValueL2 n p - d • sphereValueL2 n one := by
    change sphereValueL2 n (p - d • one) = _
    rw [map_sub, map_smul]
  change (sphereValueL2 n (centerSphereJet n p) : LocalAmbient n → ℝ) =ᵐ[sphereVolume n] _
  rw [hE]
  have hOne := (sphereValueL2_smooth_ae (n := n) (fun _ => (1:ℝ)) contDiff_const).filter_mono
    (ae_mono (le_of_eq (sideMeasure_unitSphere n).symm))
  have hSub := (Lp.coeFn_sub (sphereValueL2 n p) (d • sphereValueL2 n one)).filter_mono
    (ae_mono (le_of_eq (sideMeasure_unitSphere n).symm))
  have hMul := (Lp.coeFn_smul d (sphereValueL2 n one)).filter_mono
    (ae_mono (le_of_eq (sideMeasure_unitSphere n).symm))
  filter_upwards [hSub,hMul,hOne,normal_chain_glued_value_ae hM hc A] with x h₁ h₂ h₃ hx
  rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, hx, smul_eq_mul, mul_one]

/-- Continuous ambient representative of the genuine centered chamber
potential, retaining the exact point value at every spherical point
and hence every hypersurface trace point. -/
theorem normal_chain_centered_continuous_value (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c)
    {a b : LocalAmbient n → ℝ} {ha : ContDiff ℝ ∞ a} (hb : ContDiff ℝ ∞ b)
    (A : ActualChamberExtension hM hc a ha)
    (hPair : IsNormalPair hM (surfaceL2 hM a ha.continuous) (surfaceL2 hM b hb.continuous)) :
    ∃ g : LocalAmbient n → ℝ, Continuous g ∧
      EqOn g (fun x => A.value x-sphereJetAverage n (gluedHarmonicSideJet hM hc a ha)) (unitSphere n) ∧
      (sphereValueL2 n (spherePoissonJet hM (surfaceL2 hM b hb.continuous)).val : LocalAmbient n → ℝ)
        =ᵐ[sphereVolume n] g ∧
      EqOn g (fun x => a x-sphereJetAverage n (gluedHarmonicSideJet hM hc a ha)) M := by
  let d := sphereJetAverage n (gluedHarmonicSideJet hM hc a ha)
  let f : C(unitSphere n, ℝ) := ⟨fun x => A.value x-d,
    (A.continuousOn_value.sub continuousOn_const).domRestrict⟩
  obtain ⟨g, hg⟩ := f.exists_restrict_eq (isCompact_unitSphere n).isClosed
  have hEq : EqOn g (fun x => A.value x-d) (unitSphere n) := by
    intro x hx
    exact DFunLike.congr_fun hg ⟨x,hx⟩
  refine ⟨g,g.continuous,hEq,?_,?_⟩
  · refine (normal_chain_centered_value_ae hM hc hb A hPair).trans ?_
    exact (ae_restrict_mem (isCompact_unitSphere n).measurableSet).mono fun x hx => (hEq hx).symm
  · intro x hx
    exact (hEq (hM.2.2.1 x hx)).trans (by change A.value x-d = a x-d; rw [A.eqOn_value hx])

end YauGap.Spectral
