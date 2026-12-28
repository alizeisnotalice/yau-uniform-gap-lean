module

public import YauGap.Geometry.ReillyJetExtension

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Set
open YauGap.Harmonic YauGap.Limit YauGap.Regularity

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Separation.Round n → Bool}

/-- Glue the two weak variational solutions by extending the zero-trace
differences from their common lift. -/
def gluedHarmonicSideJet (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c)
    (f : LocalAmbient n → ℝ) (hf : ContDiff ℝ ∞ f) : SphereJet n :=
  sideJetL2 (unitSphere n) f hf +
    extendSideJet (hc.region_measurable hM false)
      (harmonicSideJet (Separation.region M c false) f hf - sideJetL2 (Separation.region M c false) f hf) +
    extendSideJet (hc.region_measurable hM true)
      (harmonicSideJet (Separation.region M c true) f hf - sideJetL2 (Separation.region M c true) f hf)

private theorem exists_sideVariation_approximants {D : Set (LocalAmbient n)} {p : SideJetSpace D}
    (hp : p ∈ sideVariations D) :
    ∃ g : ℕ → LocalAmbient n → ℝ, ∃ hg : ∀ j, ContDiff ℝ ∞ (g j),
      (∀ j, sideSupported D (g j)) ∧
      Tendsto (fun j => sideJetL2 D (g j) (hg j)) atTop (𝓝 p) := by
  have hClosure : p ∈ closure (sideTestJets D : Set (SideJetSpace D)) := hp
  obtain ⟨u, hU, hLim⟩ := mem_closure_iff_seq_limit.mp hClosure
  have hData (j : ℕ) : ∃ g : LocalAmbient n → ℝ, ∃ hg : ContDiff ℝ ∞ g,
      sideSupported D g ∧ u j = sideJetL2 D g hg := hU j
  choose g hg hSupp hEq using hData
  exact ⟨g, hg, hSupp, hLim.congr hEq⟩

/-- The glued weak solution is globally approximable by smooth spherical jets
having its prescribed trace on the hypersurface. -/
theorem exists_gluedHarmonicSideJet_approximants (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c)
    (f : LocalAmbient n → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ u : ℕ → LocalAmbient n → ℝ, ∃ hu : ∀ j, ContDiff ℝ ∞ (u j),
      (∀ j, EqOn (u j) f M) ∧
      Tendsto (fun j => sideJetL2 (unitSphere n) (u j) (hu j)) atTop
        (𝓝 (gluedHarmonicSideJet hM hc f hf)) := by
  let D := Separation.region M c
  let v := fun s => harmonicSideJet (D s) f hf - sideJetL2 (D s) f hf
  have hMem (s : Bool) : v s ∈ sideVariations (D s) := harmonicSideJet_same_trace f hf
  choose g hg hs ht using fun s => exists_sideVariation_approximants (hMem s)
  let u := fun j q => f q + g false j q + g true j q
  have hu (j : ℕ) : ContDiff ℝ ∞ (u j) := (hf.add (hg false j)).add (hg true j)
  have hZero (s : Bool) (j : ℕ) (q : LocalAmbient n) (hq : q ∈ M) : g s j q = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact (Separation.region_subset M c s (hs s j ⟨h, hM.2.2.1 q hq⟩)).2 hq
  refine ⟨u, hu, ?_, ?_⟩
  · intro j q hq
    simp [u, hZero false j q hq, hZero true j q hq]
  let Z (s : Bool) := extendSideJet (hc.region_measurable hM s)
  have hLim (s : Bool) :
      Tendsto (fun j => Z s (sideJetL2 (D s) (g s j) (hg s j))) atTop (𝓝 (Z s (v s))) :=
    ((Z s).continuous.tendsto (v s)).comp (ht s)
  have hConst : Tendsto (fun _ : ℕ => sideJetL2 (unitSphere n) f hf) atTop
      (𝓝 (sideJetL2 (unitSphere n) f hf)) := tendsto_const_nhds
  refine ((hConst.add (hLim false)).add (hLim true)).congr ?_
  intro j
  change sideJetL2 (unitSphere n) f hf +
      Z false (sideJetL2 (D false) (g false j) (hg false j)) +
      Z true (sideJetL2 (D true) (g true j) (hg true j)) = sideJetL2 (unitSphere n) (u j) (hu j)
  rw [show Z false (sideJetL2 (D false) (g false j) (hg false j)) =
    sideJetL2 (unitSphere n) (g false j) (hg false j) from
      extendSideJet_sideJetL2 (hc.region_measurable hM false) (hg false j) (hs false j),
    show Z true (sideJetL2 (D true) (g true j) (hg true j)) =
      sideJetL2 (unitSphere n) (g true j) (hg true j) from
      extendSideJet_sideJetL2 (hc.region_measurable hM true) (hg true j) (hs true j)]
  rw [← sideJetL2_add hf (hg false j), ← sideJetL2_add (hf.add (hg false j)) (hg true j)]


private theorem sphereAE_to_side {D : Set (LocalAmbient n)} {P : LocalAmbient n → Prop}
    (h : ∀ᵐ q ∂sideMeasure (unitSphere n), P q) : ∀ᵐ q ∂sideMeasure D, P q := by
  rw [sideMeasure_unitSphere] at h
  exact ae_restrict_of_ae h

/-- The global glued jet restricts to the original variational jet on each side. -/
theorem gluedHarmonicSideJet_ae (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c) (s : Bool)
    (f : LocalAmbient n → ℝ) (hf : ContDiff ℝ ∞ f) :
    (gluedHarmonicSideJet hM hc f hf : LocalAmbient n → Jet (n + 2))
      =ᵐ[sideMeasure (Separation.region M c s)] harmonicSideJet (Separation.region M c s) f hf := by
  let D := Separation.region M c
  let A := sideJetL2 (unitSphere n) f hf
  let old (t : Bool) := sideJetL2 (D t) f hf
  let p := fun t => harmonicSideJet (D t) f hf
  let v := fun t => p t - old t
  let z := fun t => extendSideJet (hc.region_measurable hM t) (v t)
  have hDisj : ∀ q ∈ D s, q ∉ D (!s) := by
    intro q hq he
    cases s
    · exact Set.disjoint_left.mp (Separation.region_disjoint M c) hq he
    · exact Set.disjoint_left.mp (Separation.region_disjoint M c) he hq
  have hZ (t : Bool) : ∀ᵐ q ∂sideMeasure (D s), z t q = (D t).indicator (v t) q :=
    sphereAE_to_side (extendSideJet_ae (hc.region_measurable hM t) (v t))
  have hA : ∀ᵐ q ∂sideMeasure (D s), A q = roundJet f q :=
    sphereAE_to_side (sideJetL2_ae (D := unitSphere n) f hf)
  have hAdd : ∀ᵐ q ∂sideMeasure (D s), (gluedHarmonicSideJet hM hc f hf) q =
      A q + z false q + z true q := by
    refine sphereAE_to_side ?_
    filter_upwards [Lp.coeFn_add (A + z false) (z true), Lp.coeFn_add A (z false)] with q h₁ h₂
    change (A + z false + z true) q = _
    rw [h₁, Pi.add_apply, h₂, Pi.add_apply]
  have hV : ∀ᵐ q ∂sideMeasure (D s), v s q = p s q - old s q := Lp.coeFn_sub _ _
  have hMem : ∀ᵐ q ∂sideMeasure (D s), q ∈ D s := ae_restrict_mem (hc.region_measurable hM s)
  filter_upwards [hA, hAdd, hZ s, hZ (!s), hV, hMem, sideJetL2_ae (D := D s) f hf]
    with q ha hAdd hSame hOther hv hq hOld
  have hs0 : z s q = p s q - roundJet f q := by
    rw [hSame, indicator_of_mem hq, hv, hOld]
  have hs1 : z (!s) q = 0 := by
    rw [hOther, indicator_of_notMem (hDisj q hq)]
  rw [hAdd, ha]
  change roundJet f q + z false q + z true q = p s q
  cases s
  · change z true q = 0 at hs1
    rw [hs0, hs1]
    abel
  · change z false q = 0 at hs1
    rw [hs0, hs1]
    abel

end

end YauGap.Geometry
