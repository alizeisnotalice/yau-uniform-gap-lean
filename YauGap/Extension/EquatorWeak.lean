module

public import YauGap.Extension.EquatorLimit
public import YauGap.Extension.WeakChart
public import YauGap.Extension.Sides

/-! # Equator representation of the actual round Dirichlet problems -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Function
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Extension

open Harmonic Geometry Separation

variable {n : ℕ} {i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)}
    {D O M : Set (E (n+2))} {f : E (n+2) → ℝ} {p : SideJetSpace D}

theorem supported_approximants (hf : ContDiff ℝ ∞ f)
    (hp : p - sideJetL2 D f hf ∈ sideVariations D) :
    ∃ s : ℕ → E (n+2) → ℝ, ∃ hs : ∀ j, ContDiff ℝ ∞ (s j),
      (∀ j, sideSupported D (fun x => s j x - f x)) ∧
      Tendsto (fun j => sideJetL2 D (s j) (hs j)) atTop (𝓝 p) := by
  have hm : p - sideJetL2 D f hf ∈ closure (sideTestJets D : Set (SideJetSpace D)) := hp
  obtain ⟨q,hq,ht⟩ := mem_closure_iff_seq_limit.mp hm
  have data (j : ℕ) : ∃ g, ∃ hg : ContDiff ℝ ∞ g, sideSupported D g ∧ q j = sideJetL2 D g hg := hq j
  choose g hg hgD he using data
  refine ⟨fun j x => g j x + f x, fun j => (hg j).add hf, ?_, ?_⟩
  · intro j
    simpa only [add_sub_cancel_right] using hgD j
  · have h := ht.add (tendsto_const_nhds (x := sideJetL2 D f hf))
    rw [sub_add_cancel] at h
    exact h.congr fun j => by rw [he j, sideJetL2_add]

theorem support_comp {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {g : B → ℝ} {T : A → B} (hT : Continuous T) :
    tsupport (g ∘ T) ⊆ T ⁻¹' tsupport g := by
  intro x hx
  by_contra h
  have he := (notMem_tsupport_iff_eventuallyEq.mp (show T x ∉ tsupport g from h)).comp_tendsto
    (hT.tendsto x)
  exact (notMem_tsupport_iff_eventuallyEq.mpr he) hx

theorem lift_support (hi : i '' unitSphere n = equator (n+1)) (hD : D = unitSphere n ∩ O)
    (hs : sideSupported D f) :
    tsupport (roundLift i f) ∩ equator (n+1) ⊆ i.toContinuousLinearMap.adjoint ⁻¹' O := by
  rintro y ⟨ht, hy⟩
  obtain ⟨x, hx, rfl⟩ := hi.symm.subset hy
  have h : i.toContinuousLinearMap.adjoint (i x) ∈ tsupport f :=
    support_comp i.toContinuousLinearMap.adjoint.continuous ht
  rw [adjoint_isometry_apply] at h
  change i.toContinuousLinearMap.adjoint (i x) ∈ O
  rw [adjoint_isometry_apply]
  exact (show x ∈ unitSphere n ∩ O by rw [← hD]; exact hs ⟨h,hx⟩).2

theorem pull_test_support (hD : D = unitSphere n ∩ O) {G : E ((n+1)+2) → ℝ}
    (hs : tsupport G ⊆ i.toContinuousLinearMap.adjoint ⁻¹' O) : sideSupported D (G ∘ i) := by
  rintro x ⟨ht,hx⟩
  have h : i.toContinuousLinearMap.adjoint (i x) ∈ O := hs (support_comp i.continuous ht)
  rw [adjoint_isometry_apply] at h
  rw [hD]
  exact ⟨hx,h⟩

theorem limit_weak (hi : i '' unitSphere n = equator (n+1)) (hD : D = unitSphere n ∩ O)
    (hE : Hypersurface (equator (n+1))) (hm : MeasurableSet D)
    {s : ℕ → E (n+2) → ℝ} (hs : ∀ j, ContDiff ℝ ∞ (s j))
    (hp : Tendsto (fun j => sideJetL2 D (s j) (hs j)) atTop (𝓝 p))
    (hw : ∀ g : E (n+2) → ℝ, ContDiff ℝ ∞ g → sideSupported D g →
      (∫ x, ⟪sideGradientL2 D p x, roundGradient g x⟫_ℝ ∂sideMeasure D) = 0)
    {v : Lp (E ((n+1)+2)) 2 (surfaceMeasure (equator (n+1)))}
    (hv : Tendsto (fun j => surfaceGradientL2 hE (roundLift i (s j))
      ((smooth_roundLift i (hs j)).of_le (by simp))) atTop (𝓝 v))
    (G : E ((n+1)+2) → ℝ) (hG : ContDiff ℝ ∞ G)
    (ht : tsupport G ⊆ i.toContinuousLinearMap.adjoint ⁻¹' O) :
    ⟪v, surfaceGradientL2 hE G (hG.of_le (by simp))⟫_ℝ = 0 := by
  have hg : ContDiff ℝ ∞ (G ∘ i) := hG.comp i.toContinuousLinearMap.contDiff
  have hsup := pull_test_support hD ht
  have hd := hv.inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := surfaceGradientL2 hE G (hG.of_le (by simp))))
  have hq := ((sideGradientL2 D).continuous.continuousAt.tendsto.comp hp).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := sideGradientL2 D (sideJetL2 D (G ∘ i) hg)))
  have he : ⟪sideGradientL2 D p, sideGradientL2 D (sideJetL2 D (G ∘ i) hg)⟫_ℝ = 0 := by
    rw [L2.inner_def, ← hw (G ∘ i) hg hsup]
    apply integral_congr_ae
    filter_upwards [sideGradientL2_sideJetL2_ae (D := D) (G ∘ i) hg] with x hx
    rw [hx]
  rw [he] at hq
  apply tendsto_nhds_unique hd
  exact hq.congr fun j => (supported_pair hi hm (hs j) hG hsup).symm.trans
    (inner_surfaceGradientL2 hE _ _).symm

/-- The same sequence converges in the original round side norm and in both
full equator norms. In particular, taking the equator representation does
not alter the weak Dirichlet problem. -/
theorem dirichlet_equator_lift (hi : i '' unitSphere n = equator (n+1))
    (hE : Hypersurface (equator (n+1))) (hD : D = unitSphere n ∩ O) (ho : IsOpen O)
    (hf : ContDiff ℝ ∞ f) (h : DirichletSolution M D f hf p) :
    ∃ w : WeakDirichlet hE (i.toContinuousLinearMap.adjoint ⁻¹' O) (roundLift i f),
      Tendsto (fun j => sideJetL2 D (w.seq j ∘ i)
        ((w.smooth j).comp i.toContinuousLinearMap.contDiff)) atTop (𝓝 p) := by
  have hm : MeasurableSet D := hD.symm ▸ (isCompact_unitSphere n).measurableSet.inter ho.measurableSet
  obtain ⟨s, hs, hsup, hp⟩ := supported_approximants hf h.1
  obtain ⟨u, v, hu, hv⟩ := equator_limit hi hE hm hs hsup hp
  let w : WeakDirichlet hE (i.toContinuousLinearMap.adjoint ⁻¹' O) (roundLift i f) :=
    { isOpen := ho.preimage i.toContinuousLinearMap.adjoint.continuous
      lift_smooth := smooth_roundLift i hf
      seq := fun j => roundLift i (s j)
      smooth := fun j => smooth_roundLift i (hs j)
      support := fun j => lift_support hi hD (hsup j)
      u := u
      v := v
      values := hu
      grads := hv
      weak := limit_weak hi hD hE hm hs hp h.2.2.1 hv }
  refine ⟨w, hp.congr fun j => ?_⟩
  exact congrArg (fun g : {g : E (n+2) → ℝ // ContDiff ℝ ∞ g} => sideJetL2 D g.val g.property)
    (show (⟨s j, hs j⟩ : {g : E (n+2) → ℝ // ContDiff ℝ ∞ g}) =
      ⟨w.seq j ∘ i, (w.smooth j).comp i.toContinuousLinearMap.contDiff⟩ from
        Subtype.ext (roundLift_comp i (s j)).symm)

end YauGap.Extension
