module

public import YauGap.Geometry.ReillyBoxSides
public import YauGap.Rayleigh

@[expose] public section

open scoped ContDiff Topology
open Filter Function Metric Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

/-- The direction of a short great-circle arc determines which complementary side it enters. -/
def normalArcEnters (D : Set (LocalAmbient n)) (q v : LocalAmbient n) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.cos t • q + Real.sin t • v ∈ D

/-- The outward unit sphere normal of the first of two complementary regions. -/
def IsOutwardSphereNormal (M D₁ D₂ : Set (LocalAmbient n)) (q v : LocalAmbient n) : Prop :=
  ‖v‖ = 1 ∧ surfaceTangent M q v = 0 ∧ v ∈ sphereTangentPlane q ∧
    normalArcEnters D₂ q v ∧ normalArcEnters D₁ q (-v)

theorem normalComponents_at_chart
    {M : Set (LocalAmbient n)} {U : Set (LocalModel n)} {X : LocalModel n → LocalAmbient n}
    {x : LocalModel n} (hPatch : Patch M U X) (hx : x ∈ U) (v : LocalAmbient n) :
    surfaceTangent M (X x) v = 0 ∧ v ∈ sphereTangentPlane (X x) ↔
      v ∈ sphericalNormalSpace X x := by
  rw [surfaceTangent_eq_chart hPatch hx]
  change (LinearMap.range (fderiv ℝ X x).toLinearMap).starProjection v = 0 ∧ _ ↔ _
  rw [Submodule.starProjection_apply_eq_zero_iff]
  rfl

theorem outwardSphereNormal_unique
    {M D₁ D₂ : Set (LocalAmbient n)} (hM : Hypersurface M) (hD : Disjoint D₁ D₂)
    {q v w : LocalAmbient n} (hq : q ∈ M)
    (hv : IsOutwardSphereNormal M D₁ D₂ q v) (hw : IsOutwardSphereNormal M D₁ D₂ q w) : v = w := by
  obtain ⟨U, X, hPatch, x, hx, rfl⟩ := hM.2.2.2.1 q hq
  have hX := (hPatch.2.1.contDiffAt (hPatch.1.mem_nhds hx)).differentiableAt (by simp)
  have hU : ∀ᶠ y in 𝓝 x, y ∈ U := hPatch.1.mem_nhds hx
  have hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1 := hU.mono fun y hy =>
    hM.2.2.1 _ (Area.patch_image_subset hPatch Subset.rfl ⟨y, hy, rfl⟩)
  have hv' := (normalComponents_at_chart hPatch hx v).mp ⟨hv.2.1, hv.2.2.1⟩
  have hw' := (normalComponents_at_chart hPatch hx w).mp ⟨hw.2.1, hw.2.2.1⟩
  have hne : v ≠ 0 := by
    intro h
    have hunit := hv.1
    simp [h] at hunit
  have hSpan : Submodule.span ℝ {v} = sphericalNormalSpace X x := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (singleton_subset_iff.mpr hv'))
    rw [finrank_sphericalNormalSpace hX hs (hPatch.2.2.1 x hx), finrank_span_singleton hne]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hSpan.symm ▸ hw')
  have hcNorm : |c| = 1 := by
    have h := congrArg norm hc
    simpa [norm_smul, Real.norm_eq_abs, hv.1, hw.1] using h
  by_cases h : 0 ≤ c
  · rw [abs_of_nonneg h] at hcNorm
    simpa [hcNorm] using hc
  · rw [abs_of_neg (lt_of_not_ge h)] at hcNorm
    have hc' : c = -1 := by linarith
    have heq : -v = w := by simpa [hc'] using hc
    have hInto : normalArcEnters D₁ (X x) w := heq ▸ hv.2.2.2.2
    have hArc : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (Real.cos t • X x + Real.sin t • w ∈ D₁) ∧
        (Real.cos t • X x + Real.sin t • w ∈ D₂) := hInto.and hw.2.2.2.1
    obtain ⟨_, h⟩ := Filter.nonempty_of_mem hArc
    exact (Set.disjoint_left.mp hD h.1 h.2).elim

/-- At every point of the closed zero face, the arcs in the two normal directions
belong to the corresponding complementary domains for small positive time. -/
theorem normalArcs_enter_regions_of_closedHalves
    {M DL DR : Set (LocalAmbient n)} {X ν : LocalModel n → LocalAmbient n}
    {a b : Fin (n + 1) → ℝ} {p : LocalModel (n + 1)} {i : Fin (n + 1)}
    (hp : p ∈ closedCoordinateBox a b)
    (ha : a i < 0) (hb : 0 < b i)
    (hL : euclideanSphericalNormalStrip X ν i '' closedCoordinateBox a (update b i 0) ⊆ closure DL)
    (hR : euclideanSphericalNormalStrip X ν i '' closedCoordinateBox (update a i 0) b ⊆ closure DR)
    (hLC : closure DL = DL ∪ M) (hRC : closure DR = DR ∪ M)
    (hM : ∀ z ∈ closedCoordinateBox a b, euclideanSphericalNormalStrip X ν i z ∈ M ↔ z i = 0) :
    let u := (coordinateFaceSplit i p).1
    normalArcEnters DR (X u) (ν u) ∧ normalArcEnters DL (X u) (-ν u) := by
  let u := (coordinateFaceSplit i p).1
  let F := euclideanSphericalNormalStrip X ν i
  have hBounds := mem_closedCoordinateBox_iff.mp hp
  have hArc (t : ℝ) : F (coordinateFaceLift i t u) = Real.cos t • X u + Real.sin t • ν u := by
    change euclideanSphericalNormalStrip X ν i (coordinateFaceLift i t u) = _
    rw [euclideanSphericalNormalStrip, Function.comp_apply, coordinateFaceSplit_coordinateFaceLift]
    rfl
  constructor
  · filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    have hp' : coordinateFaceLift i t u ∈ closedCoordinateBox (update a i 0) b := by
      apply mem_closedCoordinateBox_iff.mpr
      intro j
      rw [coordinateFaceLift_split_fst_coord]
      by_cases hj : j = i
      · subst j; simpa only [update_self] using And.intro ht.1.le ht.2.le
      · simpa only [update_of_ne hj] using hBounds j
    have hIn := hR ⟨_, hp', rfl⟩
    rw [hRC] at hIn
    have hOut : F (coordinateFaceLift i t u) ∉ M := by
      rw [hM _ (closedCoordinateBox_upper_split_subset ha.le hp'), coordinateFaceLift_split_fst_coord,
        update_self]
      exact ht.1.ne'
    rw [← hArc]
    exact hIn.resolve_right hOut
  · filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr ha)] with t ht
    have hp' : coordinateFaceLift i (-t) u ∈ closedCoordinateBox a (update b i 0) := by
      apply mem_closedCoordinateBox_iff.mpr
      intro j
      rw [coordinateFaceLift_split_fst_coord]
      by_cases hj : j = i
      · subst j
        simp only [update_self]
        exact ⟨by linarith [ht.2], neg_nonpos.mpr ht.1.le⟩
      · simpa only [update_of_ne hj] using hBounds j
    have hIn := hL ⟨_, hp', rfl⟩
    rw [hLC] at hIn
    have hOut : F (coordinateFaceLift i (-t) u) ∉ M := by
      rw [hM _ (closedCoordinateBox_lower_split_subset hb.le hp'), coordinateFaceLift_split_fst_coord,
        update_self]
      exact (neg_lt_zero.mpr ht.1).ne
    have hEq := hArc (-t)
    rw [Real.cos_neg, Real.sin_neg, neg_smul, ← smul_neg] at hEq
    exact hEq ▸ hIn.resolve_right hOut

theorem isOutwardSphereNormal_of_normalArcs
    {M DL DR : Set (LocalAmbient n)} {U : Set (LocalModel n)}
    {X : LocalModel n → LocalAmbient n} {u : LocalModel n} {ν : LocalAmbient n}
    (hPatch : Patch M U X) (hu : u ∈ U) (hνn : ‖ν‖ = 1)
    (hνm : ν ∈ sphericalNormalSpace X u)
    (hR : normalArcEnters DR (X u) ν) (hL : normalArcEnters DL (X u) (-ν)) :
    IsOutwardSphereNormal M DL DR (X u) ν := by
  have h := (normalComponents_at_chart hPatch hu ν).mpr hνm
  exact ⟨hνn, h.1, h.2, hR, hL⟩

theorem IsOutwardSphereNormal.neg
    {M DL DR : Set (LocalAmbient n)} {q ν : LocalAmbient n}
    (h : IsOutwardSphereNormal M DL DR q ν) : IsOutwardSphereNormal M DR DL q (-ν) := by
  refine ⟨(norm_neg ν).trans h.1, ?_, (sphereTangentPlane q).neg_mem h.2.2.1, h.2.2.2.2, ?_⟩
  · rw [map_neg, h.2.1, neg_zero]
  · simpa only [neg_neg] using h.2.2.2.1

/-- The outward normal of a complementary region has an ambient smooth local representative. -/
theorem exists_local_outwardSphereNormal
    {M : Set (LocalAmbient n)} (hM : Hypersurface M)
    {c : Separation.Round n → Bool} (hc : Separation.GlobalSides (Separation.wall M) c)
    {q : LocalAmbient n} (hq : q ∈ M) :
    ∃ N : LocalAmbient n → LocalAmbient n, ContDiffAt ℝ ∞ N q ∧
      ∀ᶠ y in 𝓝 q, y ∈ M →
        IsOutwardSphereNormal M (Separation.region M c false) (Separation.region M c true) y (N y) := by
  obtain ⟨U, X, hPatch, x, hx, rfl⟩ := hM.2.2.2.1 q hq
  let i := Fin.last n
  obtain ⟨ν, Y, O, a, b, V, hab, ha, hb, hV, hqV, hReg, hSub, hF, _, hνx, hY, hYx, hLeft, hν, hCover⟩ :=
    exists_sphericalInterface_box hPatch hx hM.2.2.1 i (A := univ) univ_mem
  let F := euclideanSphericalNormalStrip X ν i
  obtain ⟨label, _, _, hL, hR⟩ := normalCoordinateBox_regions hM hc ⟨hq, hqV⟩ hV i hab ha hb
    hReg hSub hF hCover
  let N := fun y => if label then -ν (Y y).1 else ν (Y y).1
  have hN₀ : ContDiffAt ℝ ∞ (fun y => ν (Y y).1) (X x) := by
    have hνY : ContDiffAt ℝ ∞ ν (Y (X x)).1 := by rw [hYx]; exact hνx
    exact hνY.comp (X x) hY.fst
  have hN : ContDiffAt ℝ ∞ N (X x) := by
    cases label
    · exact hN₀
    · exact hN₀.neg
  refine ⟨N, hN, ?_⟩
  filter_upwards [hV.mem_nhds hqV] with y hyV
  intro hyM
  have hyS : y ∈ sphere 0 1 := by simpa only [mem_sphere, dist_zero_right] using hM.2.2.1 _ hyM
  obtain ⟨p, hpOpen, hpq⟩ := hCover ⟨hyS, hyV⟩
  have hp := openCoordinateBox_subset_closed a b hpOpen
  have hpi := (hF p (hSub hp)).2.mp (hpq.symm ▸ hyM)
  let u := (coordinateFaceSplit i p).1
  have hpu : coordinateFaceLift i 0 u = p := by
    have h := coordinateFaceLift_split_fst i p
    rwa [hpi] at h
  have hy' : X u = y := by
    rw [← euclideanSphericalNormalStrip_zero X ν i u, hpu]
    exact hpq
  have hyY : (Y y).1 = u := by rw [← hpq, hLeft p (hSub hp)]
  have hNu := hν p hp
  have hArcs := normalArcs_enter_regions_of_closedHalves hp ha hb hL hR
    (hc.region_closure hM label) (hc.region_closure hM (!label)) (fun z hz => (hF z (hSub hz)).2)
  have hOut := isOutwardSphereNormal_of_normalArcs hPatch hNu.1 hNu.2.2.1 hNu.2.2.2
    hArcs.1 hArcs.2
  have hNy : N y = if label then -ν u else ν u := by
    change (if label then -ν (Y y).1 else ν (Y y).1) = _
    rw [hyY]
  rw [hNy, ← hy']
  cases label
  · exact hOut
  · exact hOut.neg

/-- The outward normal of the first complementary domain exists and is uniquely
determined by the two regions. -/
theorem existsUnique_outwardSphereNormal
    {M : Set (LocalAmbient n)} (hM : Hypersurface M)
    {c : Separation.Round n → Bool} (hc : Separation.GlobalSides (Separation.wall M) c)
    {q : LocalAmbient n} (hq : q ∈ M) :
    ∃! ν, IsOutwardSphereNormal M (Separation.region M c false) (Separation.region M c true) q ν := by
  obtain ⟨N, _, hN⟩ := exists_local_outwardSphereNormal hM hc hq
  let v := N q
  have hv := hN.self_of_nhds hq
  exact ⟨v, hv, fun w hw => outwardSphereNormal_unique hM (Separation.region_disjoint M c) hq hw hv⟩

/-- The geometric outward normal of the region labelled `false`, extended by zero
where no such normal has been selected. -/
def outwardSphereNormal (M : Set (LocalAmbient n)) (c : Separation.Round n → Bool)
    (q : LocalAmbient n) : LocalAmbient n := by
  classical
  exact if h : ∃ v, IsOutwardSphereNormal M (Separation.region M c false) (Separation.region M c true) q v
    then Classical.choose h else 0

theorem outwardSphereNormal_spec {M : Set (LocalAmbient n)} (hM : Hypersurface M)
    {c : Separation.Round n → Bool} (hc : Separation.GlobalSides (Separation.wall M) c)
    {q : LocalAmbient n} (hq : q ∈ M) :
    IsOutwardSphereNormal M (Separation.region M c false) (Separation.region M c true) q
      (outwardSphereNormal M c q) := by
  have h := (existsUnique_outwardSphereNormal hM hc hq).exists
  unfold outwardSphereNormal
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem exists_ambient_outwardSphereNormal {M : Set (LocalAmbient n)} (hM : Hypersurface M)
    {c : Separation.Round n → Bool} (hc : Separation.GlobalSides (Separation.wall M) c)
    {q : LocalAmbient n} (hq : q ∈ M) :
    ∃ N : LocalAmbient n → LocalAmbient n, ContDiffAt ℝ ∞ N q ∧
      ∀ᶠ y in 𝓝 q, y ∈ M → outwardSphereNormal M c y = N y := by
  obtain ⟨N, hN, he⟩ := exists_local_outwardSphereNormal hM hc hq
  refine ⟨N, hN, he.mono ?_⟩
  intro y hy hyM
  exact outwardSphereNormal_unique hM (Separation.region_disjoint M c) hyM
    (outwardSphereNormal_spec hM hc hyM) (hy hyM)

theorem continuousOn_outwardSphereNormal {M : Set (LocalAmbient n)} (hM : Hypersurface M)
    {c : Separation.Round n → Bool} (hc : Separation.GlobalSides (Separation.wall M) c) :
    ContinuousOn (outwardSphereNormal M c) M := by
  intro q hq
  obtain ⟨N, hN, he⟩ := exists_ambient_outwardSphereNormal hM hc hq
  refine hN.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hq
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds he, self_mem_nhdsWithin] with y hy hyM
  exact hy hyM

end

end YauGap.Geometry
