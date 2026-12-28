module

public import YauGap.Geometry.ReillyChartStokes
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

@[expose] public section

open scoped Topology
open Filter Function Metric Set

namespace YauGap.Geometry

noncomputable section

variable {n m : ℕ}

/-- A closed coordinate box about a point is contained in any prescribed neighborhood. -/
theorem exists_closed_coordinateBox_subset_nhds {x : LocalModel n} {O : Set (LocalModel n)}
    (hO : O ∈ 𝓝 x) :
    ∃ r > 0, (WithLp.toLp 2 : (Fin n → ℝ) → LocalModel n) ''
      Icc (fun i => x i - r) (fun i => x i + r) ⊆ O := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hT : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    rw [← e.symm_apply_apply x]
    exact e.symm.continuous.continuousAt
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hT hO)
  refine ⟨r, hr, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  apply hrO
  rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
  intro i
  have hl := hz.1 i
  have hh := hz.2 i
  change x i - r ≤ z i at hl
  change z i ≤ x i + r at hh
  change dist (z i) (x i) ≤ r
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

theorem open_coordinateBox_mem_nhds (x : LocalModel n) {r : ℝ} (hr : 0 < r) :
    (WithLp.toLp 2 : (Fin n → ℝ) → LocalModel n) ''
      Set.pi univ (fun i => Ioo (x i - r) (x i + r)) ∈ 𝓝 x := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have he : Metric.ball (e x) r = Set.pi univ (fun i => Ioo (x i - r) (x i + r)) := by
    rw [_root_.ball_pi _ hr]
    simp_rw [Real.ball_eq_Ioo]
    rfl
  change e.symm '' Set.pi univ (fun i => Ioo (x i - r) (x i + r)) ∈ 𝓝 x
  rw [← he]
  apply (e.symm.toHomeomorph.isOpenMap _ Metric.isOpen_ball).mem_nhds
  exact ⟨e x, Metric.mem_ball_self hr, e.symm_apply_apply x⟩

/-- A continuous local inverse pulls a small ambient neighborhood into an open coordinate box.
The closed box may be chosen inside any neighborhood of the center parameter. -/
theorem exists_coordinateBox_of_local_inverse
    {X : LocalModel n → LocalModel m} {x : LocalModel n} {S : Set (LocalModel m)}
    {Y : LocalModel m → LocalModel n} {O : Set (LocalModel n)}
    (hO : O ∈ 𝓝 x) (hY : ContinuousAt Y (X x)) (hYX : Y (X x) = x)
    (hInv : ∀ᶠ q in 𝓝 (X x), q ∈ S → X (Y q) = q) :
    ∃ r > 0, ∃ V : Set (LocalModel m), IsOpen V ∧ X x ∈ V ∧
      (WithLp.toLp 2 '' Icc (fun i => x i - r) (fun i => x i + r) ⊆ O) ∧
      (S ∩ V ⊆ X '' (WithLp.toLp 2 '' Set.pi univ (fun i => Ioo (x i - r) (x i + r)))) := by
  obtain ⟨r, hr, hSub⟩ := exists_closed_coordinateBox_subset_nhds hO
  have hT : Tendsto Y (𝓝 (X x)) (𝓝 x) := by
    have h := hY.tendsto
    rwa [hYX] at h
  have hMem := hT.eventually (open_coordinateBox_mem_nhds x hr)
  obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.mp (hInv.and hMem)
  refine ⟨r, hr, V, hVo, hxV, hSub, ?_⟩
  intro q hq
  exact ⟨Y q, (hV hq.2).2, (hV hq.2).1 hq.1⟩

/-- An embedded chart maps the boundary of a coordinate box away from its open interior. -/
theorem disjoint_chartCoordinateFace_image_openBox
    {X : LocalModel (n + 1) → LocalModel m} {O : Set (LocalModel (n + 1))}
    {a b : Fin (n + 1) → ℝ} {i : Fin (n + 1)} {c : ℝ}
    (hab : a ≤ b) (hc : c = a i ∨ c = b i) (hReg : Area.Regular O X)
    (hSub : WithLp.toLp 2 '' Icc a b ⊆ O) :
    Disjoint (chartCoordinateFace X a b i c)
      (X '' (WithLp.toLp 2 '' Set.pi univ (fun i => Ioo (a i) (b i)))) := by
  rw [Set.disjoint_left]
  rintro q ⟨u, hu, rfl⟩ ⟨z, ⟨y, hy, rfl⟩, he⟩
  have hBounds : a i ≤ c ∧ c ≤ b i := by
    rcases hc with rfl | rfl
    · exact ⟨le_rfl, hab i⟩
    · exact ⟨hab i, le_rfl⟩
  have hLeft := mapsTo_coordinateFaceLift_box hBounds hu
  have hRight : y ∈ Icc a b := ⟨fun j => ((mem_pi.mp hy j (mem_univ _)).1).le,
    fun j => ((mem_pi.mp hy j (mem_univ _)).2).le⟩
  have heq := hReg.2.2.2 (hSub ⟨y, hRight, rfl⟩) (hSub hLeft) he
  rw [coordinateFaceLift_eq_insertNth] at heq
  have hi := congrArg (fun z : LocalModel (n + 1) => z i) heq
  change y i = i.insertNth (α := fun _ => ℝ) c (fun j => u j) i at hi
  rw [Fin.insertNth_apply_same] at hi
  have hMid := mem_pi.mp hy i (mem_univ _)
  rw [hi] at hMid
  exact hc.elim (fun h => (lt_irrefl _ (h ▸ hMid.1))) (fun h => (lt_irrefl _ (h ▸ hMid.2)))

end

end YauGap.Geometry
