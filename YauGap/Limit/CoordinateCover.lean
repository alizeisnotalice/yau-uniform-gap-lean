module

public import YauGap.Limit.CoordinateCube
public import Mathlib.Topology.Compactness.Lindelof

/-! # Countable interior cube covers with a common transverse parameter -/

@[expose] public noncomputable section

namespace YauGap.Limit

open MeasureTheory Set Filter Function Metric
open scoped ENNReal Laplacian MeasureTheory ContDiff

variable {n : ℕ}
local notation "Eucl[" n "]" => EuclideanSpace ℝ (Fin (n + 1))

/-- Every point of an open set has a closed Cartesian cube contained in the set. -/
theorem exists_closedCube_subset {U : Set Eucl[n]} (hU : IsOpen U) {z : Eucl[n]} (hz : z ∈ U) :
    ∃ R > 0, euclideanClosedCube z R ⊆ U := by
  let f : (Fin (n + 1) → ℝ) → Eucl[n] := WithLp.toLp 2
  have hf : Continuous f := PiLp.continuous_toLp 2 _
  have hz' : WithLp.ofLp z ∈ f ⁻¹' U := hz
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hf) _ hz'
  refine ⟨δ / 2, by positivity, fun x hx => ?_⟩
  have hclosed : WithLp.ofLp x ∈ closedBall (WithLp.ofLp z) (δ / 2) := by
    rw [closedBall_pi _ (by positivity : 0 ≤ δ / 2)]
    intro i _
    rw [mem_closedBall, Real.dist_eq, abs_le]
    exact hx i
  have ho := hball (closedBall_subset_ball (by linarith : δ / 2 < δ) hclosed)
  simpa [f] using ho

/-- A nonempty open set is covered by countably many open Cartesian cubes,
each with its concentric double closed cube in the open set. -/
theorem exists_countable_euclidean_cube_cover {U : Set Eucl[n]}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ z : ℕ → Eucl[n], ∃ r : ℕ → ℝ,
      (∀ j, 0 < r j ∧ euclideanClosedCube (z j) (2 * r j) ⊆ U) ∧
        U ⊆ ⋃ j, euclideanOpenCube (z j) (r j) := by
  let : Nonempty U := hne.to_subtype
  choose R hR hsub using (fun x : U => exists_closedCube_subset hU x.property)
  let W (x : U) := euclideanOpenCube x.val (R x / 2)
  have hcov : U ⊆ ⋃ x : U, W x := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    intro i
    simp only [sub_self, PiLp.zero_apply, mem_Ioo, neg_lt_zero]
    constructor <;> linarith [hR ⟨x, hx⟩]
  obtain ⟨f, hf⟩ := (HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover W
    (fun _ => euclideanOpenCube_isOpen _ _) hcov
  refine ⟨fun j => (f j).val, fun j => R (f j) / 2, fun j => ⟨by linarith [hR (f j)], ?_⟩, hf⟩
  rw [show 2 * (R (f j) / 2) = R (f j) by ring]
  exact hsub (f j)

private def scaleTransverse {r : ℝ} (hr : 0 < r) :
    EuclideanTransverseCube n 1 → EuclideanTransverseCube n r :=
  fun p => ⟨fun i => r * p.val i, fun i hi => by
    have hp := p.property i hi
    exact ⟨by simpa using mul_lt_mul_of_pos_left hp.1 hr,
      by simpa using mul_lt_mul_of_pos_left hp.2 hr⟩⟩

private def unscaleTransverse {r : ℝ} (hr : 0 < r) :
    EuclideanTransverseCube n r → EuclideanTransverseCube n 1 :=
  fun p => ⟨fun i => p.val i / r, fun i hi => by
    have hp := p.property i hi
    exact ⟨(lt_div_iff₀ hr).2 (by simpa using hp.1),
      (div_lt_iff₀ hr).2 (by simpa using hp.2)⟩⟩

private theorem measurable_scaleTransverse {r : ℝ} (hr : 0 < r) :
    Measurable (scaleTransverse (n := n) hr) := by
  unfold scaleTransverse
  apply Measurable.subtype_mk
  exact measurable_pi_iff.2 fun i => (measurable_const (a := r)).mul
    ((measurable_pi_apply i).comp measurable_subtypeVal)

private theorem measurable_unscaleTransverse {r : ℝ} (hr : 0 < r) :
    Measurable (unscaleTransverse (n := n) hr) := by
  unfold unscaleTransverse
  apply Measurable.subtype_mk
  have hi (i : Fin n) : Measurable (fun x : EuclideanTransverseCube n r => x.val i) :=
    (measurable_pi_apply i).comp measurable_subtypeVal
  exact measurable_pi_iff.2 fun i => (hi i).div_const r

private theorem scale_unscaleTransverse {r : ℝ} (hr : 0 < r) :
    scaleTransverse (n := n) hr ∘ unscaleTransverse hr = id := by
  funext p
  apply Subtype.ext
  funext i
  change r * (p.val i / r) = p.val i
  field_simp

/-- The common unit-cube transverse parameter carries the pushforward of
the original transverse Lebesgue measure by division by the radius. -/
@[no_expose] def euclideanUnitTransverseVolume (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Measure (EuclideanTransverseCube n 1) :=
  (euclideanTransverseVolume n r).map (unscaleTransverse hr)

instance euclideanUnitTransverseVolume_sfinite (n : ℕ) {r : ℝ} (hr : 0 < r) :
    SFinite (euclideanUnitTransverseVolume n hr) := by
  unfold euclideanUnitTransverseVolume
  infer_instance

private def LineBox.reparam {E P Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace P] [MeasurableSpace Q] {U D : Set E}
    (B : LineBox P U D) {f : Q → P} (hf : Measurable f) : LineBox Q U D where
  line q := B.line (f q)
  meas := B.meas.comp (hf.prodMap measurable_id)
  a := B.a
  b := B.b
  c := B.c
  d := B.d
  hab := B.hab
  hcd := B.hcd
  inner := B.inner
  wide q := B.wide (f q)
  narrow q := B.narrow (f q)

variable {D : Set Eucl[n]} {z : Eucl[n]} {r R : ℝ}

/-- Cube lines parametrized by the fixed transverse unit cube. -/
@[no_expose] def euclideanUnitCubeLineBox (hr : 0 < r) (hR : r < R)
    (hD : euclideanClosedCube z R ⊆ interior D) (i : Fin (n + 1)) :
    LineBox (EuclideanTransverseCube n 1) (euclideanOpenCube z r) D :=
  (euclideanCubeLineBox hr.le hR hD i).reparam (measurable_scaleTransverse hr)

theorem euclideanUnitCubeLineBox_direction (hr : 0 < r) (hR : r < R)
    (hD : euclideanClosedCube z R ⊆ interior D) (i : Fin (n + 1))
    (p : EuclideanTransverseCube n 1) :
    ((euclideanUnitCubeLineBox hr hR hD i).line p).linear 1 =
      EuclideanSpace.basisFun (Fin (n + 1)) ℝ i :=
  euclideanCubeLineBox_direction hr.le hR hD i (scaleTransverse hr p)

theorem euclideanUnitCubeLineBox_volume (hr : 0 < r) (hR : r < R)
    (hD : euclideanClosedCube z R ⊆ interior D) (i : Fin (n + 1)) :
    Measure.restrict (((euclideanUnitTransverseVolume n hr).prod volume).map
      (fun p : EuclideanTransverseCube n 1 × ℝ => (euclideanUnitCubeLineBox hr hR hD i).line p.1 p.2))
      (euclideanOpenCube z r) = volume.restrict (euclideanOpenCube z r) := by
  let B := euclideanCubeLineBox hr.le hR hD i
  let F (p : EuclideanTransverseCube n r × ℝ) := B.line p.1 p.2
  let G : EuclideanTransverseCube n 1 × ℝ → EuclideanTransverseCube n r × ℝ :=
    Prod.map (scaleTransverse hr) id
  let H : EuclideanTransverseCube n r × ℝ → EuclideanTransverseCube n 1 × ℝ :=
    Prod.map (unscaleTransverse hr) id
  have hmH : Measurable H := (measurable_unscaleTransverse hr).prodMap measurable_id
  have hmFG : Measurable (F ∘ G) :=
    B.meas.comp ((measurable_scaleTransverse hr).prodMap measurable_id)
  have hp : (euclideanUnitTransverseVolume n hr).prod (volume : Measure ℝ) =
      ((euclideanTransverseVolume n r).prod volume).map H := by
    rw [show H = Prod.map (unscaleTransverse hr) id from rfl,
      ← Measure.map_prod_map _ _ (measurable_unscaleTransverse hr) measurable_id, Measure.map_id]
    rfl
  have heq : (F ∘ G) ∘ H = F := by
    funext p
    have key := congrFun (scale_unscaleTransverse (n := n) hr) p.1
    change B.line (scaleTransverse hr (unscaleTransverse hr p.1)) p.2 = B.line p.1 p.2
    exact congrArg (fun q => B.line q p.2) key
  change Measure.restrict (((euclideanUnitTransverseVolume n hr).prod volume).map (F ∘ G))
    (euclideanOpenCube z r) = _
  rw [hp, Measure.map_map hmFG hmH, heq]
  exact euclideanCubeLineBox_volume hr.le hR hD i

/-- The actual Euclidean trace with one transverse parameter type for all cube radii. -/
theorem euclideanUnitCube_trace_of_laplacian (hr : 0 < r) (hR : r < R)
    (hD : euclideanClosedCube z R ⊆ interior D)
    (μarea : Measure Eucl[n]) (V : Eucl[n] → ℝ) (hV : Measurable V) (hVpos : ∀ x ∈ euclideanOpenCube z r, 0 ≤ V x)
    (hfin : μarea.withDensity (fun x => ENNReal.ofReal (V x)) (euclideanOpenCube z r) ≠ ⊤)
    {w : Eucl[n] → ℝ} (hc : ConcaveOn ℝ D w) (hm : Measurable w)
    {φ : Eucl[n] → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (hs : tsupport φ ⊆ euclideanOpenCube z r) (hpos : ∀ x, φ x ∈ Icc 0 1)
    (htrace : (∫ x, V x * φ x ∂μarea) = -(∫ x, w x * (Δ φ) x)) :
    (∫⁻ x, ENNReal.ofReal (φ x) ∂μarea.withDensity (fun x => ENNReal.ofReal (V x))) =
      ∑ i, (euclideanUnitCubeLineBox hr hR hD i).action (euclideanUnitTransverseVolume n hr) w φ := by
  refine coordinate_trace_of_laplacian ?_
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) (euclideanUnitCubeLineBox hr hR hD)
    (fun _ => euclideanUnitTransverseVolume n hr) volume (euclideanUnitCubeLineBox_volume hr hR hD)
    (euclideanUnitCubeLineBox_direction hr hR hD) μarea V hV hVpos hfin hc hm hφ hcs hs hpos htrace
  intro x hx
  apply hD
  intro i
  exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

end YauGap.Limit
