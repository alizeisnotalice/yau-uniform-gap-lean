module

public import YauGap.Limit.CoordinateTrace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Lebesgue coordinate decomposition on actual Euclidean cubes -/

@[expose] public noncomputable section

namespace YauGap.Limit

open MeasureTheory Set Function
open scoped ENNReal Laplacian MeasureTheory ContDiff

variable {n : ℕ}
local notation "Eucl[" n "]" => EuclideanSpace ℝ (Fin (n + 1))

/-- The open cube specified by Cartesian coordinate inequalities. -/
def euclideanOpenCube (z : Eucl[n]) (r : ℝ) : Set Eucl[n] :=
  {x | ∀ i, (x - z) i ∈ Ioo (-r) r}

/-- The closed cube specified by Cartesian coordinate inequalities. -/
def euclideanClosedCube (z : Eucl[n]) (r : ℝ) : Set Eucl[n] :=
  {x | ∀ i, (x - z) i ∈ Icc (-r) r}

theorem euclideanOpenCube_isOpen (z : Eucl[n]) (r : ℝ) :
    IsOpen (euclideanOpenCube z r) := by
  rw [show euclideanOpenCube z r =
      ⋂ i : Fin (n + 1), (fun x : Eucl[n] => (x - z) i) ⁻¹' Ioo (-r) r by
    ext x
    simp [euclideanOpenCube]]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_Ioo.preimage ((PiLp.continuous_apply 2 _ i).comp (continuous_id.sub continuous_const))

/-- The transverse parameter ranges over the open cube of one lower dimension. -/
abbrev EuclideanTransverseCube (n : ℕ) (r : ℝ) :=
  ↥(pi univ fun _ : Fin n => Ioo (-r) r)

private theorem measurableSet_transverseCube (n : ℕ) (r : ℝ) :
    MeasurableSet (pi univ fun _ : Fin n => Ioo (-r) r) :=
  MeasurableSet.pi (countable_univ : (univ : Set (Fin n)).Countable) fun _ _ => measurableSet_Ioo

/-- Transverse Lebesgue measure on the parameter subtype. -/
def euclideanTransverseVolume (n : ℕ) (r : ℝ) : Measure (EuclideanTransverseCube n r) :=
  (volume : Measure (Fin n → ℝ)).comap Subtype.val

instance euclideanTransverseVolume_sfinite (n : ℕ) (r : ℝ) :
    SFinite (euclideanTransverseVolume n r) := by
  unfold euclideanTransverseVolume
  infer_instance

private def euclideanCoordinateInsert (z : Eucl[n]) (i : Fin (n + 1))
    (p : (Fin n → ℝ) × ℝ) : Eucl[n] :=
  z + WithLp.toLp 2 (i.insertNth p.2 p.1)

private theorem euclideanCoordinateInsert_preserving (z : Eucl[n]) (i : Fin (n + 1)) :
    MeasurePreserving (euclideanCoordinateInsert z i)
      ((volume : Measure (Fin n → ℝ)).prod volume) volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have he : MeasurePreserving e.symm ((volume : Measure ℝ).prod volume) volume :=
    MeasurePreserving.symm e (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
  have hswap : MeasurePreserving (Prod.swap : (Fin n → ℝ) × ℝ → ℝ × (Fin n → ℝ))
      ((volume : Measure (Fin n → ℝ)).prod volume) ((volume : Measure ℝ).prod volume) :=
    Measure.measurePreserving_swap
  have hall := (measurePreserving_add_left (volume : Measure Eucl[n]) z).comp
    ((PiLp.volume_preserving_toLp (Fin (n + 1))).comp (he.comp hswap))
  exact hall

private theorem euclideanCoordinateInsert_same (z : Eucl[n]) (i : Fin (n + 1))
    (p : (Fin n → ℝ) × ℝ) : (euclideanCoordinateInsert z i p - z) i = p.2 := by
  simp [euclideanCoordinateInsert, add_sub_cancel_left, PiLp.toLp_apply]

private theorem euclideanCoordinateInsert_other (z : Eucl[n]) (i : Fin (n + 1))
    (p : (Fin n → ℝ) × ℝ) (j : Fin n) :
    (euclideanCoordinateInsert z i p - z) (i.succAbove j) = p.1 j := by
  simp [euclideanCoordinateInsert, add_sub_cancel_left, PiLp.toLp_apply]

private def euclideanCoordinateLine (z : Eucl[n]) (i : Fin (n + 1)) (p : Fin n → ℝ) :
    ℝ →ᵃ[ℝ] Eucl[n] :=
  let l₀ := euclideanCoordinateInsert z i (p, 0)
  AffineMap.lineMap l₀ (l₀ + EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)

private theorem euclideanCoordinateLine_apply (z : Eucl[n]) (i : Fin (n + 1))
    (p : Fin n → ℝ) (t : ℝ) :
    euclideanCoordinateLine z i p t = euclideanCoordinateInsert z i (p, t) := by
  simp only [euclideanCoordinateLine, AffineMap.lineMap_apply_module', add_sub_cancel_left]
  unfold euclideanCoordinateInsert
  apply PiLp.ext
  rw [i.forall_iff_succAbove]
  constructor
  · simp [EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply]
    ring
  · intro j
    simp [EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply, Fin.succAbove_ne]

private theorem euclideanCoordinateLine_direction (z : Eucl[n]) (i : Fin (n + 1))
    (p : Fin n → ℝ) :
    (euclideanCoordinateLine z i p).linear 1 = EuclideanSpace.basisFun (Fin (n + 1)) ℝ i := by
  simp [euclideanCoordinateLine, AffineMap.lineMap_linear]

variable {D : Set Eucl[n]} {z : Eucl[n]} {r R : ℝ}

/-- Cartesian lines through the inner cube, with a larger closed cube in the
interior of the concavity domain. -/
@[no_expose] def euclideanCubeLineBox (hr : 0 ≤ r) (hR : r < R)
    (hD : euclideanClosedCube z R ⊆ interior D) (i : Fin (n + 1)) :
    LineBox (EuclideanTransverseCube n r) (euclideanOpenCube z r) D where
  line p := euclideanCoordinateLine z i p.val
  meas := by
    simp_rw [euclideanCoordinateLine_apply]
    exact (euclideanCoordinateInsert_preserving z i).measurable.comp
      ((measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd)
  a := -R
  b := R
  c := -r
  d := r
  hab := by linarith
  hcd := by linarith
  inner := fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩
  wide := by
    intro p t ht
    change euclideanCoordinateLine z i p.val t ∈ interior D
    rw [euclideanCoordinateLine_apply]
    apply hD
    change ∀ j, (euclideanCoordinateInsert z i (p.val, t) - z) j ∈ Icc (-R) R
    rw [i.forall_iff_succAbove]
    refine ⟨by rwa [euclideanCoordinateInsert_same], fun j => ?_⟩
    rw [euclideanCoordinateInsert_other]
    have hp := p.property j (mem_univ j)
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  narrow := by
    intro p t ht
    change euclideanCoordinateLine z i p.val t ∈ euclideanOpenCube z r at ht
    rw [euclideanCoordinateLine_apply] at ht
    have h := ht i
    rwa [euclideanCoordinateInsert_same] at h

theorem euclideanCubeLineBox_direction (hr : 0 ≤ r) (hR : r < R)
    (hD : euclideanClosedCube z R ⊆ interior D) (i : Fin (n + 1))
    (p : EuclideanTransverseCube n r) :
    ((euclideanCubeLineBox hr hR hD i).line p).linear 1 =
      EuclideanSpace.basisFun (Fin (n + 1)) ℝ i :=
  euclideanCoordinateLine_direction z i p.val

/-- Actual Lebesgue measure on the inner cube equals the pushforward of
transverse Lebesgue times line Lebesgue, restricted to that cube. -/
theorem euclideanCubeLineBox_volume (hr : 0 ≤ r) (hR : r < R)
    (hD : euclideanClosedCube z R ⊆ interior D) (i : Fin (n + 1)) :
    Measure.restrict (((euclideanTransverseVolume n r).prod volume).map
      (fun p : EuclideanTransverseCube n r × ℝ => (euclideanCubeLineBox hr hR hD i).line p.1 p.2))
      (euclideanOpenCube z r) = volume.restrict (euclideanOpenCube z r) := by
  let T : Set (Fin n → ℝ) := pi univ fun _ => Ioo (-r) r
  let F := euclideanCoordinateInsert z i
  let G : EuclideanTransverseCube n r × ℝ → (Fin n → ℝ) × ℝ := Prod.map Subtype.val id
  have hFm := (euclideanCoordinateInsert_preserving z i).measurable
  have hGm : Measurable G := measurable_subtypeVal.prodMap measurable_id
  have hG : ((euclideanTransverseVolume n r).prod volume).map G =
      ((volume : Measure (Fin n → ℝ)).restrict T).prod volume := by
    unfold G euclideanTransverseVolume
    rw [← Measure.map_prod_map _ _ measurable_subtypeVal measurable_id, Measure.map_id,
      map_comap_subtypeVal (measurableSet_transverseCube n r)]
  have heq :
      (fun p : EuclideanTransverseCube n r × ℝ => (euclideanCubeLineBox hr hR hD i).line p.1 p.2) =
        F ∘ G := by
    funext p
    exact euclideanCoordinateLine_apply z i p.1.val p.2
  have hpre : F ⁻¹' euclideanOpenCube z r ⊆ T ×ˢ univ := by
    intro p hp
    refine ⟨fun j _ => ?_, mem_univ _⟩
    have hj := hp (i.succAbove j)
    rwa [euclideanCoordinateInsert_other] at hj
  have hU := (euclideanOpenCube_isOpen z r).measurableSet
  rw [heq, ← Measure.map_map hFm hGm, hG, Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_map hFm hU, Measure.restrict_restrict_of_subset hpre,
    ← Measure.restrict_map hFm hU, (euclideanCoordinateInsert_preserving z i).map_eq]

/-- On the Euclidean cube the distributional Laplacian trace has exactly the
coordinate action used by the flat-set contradiction. -/
theorem euclideanCube_trace_of_laplacian (hr : 0 ≤ r) (hR : r < R)
    (hD : euclideanClosedCube z R ⊆ interior D)
    (μarea : Measure Eucl[n]) (V : Eucl[n] → ℝ) (hV : Measurable V) (hVpos : ∀ x ∈ euclideanOpenCube z r, 0 ≤ V x)
    (hfin : μarea.withDensity (fun x => ENNReal.ofReal (V x)) (euclideanOpenCube z r) ≠ ⊤)
    {w : Eucl[n] → ℝ} (hc : ConcaveOn ℝ D w) (hm : Measurable w)
    {φ : Eucl[n] → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (hs : tsupport φ ⊆ euclideanOpenCube z r) (hpos : ∀ x, φ x ∈ Icc 0 1)
    (htrace : (∫ x, V x * φ x ∂μarea) = -(∫ x, w x * (Δ φ) x)) :
    (∫⁻ x, ENNReal.ofReal (φ x) ∂μarea.withDensity (fun x => ENNReal.ofReal (V x))) =
      ∑ i, (euclideanCubeLineBox hr hR hD i).action (euclideanTransverseVolume n r) w φ := by
  refine coordinate_trace_of_laplacian ?_
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) (euclideanCubeLineBox hr hR hD)
    (fun _ => euclideanTransverseVolume n r) volume (euclideanCubeLineBox_volume hr hR hD)
    (euclideanCubeLineBox_direction hr hR hD) μarea V hV hVpos hfin hc hm hφ hcs hs hpos htrace
  intro x hx
  apply hD
  intro i
  exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

end YauGap.Limit
