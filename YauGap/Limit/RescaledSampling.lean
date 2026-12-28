module

public import YauGap.Limit.RescaledPullback
public import YauGap.Limit.SamplingLimit

@[expose] public noncomputable section

open scoped BigOperators ENNReal NNReal MeasureTheory Topology
open Filter Function MeasureTheory Metric Set

namespace YauGap.Limit

variable {d n : ℕ}

/-- A physical exceptional set retains exactly its mass in the chart window
under the normalized pushforward. -/
theorem rescaledSphereArea_preimage_mass {η : Measure (E (n + 2))}
    {Y : E d → E (n + 2)} {Q : E (n + 2) → E d} {K : Set (E d)} {a : ℝ≥0∞}
    (hY : Measurable Y) (hQ : Measurable Q) (hL : LeftInverse Q Y)
    {A : Set (E (n + 2))} (hA : MeasurableSet A) :
    rescaledSphereArea η Y Q K a (Y ⁻¹' A) = a * η (A ∩ Y '' K) := by
  rw [rescaledSphereArea, smul_apply, Measure.map_apply hQ (hA.preimage hY),
    Measure.restrict_apply ((hA.preimage hY).preimage hQ), smul_eq_mul]
  have he : Q ⁻¹' (Y ⁻¹' A) ∩ Y '' K = A ∩ Y '' K := by
    ext q
    constructor
    · rintro ⟨hq, ⟨x, hx, rfl⟩⟩
      exact ⟨by simpa only [mem_preimage, hL x] using hq, ⟨x, hx, rfl⟩⟩
    · rintro ⟨hq, ⟨x, hx, rfl⟩⟩
      exact ⟨by simpa only [mem_preimage, hL x] using hq, ⟨x, hx, rfl⟩⟩
  rw [he]

/-- Oscillation exceptions in the chart are contained almost everywhere in the
preimages of physical exceptions when the coordinate radius fits inside the physical
testing radius. The physical radius may vary with the center. -/
theorem ae_exc_le_preimage_of_physical
    {η : Measure (E (n + 2))} {Y : E d → E (n + 2)} {Q : E (n + 2) → E d}
    {K U D : Set (E d)} {a : ℝ≥0∞} {L : ℝ≥0} {r ε : ℝ}
    (hY : Measurable Y) (hQ : Measurable Q) (hL : LeftInverse Q Y)
    (hYK : MeasurableSet (Y '' K)) (hU : IsOpen U) (hUK : U ⊆ K) (hDK : D ⊆ K)
    (hLip : LipschitzOnWith L Y K)
    {w : E (n + 2) → ℝ} {ρ : E (n + 2) → ℝ}
    (hRadius : ∀ x ∈ U, (L : ℝ) * r < ρ (Y x))
    {A : Set (E (n + 2))} (hA : MeasurableSet A)
    (hPhysical : ∀ᵐ q ∂η, q ∈ Y '' U →
      (∃ y ∈ Y '' D, ∃ z ∈ Y '' D, y ∈ ball q (ρ q) ∧ z ∈ ball q (ρ q) ∧ ε < w y - w z) → q ∈ A) :
    Exc U D (w ∘ Y) r ε ≤ᵐ[rescaledSphereArea η Y Q K a] (Y ⁻¹' A) := by
  have hE : MeasurableSet (Exc U D (w ∘ Y) r ε) := (isOpen_exc hU).measurableSet
  have hMeas : MeasurableSet {x | x ∈ Exc U D (w ∘ Y) r ε → x ∈ Y ⁻¹' A} :=
    MeasurableSet.imp (p := fun x => x ∈ Exc U D (w ∘ Y) r ε)
      (q := fun x => x ∈ Y ⁻¹' A) hE (hA.preimage hY)
  unfold rescaledSphereArea
  apply Measure.ae_smul_measure
  refine (ae_map_iff hQ.aemeasurable hMeas).2 ?_
  filter_upwards [ae_restrict_mem (μ := η) hYK, ae_restrict_of_ae hPhysical]
    with q hqK hq hExc
  obtain ⟨x, hx, rfl⟩ := hqK
  change Q (Y x) ∈ Exc U D (w ∘ Y) r ε at hExc
  rw [hL x] at hExc
  obtain ⟨hxU, y, hy, z, hz, hyx, hzx, hdiff⟩ := hExc
  have hRadius' := hRadius x hxU
  have hBall (v : E d) (hv : v ∈ D) (hvx : v ∈ ball x r) :
      Y v ∈ ball (Y x) (ρ (Y x)) := by
    rw [mem_ball] at hvx ⊢
    exact ((hLip.dist_le_mul v (hDK hv) x (hUK hxU)).trans
      (mul_le_mul_of_nonneg_left hvx.le L.coe_nonneg)).trans_lt hRadius'
  have hm := hq ⟨x, hxU, rfl⟩
    ⟨Y y, ⟨y, hy, rfl⟩, Y z, ⟨z, hz, rfl⟩, hBall y hy hyx, hBall z hz hzx, hdiff⟩
  change Y (Q (Y x)) ∈ A
  rw [hL x]
  exact hm

/-- Bounded total physical exceptional mass in a larger ball implies the same
normalized budget in the compact window, for every finite prefix of tests. -/
theorem sum_rescaledSphereArea_preimage_masses_le
    {η : Measure (E (n + 2))} {Y : E d → E (n + 2)} {Q : E (n + 2) → E d}
    {K : Set (E d)} {U : Set (E (n + 2))} {a C : ℝ≥0∞}
    (hY : Measurable Y) (hQ : Measurable Q) (hL : LeftInverse Q Y) (hKU : Y '' K ⊆ U)
    {ι : Type*} (I : Finset ι) (Ebad : ι → Set (E (n + 2)))
    (hEbad : ∀ j ∈ I, MeasurableSet (Ebad j))
    (hC : (∑ j ∈ I, η (Ebad j ∩ U)) ≤ C) :
    (∑ j ∈ I, rescaledSphereArea η Y Q K a (Y ⁻¹' Ebad j)) ≤ a * C := by
  calc
    _ = ∑ j ∈ I, a * η (Ebad j ∩ Y '' K) :=
      Finset.sum_congr rfl fun j hj => rescaledSphereArea_preimage_mass hY hQ hL (hEbad j hj)
    _ ≤ ∑ j ∈ I, a * η (Ebad j ∩ U) :=
      Finset.sum_le_sum fun _ _ => mul_le_mul_right (measure_mono (inter_subset_inter_right _ hKU)) _
    _ = a * ∑ j ∈ I, η (Ebad j ∩ U) := (Finset.mul_sum _ _ _).symm
    _ ≤ a * C := mul_le_mul_right hC a

end YauGap.Limit
