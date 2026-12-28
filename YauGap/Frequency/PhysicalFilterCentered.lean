module

public import YauGap.Frequency.PhysicalFilterDefect

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ENNReal InnerProductSpace

namespace YauGap.Frequency

open YauGap.Normal Resolvent Intrinsic Normalization Hodge Geometry

variable {n : ℕ} {M : Set (E (n+2))}

theorem fullR_centered_mem (hM : Hypersurface M) (t : ℝ) (x : ScalarL2 M) :
    fullR hM t x ∈ centered hM := by
  change t • ((inverseNormal hM).flux t ((centered hM).orthogonalProjectionOnto x)).val ∈ centered hM
  exact (centered hM).smul_mem _ (Subtype.property _)

theorem fullP_centered_mem (hM : Hypersurface M) {t : ℝ} (ht : 0<t)
    {x : ScalarL2 M} (hx : x∈centered hM) :
    fullP hM t x ∈ centered hM := by
  rw [show x=(⟨x,hx⟩:centered hM).val from rfl,fullP_centered hM ht]
  exact Subtype.property _

theorem fullP_iterate_centered_mem (hM : Hypersurface M) {t : ℝ} (ht : 0<t)
    (a : ℕ) {x : ScalarL2 M} (hx : x∈centered hM) :
    (fullP hM t)^[a] x∈centered hM := by
  induction a with
  | zero => exact hx
  | succ a ih => rw [Function.iterate_succ_apply']; exact fullP_centered_mem hM ht ih

theorem physicalFilterVec_centered (hM : Hypersurface M) {t : ℝ} (ht : 0<t)
    (p a : ℕ) {b : ℕ} (hb : 0<b) (x : ScalarL2 M) :
    physicalFilterVec hM t p a b x∈centered hM := by
  cases b with
  | zero => omega
  | succ b =>
    unfold physicalFilterVec
    apply (centered hM).smul_mem
    apply fullP_iterate_centered_mem hM ht
    rw [Function.iterate_succ_apply']
    exact fullR_centered_mem hM t _

theorem physicalFilter_centered (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) (p a : ℕ) {b : ℕ} (hb : 0<b) (u : SmoothPhysicalTrace n) :
    (physicalFilter hM hn ht p a b u).vec hM∈centered hM := by
  rw [physicalFilter_vec]
  exact physicalFilterVec_centered hM ht p a hb _

theorem centeredPhysicalTest_repr_of_centered (hM : Hypersurface M) (u : SmoothPhysicalTrace n)
    (hu : u.vec hM ∈ centered hM) :
    (centeredPhysicalTest hM u).val=smoothPair hM u.value u.smooth := by
  apply repr_of_value
  rw [embed_centeredPhysicalTest]
  exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨_,hu⟩:centered hM))

theorem physicalFilter_mean_zero (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) (p a : ℕ) {b : ℕ} (hb : 0<b) (u : SmoothPhysicalTrace n)
    {κ : ℝ} (hκ : 0≤κ) :
    (∫ x,(physicalFilter hM hn ht p a b u).value x∂(ENNReal.ofReal κ • surfaceMeasure M))=0 := by
  let v := physicalFilter hM hn ht p a b u
  have h := repr_mean hM (centeredPhysicalTest_repr_of_centered hM v
    (physicalFilter_centered hM hn ht p a hb u))
  rw [integral_smul_measure,ENNReal.toReal_ofReal hκ,smul_eq_mul]
  change κ*(∫ x,v.value x∂surfaceMeasure M)=0
  rw [h,mul_zero]

theorem centeredIntrinsicDefect_scaled_surface (hM : Hypersurface M) {κ : ℝ} (hκ : 0<κ)
    (ℓ : ℝ) (f : E (n+2) → ℝ) :
    centeredIntrinsicDefect M (ENNReal.ofReal κ • surfaceMeasure M) ℓ f=
      κ*area M*centeredIntrinsicDefect M (areaProbability M) ℓ f := by
  have h := centeredIntrinsicDefect_areaProbability hM ℓ f
  rw [h]
  unfold centeredIntrinsicDefect meanConstantMass
  rw [integral_smul_measure,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal hκ.le,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal hκ.le,integral_areaProbability hM]
  change κ*dirichletEnergy M f-ℓ*(κ*surfaceMass M f-
    (κ*(∫ x,f x∂surfaceMeasure M))^2/(κ*area M))=_
  field_simp [hκ.ne',(area_pos hM).ne'] <;> ring

theorem centeredPhysicalTest_scaled_defect (hM : Hypersurface M) {κ : ℝ} (hκ : 0<κ)
    (u : SmoothPhysicalTrace n) :
    κ*B hM (centeredPhysicalTest hM u) (centeredPhysicalTest hM u)=
      centeredIntrinsicDefect M (ENNReal.ofReal κ • surfaceMeasure M) ((n:ℝ)/2) u.value := by
  rw [centeredPhysicalTest_defect,centeredIntrinsicDefect_scaled_surface hM hκ]
  ring

/-- The actual selected, scaled measure has the same centered defect
contraction for all fixed polynomial powers. -/
theorem physicalFilter_scaled_defect_contract (hM : Hypersurface M) (hn : 0<n)
    {t κ : ℝ} (ht : 0<t) (hκ : 0<κ) (p a b : ℕ) (u : SmoothPhysicalTrace n) :
    let μ := ENNReal.ofReal κ • surfaceMeasure M
    centeredIntrinsicDefect M μ ((n:ℝ)/2) (physicalFilter hM hn ht p a b u).value≤
      ((4:ℝ)^p)^2*centeredIntrinsicDefect M μ ((n:ℝ)/2) u.value := by
  dsimp only
  rw [←centeredPhysicalTest_scaled_defect hM hκ,←centeredPhysicalTest_scaled_defect hM hκ]
  have h := mul_le_mul_of_nonneg_left (physicalFilter_defect_contract hM hn ht p a b u) hκ.le
  convert h using 1 <;> ring

theorem physicalFilter_scaled_defect_tendsto (hn : 0<n)
    (M : ℕ → Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (t κ : ℕ → ℝ) (ht : ∀ i,0<t i) (hκ : ∀ i,0<κ i)
    (u : ℕ → SmoothPhysicalTrace n) (p a b : ℕ)
    (hDef : Tendsto (fun i=>centeredIntrinsicDefect (M i)
      (ENNReal.ofReal (κ i) • surfaceMeasure (M i)) ((n:ℝ)/2) (u i).value) atTop (𝓝 0)) :
    Tendsto (fun i=>centeredIntrinsicDefect (M i)
      (ENNReal.ofReal (κ i) • surfaceMeasure (M i)) ((n:ℝ)/2)
      (physicalFilter (hM i) hn (ht i) p a b (u i)).value) atTop (𝓝 0) := by
  have hNonneg (i : ℕ) : 0≤centeredIntrinsicDefect (M i)
      (ENNReal.ofReal (κ i) • surfaceMeasure (M i)) ((n:ℝ)/2)
      (physicalFilter (hM i) hn (ht i) p a b (u i)).value := by
    rw [←centeredPhysicalTest_scaled_defect (hM i) (hκ i)]
    exact mul_nonneg (hκ i).le (B_nonneg (hM i) hn _)
  apply squeeze_zero hNonneg
    (fun i=>physicalFilter_scaled_defect_contract (hM i) hn (ht i) (hκ i) p a b (u i))
  simpa only [mul_zero] using hDef.const_mul (((4:ℝ)^p)^2)

end YauGap.Frequency
