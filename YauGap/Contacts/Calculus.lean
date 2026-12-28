module

public import YauGap.Contacts.Frames
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Actual chord derivatives, and full chart two-jet contraction -/

@[expose] public noncomputable section

open Filter Set Function
open scoped ContDiff InnerProductSpace Topology BigOperators

namespace YauGap.Contacts

open Geometry

variable {n : ℕ}

def logChord {V : Type*} [NormedAddCommGroup V] (z : V) : ℝ :=
  (1/2)*Real.log (‖z‖^2)

theorem logChord_eq {V : Type*} [NormedAddCommGroup V] (z : V) :
    logChord z = Real.log ‖z‖ := by
  unfold logChord
  rw [Real.log_pow]
  ring

section Log

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem logChord_smooth {z : V} (hz : z≠0) : ContDiffAt ℝ ∞ logChord z := by
  have h := (contDiff_norm_sq ℝ (n:=∞) (E:=V)).contDiffAt.log
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  exact contDiffAt_const.mul h

theorem logChord_fderiv {z : V} (hz : z≠0) :
    fderiv ℝ logChord z = (‖z‖^2)⁻¹ • innerSL ℝ z := by
  have H := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.log
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))).const_mul (1/2:ℝ)
  have he : ((1/2:ℝ) • ((‖z‖^2)⁻¹ • (2 • innerSL ℝ z))) =
      (‖z‖^2)⁻¹ • innerSL ℝ z := by
    ext w
    simp [two_smul]
    <;> ring
  exact H.fderiv.trans he

theorem logChord_fderiv_apply {z : V} (hz : z≠0) (u : V) :
    fderiv ℝ logChord z u = ⟪z,u⟫_ℝ/‖z‖^2 := by
  rw [logChord_fderiv hz]
  change (‖z‖^2)⁻¹*⟪z,u⟫_ℝ= _
  ring

theorem logChord_second {z : V} (hz : z≠0) (u v : V) :
    fderiv ℝ (fderiv ℝ logChord) z u v =
      ⟪u,v⟫_ℝ/‖z‖^2 - 2*⟪z,u⟫_ℝ*⟪z,v⟫_ℝ/‖z‖^4 := by
  have hz' : ‖z‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  have heq : fderiv ℝ logChord =ᶠ[𝓝 z] fun w => (‖w‖^2)⁻¹ • innerSL ℝ w := by
    filter_upwards [(isOpen_compl_singleton.mem_nhds (show z∈({0}:Set V)ᶜ by simpa using hz))] with w hw
    exact logChord_fderiv (by simpa using hw)
  have hA := (hasFDerivAt_inv hz').comp z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hB := (innerSL ℝ (E:=V)).hasFDerivAt (x:=z)
  have H := (hA.smul hB).fderiv
  have hh := congrArg (fun A : V →L[ℝ] (V →L[ℝ] ℝ) => A u v) (heq.fderiv_eq.trans H)
  rw [hh]
  simp [two_smul, ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smulRight_apply]
  rw [show (innerSL ℝ u) v = ⟪u,v⟫_ℝ from rfl, show (innerSL ℝ z) v = ⟪z,v⟫_ℝ from rfl]
  ring

theorem logChord_second_reflection {z : V} [FiniteDimensional ℝ V] (hz : z≠0) (u v : V) :
    fderiv ℝ (fderiv ℝ logChord) z u v =
      ⟪u,contactReflect (‖z‖⁻¹ • z) v⟫_ℝ / ‖z‖^2 := by
  rw [logChord_second hz,contactReflect_scale _ (inv_ne_zero (norm_ne_zero_iff.mpr hz)),
    contactReflect_inner,real_inner_comm u z]
  ring

end Log

def frameInverse {X : E n → E (n+2)} {a : E n}
    (hI : Injective (fderiv ℝ X a)) : E (n+2) →L[ℝ] E n :=
  ((LinearEquiv.ofInjective (fderiv ℝ X a).toLinearMap hI).symm.toLinearMap.toContinuousLinearMap).comp
    ((TangentAt X a).orthogonalProjectionOnto)

theorem frameInverse_apply_tangent {X : E n → E (n+2)} {a : E n}
    (hI : Injective (fderiv ℝ X a)) (u : E n) :
    frameInverse hI (fderiv ℝ X a u) = u := by
  unfold frameInverse
  change (LinearEquiv.ofInjective (fderiv ℝ X a).toLinearMap hI).symm
    ((TangentAt X a).orthogonalProjectionOnto (fderiv ℝ X a u)) = u
  have H : (TangentAt X a).orthogonalProjectionOnto (fderiv ℝ X a u) =
      (LinearEquiv.ofInjective (fderiv ℝ X a).toLinearMap hI) u := by
    apply Subtype.ext
    exact tangentProjection_tangent X a u
  rw [H,LinearEquiv.symm_apply_apply]

theorem fderiv_frameInverse {X : E n → E (n+2)} {a : E n}
    (hI : Injective (fderiv ℝ X a)) (w : E (n+2)) :
    fderiv ℝ X a (frameInverse hI w) = tangentProjection X a w := by
  let d := LinearEquiv.ofInjective (fderiv ℝ X a).toLinearMap hI
  have H := congrArg Subtype.val (d.apply_symm_apply ((TangentAt X a).orthogonalProjectionOnto w))
  exact H

theorem frameInverse_mem {X : E n → E (n+2)} {a : E n}
    (hI : Injective (fderiv ℝ X a)) (w : TangentAt X a) :
    fderiv ℝ X a (frameInverse hI w) = w := by
  rw [fderiv_frameInverse,show tangentProjection X a w = w from Submodule.starProjection_eq_self_iff.mpr w.property]

theorem metricTrace_frame_scalar {X : E n → E (n+2)} {a : E n}
    (hI : Injective (fderiv ℝ X a))
    (B : OrthonormalBasis (Fin n) ℝ (TangentAt X a))
    (q : E n →ₗ[ℝ] E n →ₗ[ℝ] ℝ) :
    metricTrace (localGram X a) (fun i j => q (coordinateVector i) (coordinateVector j)) =
      ∑ j, q (frameInverse hI (B j)) (frameInverse hI (B j)) := by
  let A := frameInverse hI
  let Q : E (n+2) →ₗ[ℝ] E (n+2) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => q (A u) (A v))
      (by intros; simp only [map_add,LinearMap.add_apply])
      (by intros; simp only [map_smul,LinearMap.smul_apply])
      (by intros; simp only [map_add])
      (by intros; simp only [map_smul])
  have H := metricTrace_bilinear_eq_sum_orthonormal hI B Q
  change metricTrace (localGram X a) (fun i j =>
    q (A (fderiv ℝ X a (coordinateVector i))) (A (fderiv ℝ X a (coordinateVector j)))) =
      ∑ j, q (A (B j)) (A (B j)) at H
  simp_rw [show ∀ u, A (fderiv ℝ X a u)=u from frameInverse_apply_tangent hI] at H
  exact H

theorem contract_frame_scalar {X : E n → E (n+2)} {a : E n}
    (hI : Injective (fderiv ℝ X a))
    (B : OrthonormalBasis (Fin n) ℝ (TangentAt X a))
    (f : E n → ℝ) :
    contract X a f = ∑ j, localSecond f a (frameInverse hI (B j)) (frameInverse hI (B j)) := by
  let D := fderiv ℝ (fderiv ℝ f) a
  let q : E n →ₗ[ℝ] E n →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun u v => D u v)
    (by intros; simp)
    (by intros; simp)
    (by intros; simp only [map_add]) (by intros; simp only [map_smul])
  exact metricTrace_frame_scalar hI B q

theorem contract_frame_vector {X : E n → E (n+2)} {a : E n}
    (hI : Injective (fderiv ℝ X a))
    (B : OrthonormalBasis (Fin n) ℝ (TangentAt X a))
    (f : E n → E (n+2)) :
    contract X a f = ∑ j, localSecond f a (frameInverse hI (B j)) (frameInverse hI (B j)) := by
  apply ext_inner_right ℝ
  intro z
  let D := fderiv ℝ (fderiv ℝ f) a
  let q : E n →ₗ[ℝ] E n →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun u v => ⟪D u v,z⟫_ℝ)
    (by intros; simp [inner_add_left])
    (by intros; simp [real_inner_smul_left])
    (by intros; simp only [map_add,inner_add_left])
    (by intros; simp only [map_smul,real_inner_smul_left,smul_eq_mul])
  unfold contract
  simp only [sum_inner,real_inner_smul_left,localSecond]
  exact metricTrace_frame_scalar hI B q

/-- The frame matching map on the two actual coordinate spaces. -/
def frameMatch {X Y : E n → E (n+2)} {a b : E n}
    (hJ : Injective (fderiv ℝ Y b))
    (B : OrthonormalBasis (Fin n) ℝ (TangentAt X a))
    (C : OrthonormalBasis (Fin n) ℝ (TangentAt Y b)) :
    E n →L[ℝ] E n :=
  ((B.toBasis.constr ℝ (fun j => frameInverse hJ (C j))).comp
    ((fderiv ℝ X a).toLinearMap.rangeRestrict)).toContinuousLinearMap

theorem frameMatch_apply {X Y : E n → E (n+2)} {a b : E n}
    (hI : Injective (fderiv ℝ X a)) (hJ : Injective (fderiv ℝ Y b))
    (B : OrthonormalBasis (Fin n) ℝ (TangentAt X a))
    (C : OrthonormalBasis (Fin n) ℝ (TangentAt Y b)) (j : Fin n) :
    frameMatch hJ B C (frameInverse hI (B j))=frameInverse hJ (C j) := by
  unfold frameMatch
  have H : (fderiv ℝ X a).toLinearMap.rangeRestrict (frameInverse hI (B j)) = B j :=
    Subtype.ext (frameInverse_mem hI (B j))
  change (B.toBasis.constr ℝ (fun j => frameInverse hJ (C j))) ((fderiv ℝ X a).toLinearMap.rangeRestrict _) = _
  rw [H]
  exact B.toBasis.constr_basis ℝ _ j


/-- The exact fixed-contact second derivative used for the common local
semiconcavity bound. -/
theorem fixed_contact_second {X : E n → E (n+2)} {a : E n} {y : E (n+2)}
    (hX : ContDiffAt ℝ 2 X a) (hne : X a≠y) (u : E n) :
    localSecond (fun z => Real.log ‖X z-y‖) a u u =
      (‖fderiv ℝ X a u‖^2)/‖X a-y‖^2 -
      2*⟪X a-y, fderiv ℝ X a u⟫_ℝ^2/‖X a-y‖^4 +
      ⟪X a-y,localSecond X a u u⟫_ℝ/‖X a-y‖^2 := by
  let Z := fun z => X z-y
  have hZ : ContDiffAt ℝ 2 Z a := hX.sub contDiffAt_const
  have hd : fderiv ℝ Z =ᶠ[𝓝 a] fderiv ℝ X := by
    filter_upwards [hX.eventually (by decide)] with z hz
    exact (hz.differentiableAt (by decide)).hasFDerivAt.sub_const y |>.fderiv
  have hdd : localSecond Z a u u = localSecond X a u u := by
    unfold localSecond
    rw [hd.fderiv_eq]
  have hF : (fun z=>Real.log ‖X z-y‖)=logChord ∘ Z :=
    funext fun z => (logChord_eq (X z-y)).symm
  rw [hF,localSecond_comp_ambient hZ ((logChord_smooth (sub_ne_zero.mpr hne)).of_le (by simp)),
    logChord_second (sub_ne_zero.mpr hne),logChord_fderiv_apply (sub_ne_zero.mpr hne),
    hd.eq_of_nhds,hdd,real_inner_self_eq_norm_sq]
  change _ = _
  ring

end YauGap.Contacts
