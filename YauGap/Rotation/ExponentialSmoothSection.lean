module
public import YauGap.Rotation.ExponentialAngularGauge
public import YauGap.Hodge.OneFormJet
public import YauGap.Contacts.Reflection

@[expose] public noncomputable section
open Set Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

/-- A true local smooth rotation section, expressed by a product of two
Householder reflections. It does not differentiate arccos at the diagonal. -/
def smoothSectionIso (y x:V):V≃ₗᵢ[ℝ]V:=
  (YauGap.Contacts.contactReflect y).trans (YauGap.Contacts.contactReflect (x+y))

def smoothSection (y x:V):G:=
  ⟨Unitary.linearIsometryEquiv.symm (smoothSectionIso y x),by
    change (smoothSectionIso y x) 0=0
    exact map_zero _⟩

theorem smoothSection_sends (y x:S) (hne:(x:V)≠-(y:V)):
    rotationEvaluation y (smoothSection (y:V) (x:V))=x:=by
  apply Subtype.ext
  change YauGap.Contacts.contactReflect ((x:V)+(y:V))
    (YauGap.Contacts.contactReflect (y:V) (y:V))=(x:V)
  rw [YauGap.Contacts.contactReflect_neg_axis,YauGap.Contacts.contactReflect_apply]
  have hy:‖(y:V)‖=1:=mem_sphere_zero_iff_norm.mp y.property
  have hx:‖(x:V)‖=1:=mem_sphere_zero_iff_norm.mp x.property
  have h0:‖(x:V)+(y:V)‖≠0:=norm_ne_zero_iff.mpr (fun h=>hne (eq_neg_of_add_eq_zero_left h))
  have he:2*⟪(x:V)+(y:V),-(y:V)⟫_ℝ / ‖(x:V)+(y:V)‖^2= -1:=by
    apply (div_eq_iff (pow_ne_zero 2 h0)).mpr
    rw [inner_neg_right,inner_add_left,real_inner_self_eq_norm_sq,hy,norm_add_sq_real,hx,hy]
    ring
  rw [he,neg_one_smul]
  abel

/-- Explicit formula for each rank-one reflection as an ambient operator. -/
theorem contactReflect_operator (z:V):
    (YauGap.Contacts.contactReflect z).toContinuousLinearEquiv.toContinuousLinearMap =
      1-(2/‖z‖^2) • InnerProductSpace.rankOne ℝ z z:=by
  apply ContinuousLinearMap.ext
  intro u
  change YauGap.Contacts.contactReflect z u=u-(2/‖z‖^2)• ((InnerProductSpace.rankOne ℝ z z) u)
  rw [YauGap.Contacts.contactReflect_apply]
  rw [InnerProductSpace.rankOne_apply,smul_smul]
  congr 1
  ring

/-- Smoothness as an ambient operator off the sole exceptional point.
This supplies local smooth sections for actual group convolution rather
than a hypothesis of smoothing. -/
theorem smoothSection_contDiffAt (y:V) {x:V} (hne:x≠-y):
    ContDiffAt ℝ ∞ (fun z=>stabilizerValue 0 (smoothSection y z)) x:=by
  have h0:x+y≠0:=fun h=>hne (eq_neg_of_add_eq_zero_left h)
  have hN:ContDiff ℝ ∞ (fun z:V=>‖z+y‖^2):=by
    simp_rw [←real_inner_self_eq_norm_sq]
    exact (contDiff_id.add contDiff_const).inner ℝ (contDiff_id.add contDiff_const)
  have hR:ContDiff ℝ ∞ (fun z:V=>InnerProductSpace.rankOne ℝ (z+y) (z+y)):=by
    let L : V →L[ℝ] (V →L[ℝ] (V →L[ℝ] V)) := InnerProductSpace.rankOne ℝ
    have hA : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=V) (F:=V →L[ℝ] (V →L[ℝ] V)) (n:=∞) L
    exact (hA.comp (contDiff_id.add contDiff_const)).clm_apply (contDiff_id.add contDiff_const)
  have hQ:ContDiffAt ℝ ∞ (fun z:V=>2/‖z+y‖^2) x:=
    contDiffAt_const.div hN.contDiffAt (pow_ne_zero _ (norm_ne_zero_iff.mpr h0))
  have he:(fun z=>stabilizerValue 0 (smoothSection y z))=
    fun z=>(1-(2/‖z+y‖^2) • InnerProductSpace.rankOne ℝ (z+y) (z+y)) *
      ((YauGap.Contacts.contactReflect y).toContinuousLinearEquiv.toContinuousLinearMap):=by
    funext z
    change ((YauGap.Contacts.contactReflect y).trans (YauGap.Contacts.contactReflect (z+y))).toContinuousLinearEquiv.toContinuousLinearMap=_
    rw [←contactReflect_operator]
    rfl
  rw [he]
  exact (contDiffAt_const.sub (hQ.smul hR.contDiffAt)).mul contDiffAt_const

end YauGap.Rotation
