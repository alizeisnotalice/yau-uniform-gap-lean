module

public import YauGap.Contacts.Calculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Smooth moving contact upper supports in the actual induced chart metric -/

@[expose] public noncomputable section

open Filter Set Function
open scoped ContDiff InnerProductSpace Topology BigOperators

namespace YauGap.Contacts

open Geometry

variable {n : ℕ}

def contactAffine (A : E n →L[ℝ] E n) (a b : E n) (z : E n) : E n :=
  b+A (z-a)

theorem contactAffine_apply (A : E n →L[ℝ] E n) (a b : E n) :
    contactAffine A a b a=b := by simp [contactAffine]

theorem contactAffine_smooth (A : E n →L[ℝ] E n) (a b : E n) :
    ContDiff ℝ ∞ (contactAffine A a b) :=
  contDiff_const.add (A.contDiff.comp (contDiff_id.sub contDiff_const))

theorem contactAffine_hasFDerivAt (A : E n →L[ℝ] E n) (a b z : E n) :
    HasFDerivAt (contactAffine A a b) A z := by
  have H := (A.hasFDerivAt (x:=z-a)).comp z ((hasFDerivAt_id z).sub_const a)
  change HasFDerivAt (fun z=>b + A (z-a)) A z
  simpa only [Function.comp_apply,id_eq,ContinuousLinearMap.comp_id] using H.const_add b

theorem localSecond_comp_affine {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E n→F} (A : E n→L[ℝ] E n) {a b : E n} (hf : ContDiffAt ℝ 2 f b)
    (u v : E n) :
    localSecond (f ∘ contactAffine A a b) a u v = localSecond f b (A u) (A v) := by
  let J := contactAffine A a b
  have hJa : J a=b := contactAffine_apply _ _ _
  have hJ : HasFDerivAt J A a := contactAffine_hasFDerivAt A a b a
  have heq : fderiv ℝ (f ∘ J) =ᶠ[𝓝 a] fun z => (fderiv ℝ f (J z)).comp A := by
    have hNear : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ 1 f (J z) := by
      apply hJ.continuousAt.tendsto.eventually
      rw [hJa]
      exact (hf.eventually (by decide)).mono fun z hz => hz.of_le (by decide)
    filter_upwards [hNear] with z hz
    rw [fderiv_comp z (hz.differentiableAt (by decide))
      (contactAffine_hasFDerivAt A a b z).differentiableAt,
      (contactAffine_hasFDerivAt A a b z).fderiv]
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) (J a) := by
    rw [hJa]
    exact (hf.fderiv_right (m:=1) (by decide)).differentiableAt_one
  have H := (hf'.hasFDerivAt.comp a hJ).clm_comp (hasFDerivAt_const (x:=a) A)
  have H' := congrArg (fun D : E n→L[ℝ] (E n→L[ℝ] F) => D u v) (heq.fderiv_eq.trans H.fderiv)
  change localSecond (f ∘ J) a u v =
    (fderiv ℝ f (J a)) 0 + localSecond f (J a) (A u) (A v) at H'
  rw [map_zero,zero_add,hJa] at H'
  exact H'

theorem localSecond_sub {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E n→F} {a : E n} (hf : ContDiffAt ℝ 2 f a) (hg : ContDiffAt ℝ 2 g a)
    (u v : E n) :
    localSecond (fun z=>f z-g z) a u v = localSecond f a u v-localSecond g a u v := by
  have hE : fderiv ℝ (fun z=>f z-g z) =ᶠ[𝓝 a] fun z=> fderiv ℝ f z-fderiv ℝ g z := by
    filter_upwards [hf.eventually (by decide),hg.eventually (by decide)] with z h₁ h₂
    exact ((h₁.differentiableAt (by decide)).hasFDerivAt.sub
      (h₂.differentiableAt (by decide)).hasFDerivAt).fderiv
  have H := ((hf.fderiv_right (m:=1) (by decide)).differentiableAt_one.hasFDerivAt.sub
    (hg.fderiv_right (m:=1) (by decide)).differentiableAt_one.hasFDerivAt).fderiv
  exact congrArg (fun D : E n→L[ℝ] E n→L[ℝ] F => D u v) (hE.fderiv_eq.trans H)

theorem localSecond_add {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E n→F} {a : E n} (hf : ContDiffAt ℝ 2 f a) (hg : ContDiffAt ℝ 2 g a)
    (u v : E n) :
    localSecond (fun z=>f z+g z) a u v = localSecond f a u v+localSecond g a u v := by
  have hE : fderiv ℝ (fun z=>f z+g z) =ᶠ[𝓝 a] fun z=> fderiv ℝ f z+fderiv ℝ g z := by
    filter_upwards [hf.eventually (by decide),hg.eventually (by decide)] with z h₁ h₂
    exact ((h₁.differentiableAt (by decide)).hasFDerivAt.add
      (h₂.differentiableAt (by decide)).hasFDerivAt).fderiv
  have H := ((hf.fderiv_right (m:=1) (by decide)).differentiableAt_one.hasFDerivAt.add
    (hg.fderiv_right (m:=1) (by decide)).differentiableAt_one.hasFDerivAt).fderiv
  exact congrArg (fun D : E n→L[ℝ] E n→L[ℝ] F => D u v) (hE.fderiv_eq.trans H)

def contactWeight (L : ℝ) (g : E n→ℝ) (z : E n) : ℝ := L*(1-(g z)^2)

theorem contactWeight_smooth (L : ℝ) {g : E n→ℝ} {b : E n}
    (hg : ContDiffAt ℝ ∞ g b) : ContDiffAt ℝ ∞ (contactWeight L g) b :=
  contDiffAt_const.mul (contDiffAt_const.sub (hg.pow 2))

theorem contactWeight_fderiv (L : ℝ) {g : E n→ℝ} {b : E n}
    (hg : DifferentiableAt ℝ g b) :
    fderiv ℝ (contactWeight L g) b = (-2*L*g b) • fderiv ℝ g b := by
  have H := (((hasFDerivAt_const (1:ℝ) b).sub (hg.hasFDerivAt.pow 2)).const_mul L).fderiv
  change fderiv ℝ (fun z => L*(1-(g z)^2)) b = _ at H ⊢
  rw [H]
  ext w
  simp
  ring

theorem contactWeight_second (L : ℝ) {g : E n→ℝ} {b : E n}
    (hg : ContDiffAt ℝ 2 g b) (u v : E n) :
    localSecond (contactWeight L g) b u v =
      -2*L*(fderiv ℝ g b u*fderiv ℝ g b v + g b*localSecond g b u v) := by
  have hE : fderiv ℝ (contactWeight L g) =ᶠ[𝓝 b] fun z => (-2*L*g z) • fderiv ℝ g z := by
    filter_upwards [hg.eventually (by decide)] with z hz
    exact contactWeight_fderiv L (hz.differentiableAt (by decide))
  have hG := (hg.differentiableAt (by decide)).hasFDerivAt
  have hG' := (hg.fderiv_right (m:=1) (by decide)).differentiableAt_one.hasFDerivAt
  have H := ((hG.const_mul (-2*L)).smul hG').fderiv
  have H' := congrArg (fun D : E n→L[ℝ] E n→L[ℝ] ℝ => D u v) (hE.fderiv_eq.trans H)
  dsimp only [localSecond]
  rw [H']
  simp [ContinuousLinearMap.smulRight_apply]
  ring

theorem localLaplacian_frame {X : E n→E (n+2)} {a : E n}
    (hI : Injective (fderiv ℝ X a)) (B : OrthonormalBasis (Fin n) ℝ (TangentAt X a))
    (f : E n→ℝ) :
    localLaplacian X f a = (∑ j,localSecond f a (frameInverse hI (B j)) (frameInverse hI (B j))) -
      fderiv ℝ f a (tangentCoordinate X a (contract X a X)) := by
  change contract X a f - _ = _
  rw [contract_frame_scalar hI B]
  rfl

theorem localLaplacian_contactWeight (L : ℝ) {Y : E n→E (n+2)} {b : E n}
    (hI : Injective (fderiv ℝ Y b))
    (B : OrthonormalBasis (Fin n) ℝ (TangentAt Y b))
    {g : E n→ℝ} (hg : ContDiffAt ℝ 2 g b) :
    localLaplacian Y (contactWeight L g) b =
      -2*L*(g b*localLaplacian Y g b +
        ∑ j, (fderiv ℝ g b (frameInverse hI (B j)))^2) := by
  rw [localLaplacian_frame hI B,localLaplacian_frame hI B,
    contactWeight_fderiv L (hg.differentiableAt (by decide))]
  simp_rw [contactWeight_second L hg, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← pow_two]
  simp
  ring

/-- The trace of the chart Hessian of the inclusion has the actual minimal
normal acceleration after subtracting the source Christoffel coordinate. -/
theorem minimal_acceleration {M : Set (E (n+2))} (hM : Hypersurface M)
    {U : Set (E n)} {X : E n→E (n+2)} (hX : Patch M U X) {a : E n}
    (ha : a∈U) :
    contract X a X - fderiv ℝ X a (tangentCoordinate X a (contract X a X)) =
      -(n:ℝ) • X a := by
  rw [fderiv_tangentCoordinate]
  change normalTrace X a = _
  rw [← inclusionLaplacian_eq_normalTrace]
  have hS : ∀ᶠ z in 𝓝 a, ‖X z‖=1 := by
    filter_upwards [hX.1.mem_nhds ha] with z hz
    obtain ⟨V,hV,hEq⟩ := hX.2.2.2.2
    have H : X z∈X '' U := ⟨z,hz,rfl⟩
    rw [hEq] at H
    exact hM.2.2.1 _ H.1
  have hD := (hX.2.1.contDiffAt (hX.1.mem_nhds ha)).of_le (show (2:ℕ∞ω)≤∞ by simp)
  have hCurv : sphericalMeanCurvature X a = 0 := by
    rw [sphericalMeanCurvature_eq_projected_normalTrace]
    exact hM.2.2.2.2 U X hX a ha
  exact (sphericalMeanCurvature_eq_zero_iff hD hS (hX.2.2.1 a ha)).mp hCurv

end YauGap.Contacts

@[expose] public noncomputable section

open Filter Set Function
open scoped ContDiff InnerProductSpace Topology BigOperators

namespace YauGap.Contacts

open Geometry

variable {n : ℕ}

def contactGradientSq (X : E n→E (n+2)) (a : E n) (f : E n→ℝ) : ℝ :=
  ∑ i, ∑ j, (metric X a)⁻¹ i j *
    (fderiv ℝ f a (coordinateVector i))*(fderiv ℝ f a (coordinateVector j))

theorem contactGradientSq_frame {X : E n→E (n+2)} {a : E n}
    (hI : Injective (fderiv ℝ X a))
    (B : OrthonormalBasis (Fin n) ℝ (TangentAt X a)) (f : E n→ℝ) :
    contactGradientSq X a f = ∑ j,(fderiv ℝ f a (frameInverse hI (B j)))^2 := by
  let D := fderiv ℝ f a
  let A : E n→ₗ[ℝ] E n→ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun u v => D u * D v)
    (by intros; simp [add_mul])
    (by intros; simp [mul_assoc])
    (by intros; simp [mul_add])
    (by intros; simp; ring)
  have H := metricTrace_frame_scalar hI B A
  change (∑ i,∑ j,(metric X a)⁻¹ i j • (D (coordinateVector i)*D (coordinateVector j))) =
      ∑ j,D (frameInverse hI (B j))*D (frameInverse hI (B j)) at H
  simp_rw [smul_eq_mul,←mul_assoc,←pow_two] at H
  exact H

theorem logChord_gradient_unit {z : E (n+2)} (hz : z≠0) (u : E (n+2)) :
    fderiv ℝ logChord z u = ⟪‖z‖⁻¹ • z,u⟫_ℝ / ‖z‖ := by
  rw [logChord_fderiv_apply hz,real_inner_smul_left]
  ring

theorem logChord_position {x y : E (n+2)} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hne : x≠y) : fderiv ℝ logChord (x-y) x=1/2 ∧
      fderiv ℝ logChord (x-y) y= -1/2 := by
  have hr := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have H := chordUnit_inner hx hy hne
  rw [logChord_gradient_unit (sub_ne_zero.mpr hne),logChord_gradient_unit (sub_ne_zero.mpr hne)]
  change ⟪chordUnit x y,x⟫_ℝ/‖x-y‖=1/2 ∧ ⟪chordUnit x y,y⟫_ℝ/‖x-y‖= -1/2
  rw [H.1,H.2]
  constructor <;> field_simp

theorem logChord_basis_energy {X : E n→E (n+2)} {a : E n}
    (B : OrthonormalBasis (Fin n) ℝ (TangentAt X a)) {z : E (n+2)} (hz : z≠0) :
    ∑ j,(fderiv ℝ logChord z (B j : E (n+2)))^2 =
      ‖tangentProjection X a (‖z‖⁻¹ • z)‖^2/‖z‖^2 := by
  simp_rw [logChord_gradient_unit hz, div_pow,← real_inner_comm (‖z‖⁻¹ • z)]
  rw [← Finset.sum_div,sum_projection_inner_sq]
  rfl

/-- The exact first variation of the true target minimizer. -/
theorem contact_stationarity {Y : E n→E (n+2)} {b : E n} {x : E (n+2)}
    {K : E n→ℝ} (hY : DifferentiableAt ℝ Y b) (hK : DifferentiableAt ℝ K b)
    (hne : x≠Y b)
    (hmin : IsLocalMin (fun z => logChord (x-Y z)+K z) b) :
    ∀ u, fderiv ℝ K b u = fderiv ℝ logChord (x-Y b) (fderiv ℝ Y b u) := by
  intro u
  have H := (((logChord_smooth (sub_ne_zero.mpr hne)).differentiableAt (by simp)).hasFDerivAt.comp b
    ((hasFDerivAt_const x b).sub hY.hasFDerivAt)).add hK.hasFDerivAt
  have H' := congrArg (fun D : E n→L[ℝ] ℝ => D u) (hmin.hasFDerivAt_eq_zero H)
  change fderiv ℝ logChord (x-Y b) (0-(fderiv ℝ Y b) u)+fderiv ℝ K b u=0 at H'
  rw [zero_sub,map_neg] at H'
  linarith

/-- The unfavorable part of the scalar target weight is controlled exactly
by the tangential target projection of the chord, using the stationarity
equations and the true chart Laplacian of v. -/
theorem contact_weight_laplace_bound {Y : E n→E (n+2)} {b : E n} {x : E (n+2)}
    (hJ : Injective (fderiv ℝ Y b))
    (B : OrthonormalBasis (Fin n) ℝ (TangentAt Y b))
    {g : E n→ℝ} (hg : ContDiffAt ℝ 2 g b) {L C₃ : ℝ} (hL : 0<L) (hC : 0≤C₃)
    (hgb : 0≤g b) (hgb' : g b≤1) (hLap : -C₃≤localLaplacian Y g b)
    (hne : x≠Y b)
    (hstat : ∀ u, fderiv ℝ (contactWeight L g) b u =
        fderiv ℝ logChord (x-Y b) (fderiv ℝ Y b u)) :
    localLaplacian Y (contactWeight L g) b ≤
      2*L*C₃ - ‖tangentProjection Y b (chordUnit x (Y b))‖^2/(2*L*‖x-Y b‖^2) := by
  let G := ∑ j,(fderiv ℝ g b (frameInverse hJ (B j)))^2
  let q := ‖tangentProjection Y b (chordUnit x (Y b))‖
  let r := ‖x-Y b‖
  have hr : 0<r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hG : 0≤G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hK : (∑ j,(fderiv ℝ (contactWeight L g) b (frameInverse hJ (B j)))^2) =
      (2*L)^2*(g b)^2*G := by
    rw [contactWeight_fderiv L (hg.differentiableAt (by decide))]
    dsimp only [G]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp
    ring
  have hQ : q^2/r^2 = (2*L)^2*(g b)^2*G := by
    rw [← hK]
    simp_rw [hstat,frameInverse_mem hJ]
    exact (logChord_basis_energy B (sub_ne_zero.mpr hne)).symm
  have hgb2 : (g b)^2≤1 := by nlinarith only [hgb,hgb',mul_nonneg hgb (sub_nonneg.mpr hgb')]
  have hbudget : q^2/(2*L*r^2) ≤ 2*L*G := by
    have h := mul_le_mul_of_nonneg_right hgb2 (show 0≤(2*L)^2*G by positivity)
    have H : q^2/r^2 ≤ (2*L)^2*G := by nlinarith only [h,hQ]
    calc
      _ = (q^2/r^2)/(2*L) := by ring
      _ ≤ ((2*L)^2*G)/(2*L) := div_le_div_of_nonneg_right H (by positivity)
      _ = _ := by field_simp <;> ring
  have hl : -(g b*C₃) ≤ g b*localLaplacian Y g b := by
    have h := mul_le_mul_of_nonneg_left hLap hgb
    linarith
  have hl' := mul_le_mul_of_nonneg_right hgb' hC
  rw [localLaplacian_contactWeight L hJ B hg]
  change -2*L*(g b*localLaplacian Y g b+G) ≤ 2*L*C₃-q^2/(2*L*r^2)
  have hh := mul_le_mul_of_nonneg_left (show -C₃≤g b*localLaplacian Y g b by linarith) (show 0≤2*L by positivity)
  nlinarith only [hh,hbudget]

end YauGap.Contacts

@[expose] public noncomputable section

open Filter Set Function
open scoped ContDiff InnerProductSpace Topology BigOperators

namespace YauGap.Contacts

open Geometry

variable {n : ℕ}

theorem localSecond_smul_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E n→F) (a u v : E n) (c : ℝ) :
    localSecond f a (c • u) (c • v) = c^2 • localSecond f a u v := by
  unfold localSecond
  simp [map_smul,smul_smul,pow_two]

/-- Moving the minimizing contact with the optimal coupled tangent frames.
The target's affine parameter acceleration cancels exactly by stationarity,
so only the actual minimal mean accelerations remain. -/
theorem moving_contact_jet {M M' : Set (E (n+2))}
    (hM : Hypersurface M) (hM' : Hypersurface M') (hn : 0<n)
    {U V : Set (E n)} {X Y : E n→E (n+2)}
    (hX : Patch M' U X) (hY : Patch M V Y) {a b : E n} (ha : a∈U) (hb : b∈V)
    {g : E n→ℝ} (hg : ContDiffAt ℝ ∞ g b)
    {L C₃ : ℝ} (hL : 0<L) (hC : 0≤C₃)
    (hgb : 0≤g b) (hgb' : g b≤1) (hLap : -C₃≤localLaplacian Y g b)
    (hne : X a≠Y b) (hr : ‖X a-Y b‖≤1)
    (hmin : IsLocalMin (fun z => logChord (X a-Y z)+contactWeight L g z) b) :
    ∃ J : E n→E n, Continuous J ∧ J a=b ∧
      let F := fun z=>logChord (X z-Y (J z))+contactWeight L g (J z)
      ContDiffAt ℝ ∞ F a ∧
      localLaplacian X F a ≤ 1+2*L*C₃ - contactCoercivity n L*contactGradientSq X a F := by
  let x := X a
  let y := Y b
  let r := ‖x-y‖
  let e := chordUnit x y
  let R := contactReflect e
  let q := ‖tangentProjection Y b e‖
  let p := ‖tangentProjection X a e‖
  let K := contactWeight L g
  let D := fderiv ℝ logChord (x-y)
  have hR : 0<r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hX₁ := hX.2.1.contDiffAt (hX.1.mem_nhds ha)
  have hY₁ := hY.2.1.contDiffAt (hY.1.mem_nhds hb)
  have hI := hX.2.2.1 a ha
  have hJ := hY.2.2.1 b hb
  have hS : ∀ᶠ z in 𝓝 a, ‖X z‖=1 := by
    obtain ⟨W,_,hW⟩ := hX.2.2.2.2
    filter_upwards [hX.1.mem_nhds ha] with z hz
    have H : X z∈X '' U := ⟨z,hz,rfl⟩
    rw [hW] at H
    exact hM'.2.2.1 _ H.1
  have hT : ∀ᶠ z in 𝓝 b, ‖Y z‖=1 := by
    obtain ⟨W,_,hW⟩ := hY.2.2.2.2
    filter_upwards [hY.1.mem_nhds hb] with z hz
    have H : Y z∈Y '' V := ⟨z,hz,rfl⟩
    rw [hW] at H
    exact hM.2.2.1 _ H.1
  have hK := contactWeight_smooth L hg
  have hstat : ∀ u, fderiv ℝ K b u = D (fderiv ℝ Y b u) :=
    contact_stationarity (hY₁.differentiableAt (by simp)) (hK.differentiableAt (by simp)) hne hmin
  obtain ⟨B⟩ := coupled_contact_frame hn hL (hX₁.differentiableAt (by simp))
    hS hI (hY₁.differentiableAt (by simp)) hT hJ hne hr
  let ell := B.ell
  let A := ell • frameMatch hJ B.source B.target
  let J := contactAffine A a b
  let U₀ (j : Fin n) := frameInverse hI (B.source j)
  let V₀ (j : Fin n) := frameInverse hJ (B.target j)
  have hJa : J a=b := contactAffine_apply _ _ _
  have hJD : HasFDerivAt J A a := contactAffine_hasFDerivAt A a b a
  have hJs : ContDiff ℝ ∞ J := contactAffine_smooth A a b
  have hAU (j : Fin n) : A (U₀ j)=ell • V₀ j := by
    change ell • frameMatch hJ B.source B.target (frameInverse hI (B.source j))=_
    rw [frameMatch_apply hI hJ]
  have hDU (j : Fin n) : fderiv ℝ X a (U₀ j)=B.source j := frameInverse_mem hI _
  have hDV (j : Fin n) : fderiv ℝ Y b (V₀ j)=B.target j := frameInverse_mem hJ _
  let Z := fun z=>X z-Y (J z)
  let F := fun z=>logChord (Z z)+K (J z)
  have hZa : Z a=x-y := by simp only [Z,hJa,x,y]
  have hYJ : ContDiffAt ℝ ∞ (Y ∘ J) a := by
    apply ContDiffAt.comp a _ hJs.contDiffAt
    rwa [hJa]
  have hKJ : ContDiffAt ℝ ∞ (K ∘ J) a := by
    apply ContDiffAt.comp a _ hJs.contDiffAt
    rwa [hJa]
  have hZ : ContDiffAt ℝ ∞ Z a := hX₁.sub hYJ
  have hLog : ContDiffAt ℝ ∞ logChord (Z a) := by
    rw [hZa]
    exact logChord_smooth (sub_ne_zero.mpr hne)
  have hF : ContDiffAt ℝ ∞ F a := (hLog.comp a hZ).add hKJ
  have hDYJ : fderiv ℝ (Y ∘ J) a = (fderiv ℝ Y b).comp A := by
    have hD : DifferentiableAt ℝ Y (J a) := by rw [hJa]; exact hY₁.differentiableAt (by simp)
    rw [fderiv_comp a hD hJD.differentiableAt,hJD.fderiv,hJa]
  have hDKJ : fderiv ℝ (K ∘ J) a = (fderiv ℝ K b).comp A := by
    have hD : DifferentiableAt ℝ K (J a) := by rw [hJa]; exact hK.differentiableAt (by simp)
    rw [fderiv_comp a hD hJD.differentiableAt,hJD.fderiv,hJa]
  have hDZ : fderiv ℝ Z a = fderiv ℝ X a - (fderiv ℝ Y b).comp A := by
    have H := ((hX₁.differentiableAt (by simp)).hasFDerivAt.sub
      (hYJ.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ Z a = _ at H
    rw [hDYJ] at H
    exact H
  have hDF (u : E n) : fderiv ℝ F a u = D (fderiv ℝ X a u) := by
    have H := (((hLog.differentiableAt (by simp)).hasFDerivAt.comp a
        (hZ.differentiableAt (by simp)).hasFDerivAt).add
        (hKJ.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ F a = _ at H
    rw [H,hDZ,hDKJ,hZa]
    change D ((fderiv ℝ X a) u-(fderiv ℝ Y b) (A u))+(fderiv ℝ K b) (A u)=_
    rw [map_sub,hstat]
    ring
  have hGrad : contactGradientSq X a F=p^2/r^2 := by
    rw [contactGradientSq_frame hI B.source]
    change (∑ j, (fderiv ℝ F a (U₀ j))^2)=_
    simp_rw [hDF,hDU]
    exact logChord_basis_energy B.source (sub_ne_zero.mpr hne)
  have hZvel (j : Fin n) : fderiv ℝ Z a (U₀ j) =
      (B.source j:E (n+2))-ell • (B.target j:E (n+2)) := by
    rw [hDZ]
    change fderiv ℝ X a (U₀ j) - fderiv ℝ Y b (A (U₀ j))=_
    rw [hDU,hAU,map_smul,hDV]
  have hZsec (j : Fin n) : localSecond Z a (U₀ j) (U₀ j) =
      localSecond X a (U₀ j) (U₀ j) - ell^2 • localSecond Y b (V₀ j) (V₀ j) := by
    have H := localSecond_sub (hX₁.of_le (by simp : (2:ℕ∞ω)≤∞))
      (hYJ.of_le (by simp : (2:ℕ∞ω)≤∞)) (U₀ j) (U₀ j)
    change localSecond Z a (U₀ j) (U₀ j)=_ at H
    rw [H,localSecond_comp_affine A (hY₁.of_le (by simp)) (U₀ j) (U₀ j),hAU,
      localSecond_smul_smul]
  have hKsec (j : Fin n) : localSecond (K ∘ J) a (U₀ j) (U₀ j) =
      ell^2*localSecond K b (V₀ j) (V₀ j) := by
    change localSecond (K ∘ contactAffine A a b) a (U₀ j) (U₀ j)=_
    rw [localSecond_comp_affine A (hK.of_le (by simp)),hAU,localSecond_smul_smul,smul_eq_mul]
  let W (j : Fin n) : E (n+2) := (B.source j:E (n+2))-ell • (B.target j:E (n+2))
  have hFsec (j : Fin n) :
      localSecond F a (U₀ j) (U₀ j) =
      ⟪W j,R (W j)⟫_ℝ/r^2 + D (localSecond X a (U₀ j) (U₀ j)) -
        ell^2*D (localSecond Y b (V₀ j) (V₀ j)) + ell^2*localSecond K b (V₀ j) (V₀ j) := by
    have hLZ : ContDiffAt ℝ 2 (logChord ∘ Z) a := (hLog.comp a hZ).of_le (by simp)
    have H := localSecond_add hLZ (hKJ.of_le (by simp)) (U₀ j) (U₀ j)
    change localSecond F a (U₀ j) (U₀ j)=_ at H
    rw [H,localSecond_comp_ambient (hZ.of_le (by simp)) (hLog.of_le (by simp)),
      hZa,hZvel,hZsec,hKsec,logChord_second_reflection (sub_ne_zero.mpr hne)]
    change ⟪W j,R (W j)⟫_ℝ/r^2 +
      D (localSecond X a (U₀ j) (U₀ j) - ell^2 • localSecond Y b (V₀ j) (V₀ j)) +
      ell^2*localSecond K b (V₀ j) (V₀ j) = _
    simp [map_sub,map_smul]
    ring
  let SX := contract X a X
  let SY := contract Y b Y
  let a₀ := tangentCoordinate X a SX
  let b₀ := tangentCoordinate Y b SY
  have hLapF : localLaplacian X F a =
      (∑ j,⟪W j,R (W j)⟫_ℝ)/r^2 + D SX - ell^2*D SY +
        ell^2*contract Y b K - D (fderiv ℝ X a a₀) := by
    rw [localLaplacian_frame hI B.source,hDF]
    change (∑ j,localSecond F a (U₀ j) (U₀ j))-D (fderiv ℝ X a a₀)=_
    simp_rw [hFsec,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [Finset.sum_add_distrib,← Finset.sum_div,←Finset.mul_sum,←Finset.mul_sum,←map_sum,←map_sum]
    rw [← contract_frame_vector hI B.source,← contract_frame_vector hJ B.target,
      ← contract_frame_scalar hJ B.target]
  have hAX := congrArg D (minimal_acceleration hM' hX ha)
  have hAY := congrArg D (minimal_acceleration hM hY hb)
  change D (SX-(fderiv ℝ X a) a₀)=D (-(n:ℝ) • x) at hAX
  change D (SY-(fderiv ℝ Y b) b₀)=D (-(n:ℝ) • y) at hAY
  rw [map_sub,map_smul,smul_eq_mul] at hAX hAY
  have hPos := logChord_position hS.self_of_nhds hT.self_of_nhds hne
  change D x=1/2 ∧ D y= -1/2 at hPos
  have hLapK : localLaplacian Y K b=contract Y b K-D (fderiv ℝ Y b b₀) := by
    change contract Y b K-fderiv ℝ K b b₀=_
    rw [hstat]
  have hExact : localLaplacian X F a =
      (∑ j,⟪W j,R (W j)⟫_ℝ)/r^2 -(n:ℝ)*(1+ell^2)/2+ell^2*localLaplacian Y K b := by
    rw [hLapF,hLapK]
    rw [hPos.1] at hAX
    rw [hPos.2] at hAY
    have H := congrArg (fun t:ℝ=>ell^2*t) hAY
    nlinarith only [hAX,H]
  have hkBound := contact_weight_laplace_bound hJ B.target (hg.of_le (by simp)) hL hC hgb hgb' hLap hne hstat
  change localLaplacian Y K b ≤ 2*L*C₃-q^2/(2*L*r^2) at hkBound
  have hEll : 0≤ell ∧ ell≤1 := B.ell_range
  have hEll2 : ell^2≤1 := by nlinarith only [hEll.2,hEll.1,mul_nonneg hEll.1 (sub_nonneg.mpr hEll.2)]
  have hEllBound := mul_le_mul_of_nonneg_left hkBound (sq_nonneg ell)
  have hWeight := mul_le_mul_of_nonneg_right hEll2 (show 0≤2*L*C₃ by positivity)
  have hNormal : 0≤ (n:ℝ)*(1+ell^2)/2 := by positivity
  have hCo := B.numerator_bound
  change (∑ j,⟪W j,R (W j)⟫_ℝ)-ell^2*q^2/(2*L) ≤ r^2-contactCoercivity (n:ℝ) L*p^2 at hCo
  have hCo' := div_le_div_of_nonneg_right hCo (sq_nonneg r)
  have hCo'' : (∑ j,⟪W j,R (W j)⟫_ℝ)/r^2 - ell^2*(q^2/(2*L*r^2)) ≤
      1-contactCoercivity (n:ℝ) L*(p^2/r^2) := by
    convert hCo' using 1
    · ring
    · field_simp <;> ring
  refine ⟨J,hJs.continuous,hJa,hF,?_⟩
  change localLaplacian X F a ≤ 1+2*L*C₃-contactCoercivity (n:ℝ) L*contactGradientSq X a F
  rw [hGrad,hExact]
  nlinarith only [hCo'',hEllBound,hWeight,hNormal]

end YauGap.Contacts

@[expose] public noncomputable section

open Filter Set Function Metric
open scoped ContDiff InnerProductSpace Topology BigOperators

namespace YauGap.Contacts

open Geometry

variable {n : ℕ}

theorem log_cost (v : E (n+2)→ℝ) (L : ℝ) (x y : E (n+2))
    (h : 0<cost v L x y) :
    Real.log (cost v L x y) = logChord (x-y)+L*(1-(v y)^2) := by
  have hxy : dist x y≠0 := by
    intro H
    rw [cost,H,zero_mul] at h
    exact lt_irrefl _ h
  rw [cost,Real.log_mul hxy (Real.exp_ne_zero _),Real.log_exp,logChord_eq,dist_eq_norm]

theorem continuous_distance {M : Set (E (n+2))} {v : E (n+2)→ℝ} {L : ℝ}
    (hM : IsCompact M) (hv : ContinuousOn v M) (hne : (competitors M v).Nonempty)
    (hL : 0≤L) : Continuous (distance M v L) := by
  let K : NNReal := ⟨Real.exp L,(Real.exp_pos L).le⟩
  have h : LipschitzWith K (distance M v L) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    exact distance_lipschitz hM hv hne hL x y
  exact h.continuous

/-- The actual upper-support statement in Lemma 4.4 for every interior
minimizer of the weighted distance of chord length at most one. All
pointwise geometric hypotheses are on the original smooth hypersurface
and the possibly rotated evaluation hypersurface, not on an assumed
auxiliary smooth upper support. -/
theorem weighted_distance_upper_support {M M' : Set (E (n+2))}
    (hM : Hypersurface M) (hM' : Hypersurface M') (hn : 0<n)
    (v : E (n+2)→ℝ) (hv : ContinuousOn v M)
    (hBounds : ∀ y∈M, 0≤v y ∧ v y≤1)
    {L C₃ : ℝ} (hL : 0<L) (hC : 0≤C₃)
    (hSmooth : ∀ (V : Set (E n)) (Y : E n→E (n+2)), Patch M V Y →
      ∀ b∈V, 0<v (Y b) → ContDiffAt ℝ ∞ (v ∘ Y) b)
    (hLap : ∀ (V : Set (E n)) (Y : E n→E (n+2)), Patch M V Y →
      ∀ b∈V, 0<v (Y b) → -C₃≤localLaplacian Y (v ∘ Y) b)
    {U : Set (E n)} {X : E n→E (n+2)} (hX : Patch M' U X) {a : E n} (ha : a∈U)
    {y : E (n+2)} (hy : y∈M) (hyRim : 1/4<v y)
    (hyD : distance M v L (X a)=cost v L (X a) y)
    (hD : 0<distance M v L (X a)) (hChord : dist (X a) y≤1) :
    ∃ F : E n→ℝ, ContDiffAt ℝ ∞ F a ∧ F a=Real.log (distance M v L (X a)) ∧
      (∀ᶠ z in 𝓝 a, Real.log (distance M v L (X z)) ≤ F z) ∧
      contract X a F - fderiv ℝ F a (tangentCoordinate X a (contract X a X)) ≤
        1+2*L*C₃-contactCoercivity n L*contactGradientSq X a F := by
  let x := X a
  have hyK : y∈competitors M v := ⟨hy,hyRim.le⟩
  have hNonempty : (competitors M v).Nonempty := ⟨y,hyK⟩
  have hCost (x' y' : E (n+2)) (hy' : y'∈competitors M v) :
      distance M v L x' ≤ cost v L x' y' := by
    obtain ⟨t,ht,he,hm⟩ := minimum hM.1 hv hNonempty L x'
    rw [he]
    exact hm _ hy'
  obtain ⟨V,Y,hY,b,hb,hby⟩ := hM.2.2.2.1 y hy
  let g := v ∘ Y
  have hgb : g b=v y := congrArg v hby
  have hgbpos : 0<g b := by rw [hgb]; linarith only [hyRim]
  have hgs : ContDiffAt ℝ ∞ g b := hSmooth V Y hY b hb hgbpos
  have hgl : -C₃≤localLaplacian Y g b := hLap V Y hY b hb hgbpos
  have hgb' : g b≤1 := by rw [hgb]; exact (hBounds y hy).2
  have hDy : 0<cost v L x y := hyD ▸ hD
  have hne : X a≠Y b := by
    intro H
    rw [hby] at H
    rw [cost,show dist x y=0 from dist_eq_zero.mpr H,zero_mul] at hDy
    exact lt_irrefl _ hDy
  have hChord' : ‖X a-Y b‖≤1 := by rw [hby,←dist_eq_norm]; exact hChord
  have hNear : ∀ᶠ z in 𝓝 b, Y z∈competitors M v := by
    have hR : ∀ᶠ z in 𝓝 b, (1/4:ℝ) < g z := by
      apply hgs.continuousAt.tendsto.eventually
      exact Ioi_mem_nhds (hgb.symm ▸ hyRim)
    obtain ⟨O,_,hO⟩ := hY.2.2.2.2
    filter_upwards [hY.1.mem_nhds hb,hR] with z hz hp
    have H : Y z∈Y '' V := ⟨z,hz,rfl⟩
    rw [hO] at H
    exact ⟨H.1,hp.le⟩
  have hmin : IsLocalMin (fun z=>logChord (X a-Y z)+contactWeight L g z) b := by
    filter_upwards [hNear] with z hz
    have hzCost := hCost x (Y z) hz
    have hzcPos : 0<cost v L x (Y z) := hD.trans_le hzCost
    have hlog := Real.log_le_log hD hzCost
    rw [hyD,log_cost v L x y hDy,log_cost v L x (Y z) hzcPos] at hlog
    change logChord (x-Y b)+L*(1-(v (Y b))^2) ≤
      logChord (x-Y z)+L*(1-(v (Y z))^2)
    rw [hby]
    exact hlog
  obtain ⟨J,hJ,hJb,hF,hbound⟩ := moving_contact_jet hM hM' hn hX hY ha hb hgs hL hC
    hgbpos.le hgb' hgl hne hChord' hmin
  let F := fun z => logChord (X z-Y (J z))+contactWeight L g (J z)
  have hFa : F a=Real.log (distance M v L (X a)) := by
    rw [hyD,log_cost v L x y hDy]
    change logChord (x-Y (J a))+L*(1-(v (Y (J a)))^2) = _
    rw [hJb,hby]
  have hNearJ : ∀ᶠ z in 𝓝 a, Y (J z)∈competitors M v := by
    have H := hJ.continuousAt (x:=a)
    rw [ContinuousAt,hJb] at H
    exact H.eventually hNear
  have hDnear : ∀ᶠ z in 𝓝 a, 0<distance M v L (X z) := by
    have H := (continuous_distance hM.1 hv hNonempty hL.le).continuousAt.comp
      ((hX.2.1.contDiffAt (hX.1.mem_nhds ha)).continuousAt)
    exact H.tendsto.eventually (Ioi_mem_nhds hD)
  have hDom : ∀ᶠ z in 𝓝 a, Real.log (distance M v L (X z)) ≤ F z := by
    filter_upwards [hNearJ,hDnear] with z hz hDz
    have hcz := hCost (X z) (Y (J z)) hz
    have H := Real.log_le_log hDz hcz
    rw [log_cost v L _ _ (hDz.trans_le hcz)] at H
    exact H
  refine ⟨F,hF,hFa,hDom,?_⟩
  change localLaplacian X F a ≤ _
  exact hbound


/-- Corollary 4.5 with the actual smooth upper support on each evaluation
chart, using a single weight threshold and the true same-center exclusions.
The evaluation surface can be arbitrary minimal (hence in particular any
rotation); only the specified distance hypotheses at that center are used. -/
theorem admissible_contact_upper_support {M M' : Set (E (n+2))}
    (hM : Hypersurface M) (hM' : Hypersurface M') (hn : 0<n)
    (v : E (n+2)→ℝ) (hv : ContinuousOn v M)
    (hBounds : ∀ y∈M, 0≤v y ∧ v y≤1)
    {C₃ : ℝ} (hC₃ : 0≤C₃)
    (hSmooth : ∀ (V : Set (E n)) (Y : E n→E (n+2)), Patch M V Y →
      ∀ b∈V, 0<v (Y b) → ContDiffAt ℝ ∞ (v ∘ Y) b)
    (hLap : ∀ (V : Set (E n)) (Y : E n→E (n+2)), Patch M V Y →
      ∀ b∈V, 0<v (Y b) → -C₃≤localLaplacian Y (v ∘ Y) b)
    {c C : ℝ} (hc : 0<c) (hC : 0<C) :
    ∃ L₀ : ℝ, 0<L₀ ∧ ∀ L≥L₀, ∀ (U : Set (E n)) (X : E n→E (n+2)),
      Patch M' U X → ∀ a∈U, ∀ d : ℝ, 0<d →
      (∀ y∈M, 0<v y → c*d≤dist (X a) y) →
      (∃ z∈M, 1/2≤v z ∧ dist (X a) z≤C*d) →
      d < 1/(C*Real.exp (3*L/4)) →
      c*d≤distance M v L (X a) ∧ distance M v L (X a)≤C*Real.exp (3*L/4)*d ∧
      (∃ F : E n→ℝ, ContDiffAt ℝ ∞ F a ∧ F a=Real.log (distance M v L (X a)) ∧
        (∀ᶠ z in 𝓝 a, Real.log (distance M v L (X z))≤F z) ∧
        contract X a F-fderiv ℝ F a (tangentCoordinate X a (contract X a X))≤
          1+2*L*C₃-contactCoercivity n L*contactGradientSq X a F) := by
  obtain ⟨L₀,hL₀,h⟩ := admissible_contacts (X:=E (n+2)) hc hC
  refine ⟨L₀,hL₀,?_⟩
  intro L hL U X hX a ha d hd hfar hnear hsmall
  obtain ⟨⟨y,hy,he⟩,hlo,hup,hrim⟩ :=
    h L hL M v (X a) d hM.1 hv (fun y hy => (hBounds y hy).2) hd hfar hnear
  obtain ⟨hinter,hlen,hshort⟩ := hrim y hy he
  refine ⟨hlo,hup,?_⟩
  exact weighted_distance_upper_support hM hM' hn v hv hBounds (hL₀.trans_le hL)
    hC₃ hSmooth hLap hX ha hy.1 hinter he ((mul_pos hc hd).trans_le hlo)
    (hshort 1 hsmall).le

end YauGap.Contacts
