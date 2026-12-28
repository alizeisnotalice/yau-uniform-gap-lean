module

public import YauGap.Contacts.Reflection
public import YauGap.Geometry.Compatibility
public import YauGap.Geometry.ReillyTrace

/-! # Genuine coupled orthonormal tangent frames at a spherical chord -/

@[expose] public noncomputable section

open Filter Function Set
open scoped InnerProductSpace BigOperators Topology ContDiff

namespace YauGap.Contacts

open Geometry

variable {n : ℕ}

abbrev TangentAt (X : E n → E (n+2)) (a : E n) :=
  LinearMap.range (fderiv ℝ X a).toLinearMap

theorem tangent_mem_iff_normal {X : E n → E (n+2)} {a : E n}
    (hX : DifferentiableAt ℝ X a) (hS : ∀ᶠ z in 𝓝 a, ‖X z‖=1)
    (hI : Injective (fderiv ℝ X a)) {ν : E (n+2)} (hν : ‖ν‖=1)
    (hN : ν ∈ sphericalNormalSpace X a) {w : E (n+2)} :
    w ∈ TangentAt X a ↔ ⟪X a,w⟫_ℝ=0 ∧ ⟪ν,w⟫_ℝ=0 := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨inner_position_derivative_eq_zero hX hS u,
      (Submodule.mem_orthogonal' _ _).mp hN.1 _ ⟨u,rfl⟩⟩
  · rintro ⟨hx,hn⟩
    have H := sphereTangent_decompose hX hS hI hν hN (by rwa [real_inner_comm])
    rw [hn,zero_smul,add_zero] at H
    exact H ▸ Submodule.starProjection_apply_mem (TangentAt X a) w

theorem tangent_projection_norm_sq {X : E n → E (n+2)} {a : E n}
    (hX : DifferentiableAt ℝ X a) (hS : ∀ᶠ z in 𝓝 a, ‖X z‖=1)
    (hI : Injective (fderiv ℝ X a)) {ν : E (n+2)} (hν : ‖ν‖=1)
    (hN : ν ∈ sphericalNormalSpace X a) {w : E (n+2)} (hw : ⟪X a,w⟫_ℝ=0) :
    ‖tangentProjection X a w‖^2 = ‖w‖^2-⟪ν,w⟫_ℝ^2 := by
  have H := sphereTangent_decompose hX hS hI hν hN (by rwa [real_inner_comm])
  have Heq : tangentProjection X a w = w-⟪ν,w⟫_ℝ • ν := by
    exact eq_sub_of_add_eq H.symm
  rw [Heq,norm_sq_orthogonal_sub hν]

theorem tangent_frame_exists {X : E n → E (n+2)} {a : E n}
    (hI : Injective (fderiv ℝ X a)) : Nonempty (OrthonormalBasis (Fin n) ℝ (TangentAt X a)) := by
  let P := TangentAt X a
  have hr : Module.finrank ℝ P = n := (LinearMap.finrank_range_of_inj hI).trans finrank_euclideanSpace_fin
  exact ⟨(stdOrthonormalBasis ℝ P).reindex (finCongr hr)⟩

theorem contactReflect_scale {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (w : V) {c : ℝ} (hc : c≠0) :
    contactReflect (c • w) = contactReflect w := by
  exact congrArg (fun P : Submodule ℝ V => Pᗮ.reflection)
    (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc) w)

/-- All chord data, with the actual ambient unit chord and normalized
projection to the tangent sphere at the first endpoint. -/
def chordUnit (x y : E (n+2)) : E (n+2) := ‖x-y‖⁻¹ • (x-y)
def chordGamma (x y : E (n+2)) : ℝ := Real.sqrt (1-‖x-y‖^2/4)
def chordTangent (x y : E (n+2)) : E (n+2) :=
  (chordGamma x y)⁻¹ • (chordUnit x y-(‖x-y‖/2) • x)

theorem chordUnit_norm {x y : E (n+2)} (hxy : x≠y) : ‖chordUnit x y‖=1 := by
  rw [chordUnit,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))]

theorem chordUnit_inner {x y : E (n+2)}
    (hx : ‖x‖=1) (hy : ‖y‖=1) (hxy : x≠y) :
    ⟪chordUnit x y,x⟫_ℝ=‖x-y‖/2 ∧ ⟪chordUnit x y,y⟫_ℝ= -‖x-y‖/2 := by
  have hr : 0<‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hsq : ‖x-y‖^2 = 2-2*⟪x,y⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx,hy,real_inner_comm y x]
    ring
  constructor
  · rw [chordUnit,real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,hx,
      real_inner_comm x y,one_pow]
    field_simp
    nlinarith only [hsq]
  · rw [chordUnit,real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,hy,one_pow]
    field_simp
    nlinarith only [hsq]

theorem chordGamma_pos {x y : E (n+2)} (hr : ‖x-y‖≤1) : 0<chordGamma x y := by
  apply Real.sqrt_pos.2
  have h1 : 0 ≤ ‖x-y‖ := norm_nonneg _
  nlinarith only [hr,h1,mul_nonneg h1 (sub_nonneg.mpr hr)]

theorem chordGamma_sq {x y : E (n+2)} (hr : ‖x-y‖≤1) :
    (chordGamma x y)^2=1-‖x-y‖^2/4 := by
  rw [chordGamma,Real.sq_sqrt]
  have h1 : 0 ≤ ‖x-y‖ := norm_nonneg _
  nlinarith only [hr,h1,mul_nonneg h1 (sub_nonneg.mpr hr)]

theorem chordTangent_unit {x y : E (n+2)}
    (hx : ‖x‖=1) (hy : ‖y‖=1) (hxy : x≠y) (hr : ‖x-y‖≤1) :
    ‖chordTangent x y‖=1 ∧ ⟪x,chordTangent x y⟫_ℝ=0 := by
  let e := chordUnit x y
  let γ := chordGamma x y
  have hγ := chordGamma_pos hr
  have he := chordUnit_norm hxy
  have hi := (chordUnit_inner hx hy hxy).1
  have hq : ‖e-(‖x-y‖/2) • x‖^2 = γ^2 := by
    have H := norm_sq_orthogonal_sub (u:=e) hx
    rw [real_inner_comm e x] at H
    change ⟪e,x⟫_ℝ=‖x-y‖/2 at hi
    rw [hi] at H
    change ‖e‖=1 at he
    rw [he,one_pow] at H
    rw [H, show γ^2=1-‖x-y‖^2/4 from chordGamma_sq hr]
    ring
  refine ⟨?_,?_⟩
  · change ‖γ⁻¹ • (e-(‖x-y‖/2) • x)‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg hγ.le,
      (sq_eq_sq₀ (norm_nonneg _) hγ.le).mp hq,inv_mul_cancel₀ hγ.ne']
  · change ⟪x,γ⁻¹ • (e-(‖x-y‖/2) • x)⟫_ℝ=0
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      hx,one_pow,mul_one,real_inner_comm e x,hi,sub_self,mul_zero]

/-- The physical chord reflection exchanges the endpoints and flips the unit
chord. It therefore gives the exact radial adjustment at both tangent planes. -/
theorem chord_reflection {x y : E (n+2)}
    (hx : ‖x‖=1) (hy : ‖y‖=1) (hxy : x≠y) :
    contactReflect (chordUnit x y) x=y ∧ contactReflect (chordUnit x y) y=x ∧
      contactReflect (chordUnit x y) (chordUnit x y)= -chordUnit x y := by
  have hs : contactReflect (chordUnit x y) = contactReflect (x-y) :=
    contactReflect_scale _ (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)))
  have h := contactReflect_swap (hx.trans hy.symm)
  refine ⟨hs ▸ h,?_ ,contactReflect_neg_axis _⟩
  rw [hs]
  exact (congrArg (contactReflect (x-y)) h.symm).trans (contactReflect_involutive (x-y) x)

theorem chord_projection {X Y : E n → E (n+2)} {a b : E n}
    (hX : DifferentiableAt ℝ X a) (hS : ∀ᶠ z in 𝓝 a, ‖X z‖=1)
    (hY : DifferentiableAt ℝ Y b) (hT : ∀ᶠ z in 𝓝 b, ‖Y z‖=1)
    (hxy : X a≠Y b) (hr : ‖X a-Y b‖≤1) :
    let e := chordUnit (X a) (Y b)
    let γ := chordGamma (X a) (Y b)
    let h := chordTangent (X a) (Y b)
    let R := contactReflect e
    tangentProjection X a e = γ • tangentProjection X a h ∧
      tangentProjection Y b e = -(γ • tangentProjection Y b (R h)) := by
  dsimp only
  let x := X a
  let y := Y b
  let e := chordUnit x y
  let γ := chordGamma x y
  let h := chordTangent x y
  let R := contactReflect e
  have hg : 0<γ := chordGamma_pos hr
  have hRadX : tangentProjection X a x = 0 := tangentProjection_position_eq_zero hX hS
  have hRadY : tangentProjection Y b y = 0 := tangentProjection_position_eq_zero hY hT
  have hR := chord_reflection hS.self_of_nhds hT.self_of_nhds hxy
  change tangentProjection X a e = γ • tangentProjection X a h ∧
      tangentProjection Y b e = -(γ • tangentProjection Y b (R h))
  constructor
  · change tangentProjection X a e =
      γ • tangentProjection X a (γ⁻¹ • (e-(‖x-y‖/2) • x))
    rw [map_smul,smul_smul,mul_inv_cancel₀ hg.ne',one_smul,map_sub,map_smul,hRadX,smul_zero,sub_zero]
  · change tangentProjection Y b e =
      -(γ • tangentProjection Y b (R (γ⁻¹ • (e-(‖x-y‖/2) • x))))
    have hrx : R x = y := hR.1
    have hre : R e = -e := hR.2.2
    simp only [map_smul,map_sub,hrx,hre,smul_smul,mul_inv_cancel₀ hg.ne',one_smul,
      map_neg,hRadY,smul_zero,sub_zero,neg_neg]

end YauGap.Contacts

@[expose] public noncomputable section

open Filter Function Set
open scoped InnerProductSpace BigOperators Topology ContDiff

namespace YauGap.Contacts

open Geometry

variable {n : ℕ}

structure CoupledContactFrame (X : E n → E (n+2)) (a : E n)
    (Y : E n → E (n+2)) (b : E n) (L : ℝ) where
  source : OrthonormalBasis (Fin n) ℝ (TangentAt X a)
  target : OrthonormalBasis (Fin n) ℝ (TangentAt Y b)
  ell : ℝ
  ell_range : ell ∈ Icc (0:ℝ) 1
  numerator_bound :
    let e := chordUnit (X a) (Y b)
    let R := contactReflect e
    let p := ‖tangentProjection X a e‖
    let q := ‖tangentProjection Y b e‖
    (∑ j, ⟪(source j : E (n+2))-ell • (target j : E (n+2)),
      R ((source j : E (n+2))-ell • (target j : E (n+2)))⟫_ℝ) -
      ell^2*q^2/(2*L) ≤ ‖X a-Y b‖^2-contactCoercivity n L*p^2

/-- A Householder reflection across the sum of the transported unit normals
produces the optimal pairing, with no choice of intersection basis needed. -/
theorem coupled_contact_frame {X Y : E n → E (n+2)} {a b : E n}
    (hn : 0<n) (hL : 0<L)
    (hX : DifferentiableAt ℝ X a) (hS : ∀ᶠ z in 𝓝 a, ‖X z‖=1)
    (hI : Injective (fderiv ℝ X a))
    (hY : DifferentiableAt ℝ Y b) (hT : ∀ᶠ z in 𝓝 b, ‖Y z‖=1)
    (hJ : Injective (fderiv ℝ Y b))
    (hxy : X a≠Y b) (hr : ‖X a-Y b‖≤1) :
    Nonempty (CoupledContactFrame X a Y b L) := by
  classical
  let x := X a
  let y := Y b
  let r := ‖x-y‖
  let e := chordUnit x y
  let γ := chordGamma x y
  let h := chordTangent x y
  let R := contactReflect e
  let P := TangentAt X a
  let Q := TangentAt Y b
  obtain ⟨u,hu,huN⟩ := exists_unit_sphericalNormal hX hS hI
  obtain ⟨v,hv,hvN,hζ⟩ : ∃ v:E (n+2), ‖v‖=1 ∧ v∈sphericalNormalSpace Y b ∧
      0≤⟪u,R v⟫_ℝ := by
    obtain ⟨v,hv,hvN⟩ := exists_unit_sphericalNormal hY hT hJ
    by_cases hp : 0≤⟪u,R v⟫_ℝ
    · exact ⟨v,hv,hvN,hp⟩
    · exact ⟨-v, (norm_neg v).trans hv, (sphericalNormalSpace Y b).neg_mem hvN,
        by rw [map_neg,inner_neg_right]; exact neg_nonneg.mpr (le_of_not_ge hp)⟩
  let w := u+R v
  let ζ := ⟪u,R v⟫_ℝ
  let T := contactReflect w
  let S := T.trans R
  have hRv : ‖R v‖=1 := (R.norm_map v).trans hv
  have hRx : R x=y := (chord_reflection hS.self_of_nhds hT.self_of_nhds hxy).1
  have hRy : R y=x := (chord_reflection hS.self_of_nhds hT.self_of_nhds hxy).2.1
  have hux : ⟪u,x⟫_ℝ=0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp huN.2
  have hvy : ⟪v,y⟫_ℝ=0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hvN.2
  have hvx : ⟪R v,x⟫_ℝ=0 := by
    rw [← hRy,R.inner_map_map]
    exact hvy
  have hwx : ⟪w,x⟫_ℝ=0 := by dsimp only [w]; rw [inner_add_left,hux,hvx,zero_add]
  have hTx : T x=x := contactReflect_fixed hwx
  have hTu : T u= -(R v) := by
    have H := contactReflect_swap (x:=u) (y:=-(R v)) (hu.trans ((norm_neg (R v)).trans hRv).symm)
    simpa only [T,w,sub_neg_eq_add] using H
  have hSx : S x=y := by change R (T x)=y; rw [hTx,hRx]
  have hSu : S u= -v := by change R (T u) = -v; rw [hTu,map_neg,contactReflect_involutive]
  have hP : ∀ z, z∈P ↔ ⟪x,z⟫_ℝ=0 ∧ ⟪u,z⟫_ℝ=0 :=
    fun z => tangent_mem_iff_normal hX hS hI hu huN
  have hQ : ∀ z, z∈Q ↔ ⟪y,z⟫_ℝ=0 ∧ ⟪v,z⟫_ℝ=0 :=
    fun z => tangent_mem_iff_normal hY hT hJ hv hvN
  have hMap : P.map S.toLinearEquiv.toLinearMap = Q := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨h₁,h₂⟩ := (hP q).1 hq
      apply (hQ _).2
      change (⟪y,S q⟫_ℝ=0 ∧ ⟪v,S q⟫_ℝ=0)
      refine ⟨by rw [←hSx,S.inner_map_map,h₁],?_⟩
      have H := S.inner_map_map u q
      rw [hSu,inner_neg_left,h₂] at H
      exact neg_eq_zero.mp H
    · intro hz
      obtain ⟨h₁,h₂⟩ := (hQ z).1 hz
      refine ⟨S.symm z,(hP _).2 ⟨?_,?_⟩,S.apply_symm_apply _⟩
      · rw [←S.inner_map_map,hSx,S.apply_symm_apply,h₁]
      · rw [←S.inner_map_map,hSu,S.apply_symm_apply,inner_neg_left,h₂,neg_zero]
  obtain ⟨B₁⟩ := tangent_frame_exists hI
  let B₂ := B₁.map ((S.submoduleMap P).trans (LinearIsometryEquiv.ofEq _ _ hMap))
  have hF (j : Fin n) : (B₂ j : E (n+2))=S (B₁ j) := rfl
  have hRFE (j : Fin n) : R (B₂ j : E (n+2)) = T (B₁ j) := by
    rw [hF]
    change R (R (T (B₁ j)))=_
    exact contactReflect_involutive e _
  have hw2 : ‖w‖^2=2+2*ζ := by
    rw [←real_inner_self_eq_norm_sq]
    dsimp only [w,ζ]
    rw [inner_add_left,inner_add_right,inner_add_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hu,hRv,real_inner_comm (R v) u]
    ring
  have hwP : ‖P.starProjection w‖^2=(2+2*ζ)-(1+ζ)^2 := by
    have hwx' : ⟪x,w⟫_ℝ=0 := (real_inner_comm w x).trans hwx
    have H := tangent_projection_norm_sq hX hS hI hu huN hwx'
    change ‖P.starProjection w‖^2 = _ at H
    rw [H,hw2,show ⟪u,w⟫_ℝ=1+ζ by dsimp only [w,ζ]; rw [inner_add_right,real_inner_self_eq_norm_sq,hu,one_pow]]
  have hwpos : ‖w‖^2 ≠ 0 := by rw [hw2]; linarith only [hζ]
  have hMix : ∑ j, ⟪(B₁ j : E (n+2)),R (B₂ j : E (n+2))⟫_ℝ =
      (n:ℝ)-1+ζ := by
    simp_rw [hRFE]
    change ∑ j, ⟪(B₁ j:E (n+2)),contactReflect w (B₁ j)⟫_ℝ = _
    rw [reflected_basis_trace,hwP,hw2]
    have hζ1 : 1+ζ≠0 := by linarith only [hζ]
    field_simp [hζ1]
    ring
  let α := ‖tangentProjection X a h‖
  let β := ‖tangentProjection Y b (R h)‖
  let t := |⟪u,h⟫_ℝ|
  let p := ‖tangentProjection X a e‖
  let q := ‖tangentProjection Y b e‖
  have hγ := chordGamma_pos hr
  have hγ2 : γ^2=1-r^2/4 := chordGamma_sq hr
  have hhe := chordTangent_unit hS.self_of_nhds hT.self_of_nhds hxy hr
  have hh : ‖h‖=1 := hhe.1
  have hhx : ⟪x,h⟫_ℝ=0 := hhe.2
  have hRhy : ⟪y,R h⟫_ℝ=0 := by rw [←hRx,R.inner_map_map,hhx]
  have hRh : ‖R h‖=1 := (R.norm_map h).trans hh
  have hα2 : α^2=1-⟪u,h⟫_ℝ^2 := by
    dsimp only [α]
    rw [tangent_projection_norm_sq hX hS hI hu huN hhx,hh,one_pow]
  have hβ2 : β^2=1-⟪R v,h⟫_ℝ^2 := by
    have hRV := contactReflect_selfAdjoint e v h
    dsimp only [β]
    rw [tangent_projection_norm_sq hY hT hJ hv hvN hRhy,hRh,one_pow,←hRV]
  have hα : 0≤α := norm_nonneg _
  have hβ : 0≤β := norm_nonneg _
  have hα' : α≤1 := (P.norm_starProjection_apply_le h).trans_eq hh
  have hβ' : β≤1 := (Q.norm_starProjection_apply_le (R h)).trans_eq hRh
  have hZ : |⟪u,R v⟫_ℝ|=ζ := abs_of_nonneg hζ
  have hz1 : 1-ζ≤α^2+β^2 := by
    have H := normal_angle_sum_le hh hu hRv
    rw [hZ] at H
    linarith only [H,hα2,hβ2]
  have hz2 : t-β^2-α*β≤ζ := by
    rw [←hZ]
    exact normal_angle_lower hh hu hRv hα hβ hα2 hβ2
  have ht2 : t^2=1-α^2 := by dsimp only [t]; rw [sq_abs,hα2]; ring
  have hpq := chord_projection hX hS hY hT hxy hr
  have hp : p=γ*α := by
    change ‖tangentProjection X a e‖=_
    rw [hpq.1,norm_smul,Real.norm_eq_abs,abs_of_nonneg hγ.le]
  have hq : q=γ*β := by
    change ‖tangentProjection Y b e‖=_
    rw [hpq.2,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hγ.le]
  obtain ⟨ell,hell,hCo⟩ := contact_numerator_coercive (n:=(n:ℝ)) (L:=L) (r:=r)
    (γ:=γ) (a:=α) (b:=β) (ζ:=ζ) (t:=t) (by exact_mod_cast hn) hL hγ hγ2
    hα hα' hβ hβ' (abs_nonneg _) ht2 hz1 hz2
  rw [←hp,←hq] at hCo
  have he : ‖e‖=1 := chordUnit_norm hxy
  have hPTr : ∑ j, ⟪(B₁ j:E (n+2)), R (B₁ j : E (n+2))⟫_ℝ=(n:ℝ)-2*p^2 := by
    change ∑ j, ⟪(B₁ j:E (n+2)),contactReflect e (B₁ j : E (n+2))⟫_ℝ=_
    rw [reflected_basis_trace,he,one_pow,div_one]
    rfl
  have hQTr : ∑ j, ⟪(B₂ j:E (n+2)), R (B₂ j : E (n+2))⟫_ℝ=(n:ℝ)-2*q^2 := by
    change ∑ j, ⟪(B₂ j:E (n+2)),contactReflect e (B₂ j : E (n+2))⟫_ℝ=_
    rw [reflected_basis_trace,he,one_pow,div_one]
    rfl
  have hTrace : (∑ j, ⟪(B₁ j:E (n+2))-ell • (B₂ j:E (n+2)),
      R ((B₁ j:E (n+2))-ell • (B₂ j:E (n+2)))⟫_ℝ) =
      (n:ℝ)*(1+ell^2)-2*ell*((n:ℝ)-1+ζ)-2*p^2-2*ell^2*q^2 := by
    calc
      _ = ∑ j, (⟪(B₁ j:E (n+2)),R (B₁ j:E (n+2))⟫_ℝ -
          (2*ell)*⟪(B₁ j:E (n+2)),R (B₂ j:E (n+2))⟫_ℝ +
          ell^2*⟪(B₂ j:E (n+2)),R (B₂ j:E (n+2))⟫_ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right]
        simp only [real_inner_smul_left,real_inner_smul_right]
        have H : ⟪(B₂ j:E (n+2)),R (B₁ j:E (n+2))⟫_ℝ =
            ⟪(B₁ j:E (n+2)),R (B₂ j:E (n+2))⟫_ℝ :=
          (contactReflect_selfAdjoint e (B₂ j:E (n+2)) (B₁ j:E (n+2))).symm.trans
            (real_inner_comm (B₁ j:E (n+2)) (R (B₂ j:E (n+2))))
        rw [H]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,
          hPTr,hQTr,hMix]
        ring
  refine ⟨⟨B₁,B₂,ell,hell,?_⟩⟩
  change (∑ j, ⟪(B₁ j:E (n+2))-ell • (B₂ j:E (n+2)),R ((B₁ j:E (n+2))-ell • (B₂ j:E (n+2)))⟫_ℝ)
    -ell^2*q^2/(2*L) ≤ r^2-contactCoercivity n L*p^2
  rw [hTrace]
  exact hCo

end YauGap.Contacts
