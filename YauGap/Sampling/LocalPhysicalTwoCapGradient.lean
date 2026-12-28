module
public import YauGap.Sampling.LocalGreenLocalValueFinal
public import YauGap.Sampling.LocalPhysicalTwoCharge

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation
open Metric Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff Topology

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n→Bool} {a : ℝ≥0∞}
  {p : sphere (0:E (n+2)) 1} {R K B B' : ℝ}
  {F : Bool→E (n+2)→ℝ} {b : E (n+2)→ℝ} {U : Set (E (n+2))}

theorem LocalChordCapData.enlarge_bound (E : LocalChordCapData M c a p R K B F b U)
    (hB : B≤B') : LocalChordCapData M c a p R K B' F b U where
  hypersurface:=E.hypersurface
  sides:=E.sides
  finiteScale:=E.finiteScale
  radiusPos:=E.radiusPos
  radiusSmall:=E.radiusSmall
  growthNonneg:=E.growthNonneg
  boundNonneg:=E.boundNonneg.trans hB
  smooth:=E.smooth
  trace:=E.trace
  valueContinuous:=E.valueContinuous
  chargeContinuous:=E.chargeContinuous
  distribution:=E.distribution
  capInside:=E.capInside
  growth:=E.growth
  chargeBound:=fun y hy=>(E.chargeBound y hy).trans hB
  valueBound:=fun y hy=>(E.valueBound y hy).trans hB
  rimBound:=fun y hy=>(E.rimBound y hy).trans hB

/-- The two genuine physical signed caps give the one-sided gradient
with a dimensional constant once their actual size and local area
growth are bounded. The needed charge modulus follows from the
same two normalized adjacent powers (not an independent datum). -/
theorem localPhysical_two_cap_gradient (n : ℕ) (hn : 2≤n) (D H : ℝ) (hD : 0≤D) (hH : 0≤H) :
    ∃ C>0,∀ {M : Set (E (n+2))} {c : Round n→Bool} {a : ℝ≥0∞}
      {p : sphere (0:E (n+2)) 1} [Nontrivial (localCapTangent (n:=n) p)]
      {R K B : ℝ} {F₁ F₂ : Bool→E (n+2)→ℝ} {b₁ b₂ : E (n+2)→ℝ} {U : Set (E (n+2))}
      (E₁ : LocalChordCapData M c a p R K B F₁ b₁ U)
      (E₂ : LocalChordCapData M c a p R K B F₂ b₂ U)
      (hSmall : K*R≤H) (δ : ℝ) (hδ : 0≤δ) (hδD : δ≤D)
      (hCharge : EqOn b₂ (fun y=>glueSphereRegions M c F₁ y-δ*glueSphereRegions M c F₂ y) (unitSphere n)),
      ∀ (s : Bool) (x:E (n+2)),x∈region M c s→x∈localSphereCapSet p.val (R/8)→
        R*‖roundGradient (F₂ s) x‖≤C*B := by
  obtain ⟨C₁,hC₁,hMod⟩:=localCapWhole_log_modulus hn
  obtain ⟨C₂,hC₂,hGrad⟩:=localCapWhole_gradient hn
  let A:=1+C₁*(1+D)*(1+H)
  have hA : 0<A:=by dsimp [A];positivity
  let C:=C₂*A*(1+H)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro M c a p _ R K B F₁ F₂ b₁ b₂ U E₁ E₂ hSmall δ hδ hδD hCharge s x hx hxB
  have hR:=E₂.radiusPos
  have hB:=E₂.boundNonneg
  have hK:=E₂.growthNonneg
  let B':=A*B
  have hBB : B≤B' := by dsimp [B',A];nlinarith [mul_nonneg (show 0≤C₁*(1+D)*(1+H) by positivity) hB]
  let E₂':=E₂.enlarge_bound hBB
  have hx' : x∈localSphereCapSet p.val (R/4):=⟨ball_subset_ball (by linarith) hxB.1,hxB.2⟩
  have hx'' : x∈localSphereCapSet p.val R:=⟨ball_subset_ball (by linarith) hxB.1,hxB.2⟩
  have hChargeMod (y:E (n+2)) (hy:y∈ball x (R/8)∩M) (hd:0<dist y x) :
      |b₂ y-b₂ x|≤B'*(dist y x/R)*(1+Real.log (R/dist y x)) := by
    have hyS : y∈unitSphere n:=E₂.hypersurface.2.2.1 y hy.2
    have hyB : y∈localSphereCapSet p.val (R/4) :=
      ⟨mem_ball.mpr ((dist_triangle y x p.val).trans_lt (by linarith [mem_ball.mp hy.1,mem_ball.mp hxB.1])),hyS⟩
    let l:= (dist y x/R)*(1+Real.log (R/dist y x))
    have hLog : 0≤Real.log (R/dist y x) := Real.log_nonneg ((one_le_div₀ hd).2 (by linarith [mem_ball.mp hy.1]))
    have hl : 0≤l:=by dsimp [l];positivity
    let L:= C₁*B*(1+K*R)*l
    have hL : 0≤L:=by dsimp [L];positivity
    have h₁ : |glueSphereRegions M c F₁ y-glueSphereRegions M c F₁ x|≤L := by
      have h:=hMod E₁ y x hyB hx' hd
      exact h.trans_eq (by dsimp [L,l];ring)
    have h₂ : |glueSphereRegions M c F₂ y-glueSphereRegions M c F₂ x|≤L := by
      have h:=hMod E₂ y x hyB hx' hd
      exact h.trans_eq (by dsimp [L,l];ring)
    rw [hCharge hyS,hCharge hxB.2]
    have he : (glueSphereRegions M c F₁ y-δ*glueSphereRegions M c F₂ y)-
      (glueSphereRegions M c F₁ x-δ*glueSphereRegions M c F₂ x)=
      (glueSphereRegions M c F₁ y-glueSphereRegions M c F₁ x)-δ*(glueSphereRegions M c F₂ y-glueSphereRegions M c F₂ x) := by ring
    rw [he]
    have h := abs_sub_le (glueSphereRegions M c F₁ y-glueSphereRegions M c F₁ x) 0
      (δ*(glueSphereRegions M c F₂ y-glueSphereRegions M c F₂ x))
    rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg hδ] at h
    have h' : δ*|glueSphereRegions M c F₂ y-glueSphereRegions M c F₂ x|≤D*L :=
      (mul_le_mul_of_nonneg_left h₂ hδ).trans (mul_le_mul_of_nonneg_right hδD hL)
    calc
      _≤L+D*L:=h.trans (add_le_add h₁ h')
      _=(C₁*(1+D)*(1+K*R))*B*l:=by dsimp [L];ring
      _≤(C₁*(1+D)*(1+H))*B*l:=by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add_right hSmall 1) (by positivity)) hB) hl
      _≤B'*l:=by
        dsimp [B',A]
        nlinarith [mul_nonneg hB hl]
      _=_:=by dsimp [l];ring
  have hGrad' := hGrad E₂' s x hx hxB ((E₂.chargeBound x hx'').trans hBB) hChargeMod
  change ‖roundGradient (F₂ s) x‖≤C₂*B'*(1+K*R)/R at hGrad'
  calc
    _≤R*(C₂*B'*(1+K*R)/R) := mul_le_mul_of_nonneg_left hGrad' hR.le
    _=C₂*B'*(1+K*R) := by field_simp [hR.ne']
    _≤C₂*B'*(1+H):=mul_le_mul_of_nonneg_left (add_le_add_right hSmall 1) (by positivity [hBB])
    _=_:=by dsimp [C,B'];ring

end YauGap.Sampling
