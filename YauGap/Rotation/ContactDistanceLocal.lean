module
public import YauGap.Rotation.ContactWeakAssembly
public import YauGap.Contacts.Support

/-! Local chart regularity of the actual weighted minimum. A positive
lower distance on a compact chart ball gives a genuine Lipschitz
extension and a finite upper envelope for every second difference
at points of its smaller ball. These local constants need not be
uniform across the manifold; they disappear from the resulting weak
inequality. -/
@[expose] public noncomputable section
open Set Filter Function MeasureTheory MeasureTheory.Measure YauGap Geometry Metric Matrix
open scoped Topology ContDiff BigOperators NNReal Matrix
namespace YauGap.Rotation
variable {n:ℕ} {M M':Set (E (n+2))} {v:E (n+2)→ℝ} {L:ℝ}
 {O:Set (E n)} {X:E n→E (n+2)}

theorem log_sub_bound_of_pos {x y d:ℝ} (hd:0<d) (hx:d≤x) (hy:d≤y) :
    Real.log x-Real.log y≤|x-y|/d := by
  have hxp:=hd.trans_le hx
  have hyp:=hd.trans_le hy
  rw [←Real.log_div hxp.ne' hyp.ne']
  calc
    _≤x/y-1:=Real.log_le_sub_one_of_pos (div_pos hxp hyp)
    _=(x-y)/y:=by field_simp [hyp.ne']
    _≤|x-y|/y:=div_le_div_of_nonneg_right (le_abs_self _) hyp.le
    _≤|x-y|/d:=div_le_div_of_nonneg_left (abs_nonneg _) hd hy

theorem logDistance_extension (hM:IsCompact M) (hv:ContinuousOn v M)
    (hne:(Contacts.competitors M v).Nonempty) (hL:0≤L)
    {a:E n} {r d:ℝ} (hd:0<d)
    (hX:ContDiffOn ℝ ∞ X (closedBall a r))
    (hD:∀ x∈closedBall a r,d≤Contacts.distance M v L (X x)) :
    ∃ K:ℝ≥0,∃ u:E n→ℝ,LipschitzWith K u ∧
      EqOn u (fun x=>Real.log (Contacts.distance M v L (X x))) (closedBall a r) := by
  obtain ⟨K,hK⟩:=hX.exists_lipschitzOnWith (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)
  let K' : ℝ≥0 := ⟨Real.exp L*(K:ℝ)/d,by positivity⟩
  have hLip:LipschitzOnWith K' (fun x=>Real.log (Contacts.distance M v L (X x))) (closedBall a r):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,abs_le]
    have hA:=log_sub_bound_of_pos hd (hD x hx) (hD y hy)
    have hB:=log_sub_bound_of_pos hd (hD y hy) (hD x hx)
    rw [abs_sub_comm] at hB
    have hC:=Contacts.distance_lipschitz hM hv hne hL (X x) (X y)
    have hE:|Contacts.distance M v L (X x)-Contacts.distance M v L (X y)|/d≤
        (K':ℝ)*dist x y := by
      apply (div_le_iff₀ hd).2
      have H:=hC.trans (mul_le_mul_of_nonneg_left (hK.dist_le_mul x hx y hy) (Real.exp_pos L).le)
      convert H using 1
      change (Real.exp L*(K:ℝ)/d)*dist x y*d=_
      field_simp [hd.ne']
    exact ⟨by linarith only [hB,hE],hA.trans hE⟩
  obtain ⟨u,hu,hue⟩:=hLip.extend_real
  exact ⟨K',u,hu,hue.symm⟩

theorem chord_sep_of_distance (hM:IsCompact M) (hv:ContinuousOn v M)
    (hne:(Contacts.competitors M v).Nonempty) (hL:0≤L)
    {p:E (n+2)} {d:ℝ} (hd:0<d) (hD:d≤Contacts.distance M v L p)
    (y:E (n+2)) (hy:y∈Contacts.competitors M v) :
    d/Real.exp L≤‖p-y‖ := by
  obtain ⟨z,hz,he,hmin⟩:=Contacts.minimum hM hv hne L p
  apply (div_le_iff₀ (Real.exp_pos L)).2
  have hW:Real.exp (L*(1-v y^2))≤Real.exp L:=
    Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hL (sq_nonneg (v y))])
  calc
    d≤Contacts.distance M v L p:=hD
    _≤Contacts.cost v L p y:=by rw [he];exact hmin y hy
    _≤‖p-y‖*Real.exp L:=by
      unfold Contacts.cost
      rw [dist_eq_norm]
      exact mul_le_mul_of_nonneg_left hW (norm_nonneg _)

theorem fixedDistance_uniform_direction (hM:IsCompact M) (hv:ContinuousOn v M)
    (hne:(Contacts.competitors M v).Nonempty) (hL:0≤L)
    (hX:Patch M' O X) {a:E n} {r d:ℝ} (hr:0<r) (hd:0<d)
    (hBall:closedBall a r⊆O)
    (hD:∀ x∈closedBall a r,d≤Contacts.distance M v L (X x))
    {u:E n→ℝ} {K:ℝ≥0} (hu:LipschitzWith K u)
    (he:EqOn u (fun x=>Real.log (Contacts.distance M v L (X x))) (closedBall a r))
    (w:E n) : ∃ B:ℝ,0≤B ∧ ∀ x∈ball a (r/2),∀ h>0,centralDiff u h w x≤B := by
  have hc:∀ x∈closedBall a r,ContDiffAt ℝ ∞ X x:=fun x hx=>
      hX.2.1.contDiffAt (hX.1.mem_nhds (hBall hx))
  have hDX:ContinuousOn (fun x=>fderiv ℝ X x w) (closedBall a r):= by
    intro x hx
    exact ((ContinuousLinearMap.apply ℝ (E (n+2)) w).continuous.continuousAt.comp
      ((hc x hx).fderiv_right (m:=∞) (by simp)).continuousAt).continuousWithinAt
  have hD2X:ContinuousOn (fun x=>localSecond X x w w) (closedBall a r):=by
    intro x hx
    have H:=(((hc x hx).fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).continuousAt
    exact ((ContinuousLinearMap.apply ℝ (E (n+2)) w).continuous.continuousAt.comp
      ((ContinuousLinearMap.apply ℝ (E n→L[ℝ] E (n+2)) w).continuous.continuousAt.comp H)).continuousWithinAt
  obtain ⟨B1,hB1⟩:=(isCompact_closedBall a r).exists_bound_of_continuousOn hDX
  obtain ⟨B2,hB2⟩:=(isCompact_closedBall a r).exists_bound_of_continuousOn hD2X
  let d':=d/Real.exp L
  have hd':0<d':=by positivity
  let t:=r/(2*(1+‖w‖))
  have ht:0<t:=by positivity
  refine ⟨max 0 (3*B1^2/d'^2+B2/d')+2*(K:ℝ)*‖w‖/t,by positivity,?_⟩
  intro x hx h hh
  by_cases hsmall:h≤t
  · have hin (s:ℝ) (hs:s∈Icc (-h) h):x+s•w∈closedBall a r:=by
      rw [Metric.mem_closedBall,dist_eq_norm]
      have H: ‖x+s•w-a‖≤‖x-a‖+|s| *‖w‖:=by
        rw [show x+s•w-a=x-a+s•w by abel]
        exact (norm_add_le _ _).trans_eq (by rw [norm_smul,Real.norm_eq_abs])
      have hx':‖x-a‖<r/2:=by simpa [Metric.mem_ball,dist_eq_norm] using hx
      have hsa:|s|≤h:=abs_le.mpr hs
      have htW:t*‖w‖≤r/2:=by
        have hn:0<2*(1+‖w‖):=by positivity
        dsimp [t]
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ hn).2
        nlinarith only [hr]
      have hW:|s| *‖w‖≤r/2:=
        (mul_le_mul_of_nonneg_right (hsa.trans hsmall) (norm_nonneg _)).trans htW
      linarith only [H,hx',hW]
    have hBound:=fixedDistance_centralDiff_le hM hv hne u x w hh hd'
      (fun s hs=>(hc _ (hin s hs)).of_le (by simp))
      (fun s hs=>he (hin s hs))
      (fun s hs y hy=>chord_sep_of_distance hM hv hne hL hd (hD _ (hin s hs)) y hy)
      (fun s hs=>hB1 _ (hin s hs)) (fun s hs=>hB2 _ (hin s hs))
    exact hBound.trans ((le_max_right _ _).trans (le_add_of_nonneg_right (by positivity)))
  · have H:=centralDiff_le_lipschitz hu x w hh
    have H':2*(K:ℝ)*‖w‖/h≤2*(K:ℝ)*‖w‖/t:=
      div_le_div_of_nonneg_left (by positivity) ht (le_of_not_ge hsmall)
    exact H.trans (H'.trans (le_add_of_nonneg_left (le_max_left _ _)))

end YauGap.Rotation
