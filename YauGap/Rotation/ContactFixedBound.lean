module

public import YauGap.Rotation.ContactLocalTaylor
public import YauGap.Contacts

/-! Actual weighted-distance central differences. Uniform fixed chart
bounds alone imply a one-sided central-difference budget on the actual
minimum of all competitors. No second derivative of that minimum needs
to exist. -/
@[expose] public noncomputable section
open Set Filter Function YauGap Geometry
open scoped Topology ContDiff NNReal
namespace YauGap.Rotation

variable {n:ℕ} {M:Set (E (n+2))} {v:E (n+2)→ℝ} {L:ℝ} {X:E n→E (n+2)}

theorem distance_positive_of_chord_sep (hM:IsCompact M) (hv:ContinuousOn v M)
    (hne:(Contacts.competitors M v).Nonempty) {p:E (n+2)} {d:ℝ} (hd:0<d)
    (hsep:∀ y∈Contacts.competitors M v,d≤‖p-y‖) :
    0<Contacts.distance M v L p := by
  obtain ⟨y,hy,he,_⟩:=Contacts.minimum hM hv hne L p
  rw [he,Contacts.cost,dist_eq_norm]
  exact mul_pos (hd.trans_le (hsep y hy)) (Real.exp_pos _)

theorem logDistance_le_fixed_contact (hM:IsCompact M) (hv:ContinuousOn v M)
    (hne:(Contacts.competitors M v).Nonempty) {p y:E (n+2)} (hy:y∈Contacts.competitors M v)
    {d:ℝ} (hd:0<d) (hsep:∀ z∈Contacts.competitors M v,d≤‖p-z‖) :
    Real.log (Contacts.distance M v L p)≤Real.log ‖p-y‖+L*(1-v y^2) := by
  obtain ⟨z,hz,he,hmin⟩:=Contacts.minimum hM hv hne L p
  have hD:0<Contacts.distance M v L p:=distance_positive_of_chord_sep hM hv hne hd hsep
  have hB:=Real.log_le_log hD (he ▸ hmin y hy)
  rw [Contacts.cost,dist_eq_norm,Real.log_mul (hd.trans_le (hsep y hy)).ne' (Real.exp_ne_zero _),Real.log_exp] at hB
  exact hB

theorem logDistance_contact_eq (hM:IsCompact M) (hv:ContinuousOn v M)
    (hne:(Contacts.competitors M v).Nonempty) {p:E (n+2)}
    {d:ℝ} (hd:0<d) (hsep:∀ z∈Contacts.competitors M v,d≤‖p-z‖) :
    ∃ y∈Contacts.competitors M v,
      Real.log (Contacts.distance M v L p)=Real.log ‖p-y‖+L*(1-v y^2) := by
  obtain ⟨y,hy,he,_⟩:=Contacts.minimum hM hv hne L p
  refine ⟨y,hy,?_⟩
  rw [he,Contacts.cost,dist_eq_norm,Real.log_mul (hd.trans_le (hsep y hy)).ne' (Real.exp_ne_zero _),Real.log_exp]

/-- Genuine small-step central differences. The fixed contact at the
center is reused at both neighboring points, without requiring a
continuous or measurable selection of minimizing contacts. -/
theorem fixedDistance_centralDiff_le (hM:IsCompact M) (hv:ContinuousOn v M)
    (hne:(Contacts.competitors M v).Nonempty)
    (u:E n→ℝ) (x w:E n) {h d B1 B2:ℝ}
    (hh:0<h) (hd:0<d)
    (hX:∀ s∈Icc (-h) h,ContDiffAt ℝ 2 X (x+s•w))
    (hU:∀ s∈Icc (-h) h,u (x+s•w)=Real.log (Contacts.distance M v L (X (x+s•w))))
    (hsep:∀ s∈Icc (-h) h,∀ y∈Contacts.competitors M v,d≤‖X (x+s•w)-y‖)
    (h1:∀ s∈Icc (-h) h,‖fderiv ℝ X (x+s•w) w‖≤B1)
    (h2:∀ s∈Icc (-h) h,‖localSecond X (x+s•w) w w‖≤B2) :
    centralDiff u h w x≤3*B1^2/d^2+B2/d := by
  have h0 : (0:ℝ)∈Icc (-h) h:=⟨by linarith,hh.le⟩
  have hhR:h∈Icc (-h) h:=⟨by linarith,le_rfl⟩
  have hhL:-h∈Icc (-h) h:=⟨le_rfl,by linarith⟩
  have hsep0:∀ y∈Contacts.competitors M v,d≤‖X x-y‖:=by simpa using hsep 0 h0
  obtain ⟨y,hy,he⟩:=logDistance_contact_eq (L:=L) hM hv hne hd hsep0
  let F (z:E n):ℝ:=Real.log ‖X z-y‖
  let c:=L*(1-v y^2)
  have hu0:u x=F x+c:=by
    simpa [zero_smul,add_zero,F,c] using ((hU 0 h0).trans (by simpa using he))
  have huP:u (x+h•w)≤F (x+h•w)+c:=by
    rw [hU h hhR]
    exact logDistance_le_fixed_contact hM hv hne hy hd (hsep h hhR)
  have huN:u (x-h•w)≤F (x-h•w)+c:=by
    rw [sub_eq_add_neg,←neg_smul,hU _ hhL]
    exact logDistance_le_fixed_contact hM hv hne hy hd (hsep (-h) hhL)
  have hle:centralDiff u h w x≤centralDiff F h w x:=by
    unfold centralDiff
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith only [hu0,huP,huN]
  have hSmooth (s:ℝ) (hs:s∈Icc (-h) h):ContDiffAt ℝ 2 F (x+s•w):=by
    have hne':X (x+s•w)-y≠0:=norm_ne_zero_iff.mp (hd.trans_le (hsep s hs y hy)).ne'
    have hF:F=Contacts.logChord ∘ (fun z=>X z-y):=by funext z;exact (Contacts.logChord_eq _).symm
    rw [hF]
    have hG : ContDiffAt ℝ 2 Contacts.logChord (X (x+s•w)-y) :=
      (Contacts.logChord_smooth hne').of_le (by simp)
    exact hG.comp (x+s•w) ((hX s hs).sub contDiffAt_const)
  have hB:=centralDiff_abs_le_local x w hh hSmooth
    (fun s hs=>fixedContact_hessian_abs_bound w (hX s hs) hd (hsep s hs y hy) (h1 s hs) (h2 s hs))
  exact hle.trans ((le_abs_self _).trans hB)

/-- Large step budget from the actual global Lipschitz constant of the
local representative. Allows a fixed whole sequence of step sizes in the
distributional test, even when only sufficiently small steps lie inside
the compact chart. -/
theorem centralDiff_le_lipschitz {u:E n→ℝ} {K:ℝ≥0} (hu:LipschitzWith K u)
    (x w:E n) {h:ℝ} (hh:0<h) :
    centralDiff u h w x≤2*(K:ℝ)*‖w‖/h := by
  have hp:=hu.norm_sub_le (x+h•w) x
  have hn:=hu.norm_sub_le (x-h•w) x
  rw [Real.norm_eq_abs,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at hp
  rw [Real.norm_eq_abs,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at hn
  unfold centralDiff
  apply (div_le_iff₀ (sq_pos_of_ne_zero hh.ne')).2
  have he:2*(K:ℝ)*‖w‖/h*h^2=2*(K:ℝ)*‖w‖*h:=by field_simp [hh.ne']
  rw [he]
  linarith only [hp,hn,le_abs_self (u (x+h•w)-u x),le_abs_self (u (x-h•w)-u x)]

end YauGap.Rotation
