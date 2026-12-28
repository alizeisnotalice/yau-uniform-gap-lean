module
public import YauGap.Limit.ActualZLocalGradient
public import YauGap.Limit.SelectedHCompensation

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators NNReal
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Normalization YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}

/-- The actual wider region of §4.5 for the retained canonical Z,
the original filtered V, and the identical positive H extension. -/
def ActualSelectedCenter.widerRegion
    {P:SelectedPhysicalData M hM}{hn:0<n}{K Λ c₀ δ B:ℝ}{i:ℕ}
    (D:ActualSelectedCenter P hn K Λ c₀ δ B i)(H:ActualSelectedPositiveH P hn i):
    Set (E (n+2)):=
  {q∈unitSphere n|(1/4:ℝ)<((P.filtered hn).B i).value q∧
      ((P.filtered hn).B i).value q<4∧H.A.value q<4*K∧D.Z.value q<1-δ/2}

theorem ActualSelectedCenter.widerRegion_measurable
    {P:SelectedPhysicalData M hM}{hn:0<n}{K Λ c₀ δ B:ℝ}{i:ℕ}
    (D:ActualSelectedCenter P hn K Λ c₀ δ B i)(H:ActualSelectedPositiveH P hn i):
    MeasurableSet (D.widerRegion H):=by
  let V:=(P.filtered hn).B i
  exact (isCompact_unitSphere n).measurableSet.inter ((measurableSet_lt measurable_const V.measurable_value).inter
    ((measurableSet_lt V.measurable_value measurable_const).inter
      ((measurableSet_lt H.A.measurable_value measurable_const).inter
        (measurableSet_lt D.Z.measurable_value measurable_const))))

/-- Genuine retained neighborhoods, with strict fixed margins and a
uniform smaller radius. The three local gradient budgets will be
supplied by the actual §4.2 and §4.5 local bounds already isolated;
nothing is inferred from a.e. equality on the sphere. -/
theorem uniform_selected_retained_margin {K δ ρ L:ℝ}(hK:0<K)(hδ:0<δ)
    (hρ:0<ρ)(hρ1:ρ≤1)(hL:0≤L):
    ∃r:ℝ,0<r∧r≤ρ∧
      ∀ {n:ℕ}{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}
        {P:SelectedPhysicalData M hM}{hn:0<n}{Λ c₀ B:ℝ}{i:ℕ}
        (D:ActualSelectedCenter P hn K Λ c₀ δ B i)(H:ActualSelectedPositiveH P hn i)
        (x:E (n+2))(hx:x∈D.region){d:ℝ}(hd:0<d)(hd1:d≤1),
      let Q:=P.filtered hn
      (∀s y,y∈region (Q.M i) (Q.c i) s→y∈ball x (ρ*d)→
        d*‖roundGradient ((Q.B i).chambers s) y‖≤L)→
      (∀s y,y∈region (Q.M i) (Q.c i) s→y∈ball x (ρ*d)→
        d*‖roundGradient (H.A.chambers s) y‖≤L)→
      (∀s y,y∈region (Q.M i) (Q.c i) s→y∈ball x (ρ*d)→
        d*‖roundGradient (D.Z.chambers s) y‖≤L)→
      ball x (r*d)∩unitSphere n⊆D.widerRegion H:=by
  let η:=min (1/8:ℝ) (min K (δ/4))
  have hη:0<η:=lt_min (by norm_num) (lt_min hK (by positivity))
  let r:=min ρ (η/(4*(L+1)))
  have hr:0<r:=lt_min hρ (by positivity)
  have hrρ:r≤ρ:=min_le_left _ _
  have hSmall:2*L*r≤η/2:=by
    have h:=mul_le_mul_of_nonneg_left (min_le_right ρ (η/(4*(L+1)))) (show 0≤2*L by positivity)
    apply h.trans
    rw[←mul_div_assoc]
    apply (div_le_iff₀ (show 0<4*(L+1) by positivity)).2
    nlinarith[hη.le,mul_nonneg hη.le hL]
  refine ⟨r,hr,hrρ,?_⟩
  intro n M hM P hn Λ c₀ B i D H x hx d hd hd1 Q hVG hHG hZG y hy
  have hxM:=D.region_subset_surface hx
  have hxS:x∈unitSphere n:=(Q.hM i).2.2.1 x hxM
  have hMargin:=D.region_margin hx
  have hH:H.A.value x≤K:=by
    rw[H.A.eqOn_value hxM,H.trace_eq hxM]
    exact hMargin.2.1
  have hyB:y∈ball x (ρ*d)∩unitSphere n:=
    ⟨ball_subset_ball (mul_le_mul_of_nonneg_right hrρ hd.le) hy.1,hy.2⟩
  have hR:0<ρ*d:=mul_pos hρ hd
  have hR1:ρ*d≤1:=by nlinarith[mul_le_mul_of_nonneg_right hρ1 hd.le]
  have hIncV:|((Q.B i).value y)-((Q.B i).value x)|≤η/2:=by
    have h:=(Q.B i).value_increment_scaled hxS hd hR hR1 hL hVG hyB
    exact h.trans ((mul_le_mul_of_nonneg_left (by rw[dist_comm];exact (mem_ball.mp hy.1).le) (by positivity : 0≤2*L/d)).trans
      ((show 2*L/d*(r*d)=2*L*r by field_simp[hd.ne']).le.trans hSmall))
  have hIncH:|H.A.value y-H.A.value x|≤η/2:=by
    have h:=H.A.value_increment_scaled hxS hd hR hR1 hL hHG hyB
    exact h.trans ((mul_le_mul_of_nonneg_left (by rw[dist_comm];exact (mem_ball.mp hy.1).le) (by positivity : 0≤2*L/d)).trans
      ((show 2*L/d*(r*d)=2*L*r by field_simp[hd.ne']).le.trans hSmall))
  have hIncZ:|D.Z.value y-D.Z.value x|≤η/2:=by
    have h:=D.Z.value_increment_scaled hxS hd hR hR1 hL hZG hyB
    exact h.trans ((mul_le_mul_of_nonneg_left (by rw[dist_comm];exact (mem_ball.mp hy.1).le) (by positivity : 0≤2*L/d)).trans
      ((show 2*L/d*(r*d)=2*L*r by field_simp[hd.ne']).le.trans hSmall))
  have hηV:η≤1/8:=min_le_left _ _
  have hηH:η≤K:=(min_le_right _ _).trans (min_le_left _ _)
  have hηZ:η≤δ/4:=(min_le_right _ _).trans (min_le_right _ _)
  exact ⟨hy.2,by linarith[(abs_le.mp hIncV).1,hMargin.1.1],
    by linarith[(abs_le.mp hIncV).2,hMargin.1.2],
    by linarith[(abs_le.mp hIncH).2],
    by linarith[(abs_le.mp hIncZ).2,hMargin.2.2]⟩

end YauGap.Limit
